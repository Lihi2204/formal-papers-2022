module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ju Liu, Ling-Wei Huang, Yuan-Hai Shao,
   Wei-Jie Chen, Chun-Na Li, "Nonlinear Kernel Support Vector Machine with 0-1 Soft Margin
   Loss", arXiv:2203.00399 (v1), https://arxiv.org/abs/2203.00399. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00399.KernelModel
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# First-Order Optimality Conditions and Support Vectors for $L_{0/1}$-KSVM

This module formalizes the first-order optimality theory, global-minimizer existence, support
vector characterizations, and stopping-residual equivalences for the nonlinear kernel support
vector machine with 0-1 soft-margin loss ($L_{0/1}$-KSVM) from `arXiv:2203.00399v1` under
standard Lean axioms:

1. **Moreau-Yosida resolvent bridge and spectral reciprocal identity**: identification of
   `proxL01` with `TauCeti.moreauYosidaResolvent`, equivalence between determinant invertibility of
   a positive semidefinite matrix and `Matrix.PosDef`, and the spectral reciprocal identity
   $1 / \lambda_{\max}(\widetilde{\mathbf{K}}^{-1}) = \lambda_{\min}(\widetilde{\mathbf{K}})$ on
   canonical `Matrix.IsHermitian.maxEigenvalue` and `Matrix.IsHermitian.minEigenvalue`.
2. **Appendix A.2 Lemma A.1 (`\label{globalnew}`)**: quadratic descent bound for functions with
   $L$-Lipschitz continuous gradient and the proximal fixed-point optimality condition
   $\mathbf{u}^* = \mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{u}^* -
   \gamma \nabla g(\mathbf{u}^*))$ for $\gamma \in (0, 1/L)$ (in `HasGradientAt`, `gradient`, and
   `LipschitzWith` forms).
3. **Section 3.2 Theorem 3 (`\label{gol-p}`, `\label{gol-prox1}`, `\label{gol-prox2}`)**:
   - **Part (i)**: under invertibility of $\widetilde{\mathbf{K}}$, every global minimizer of
     $L_{0/1}$-KSVM is a P-stationary point for all
     $0 < \gamma < 1 / \lambda_{\max}(\widetilde{\mathbf{K}}^{-1}) =
     \lambda_{\min}(\widetilde{\mathbf{K}})$.
   - **Part (ii)**: without any invertibility assumption on $\widetilde{\mathbf{K}}$, every
     P-stationary point of $L_{0/1}$-KSVM is feasible and a local minimizer of $L_{0/1}$-KSVM.
   - **Existence and joint non-vacuity**: existence of global minimizers for positive definite
     $\widetilde{\mathbf{K}}$, instantiated on distinct training samples with the Gaussian RBF
     kernel together with nonempty active support sets
     (`exists_gaussianKernel_ksvm_nonempty_supportSet`).
4. **Section 3.3.1 Support Vector Characterizations & Section 4 Stopping Residuals**:
   block characterization (`\label{proxm1}`) on the support-vector index set $T^*$
   (`\label{index}`), multiplier interval bounds (`\label{lambdaSV}`), sparse decision surface
   expansion, parallel support-surface theorem $f(\widetilde{\mathbf{x}}_i) = y_i \in \{+1, -1\}$
   (`\label{proxm1222}`), and exact equivalence between vanishing stopping residuals
   $\theta_1^k, \theta_2^k$ and P-stationarity.

## Main declarations

* `Papers.arxiv_2203_00399.proxL01_mem_moreauYosidaResolvent`,
  `Papers.arxiv_2203_00399.posDef_iff_posSemidef_and_isUnit_det`,
  `Papers.arxiv_2203_00399.inv_maxEigenvalue_inv_eq_minEigenvalue`
* `Papers.arxiv_2203_00399.proxL01_eq_self_of_isGlobalMin_lipschitzGrad`,
  `Papers.arxiv_2203_00399.proxL01_eq_self_of_isGlobalMin_lt_inv`,
  `Papers.arxiv_2203_00399.proxL01_eq_self_of_isGlobalMin_gradient`,
  `Papers.arxiv_2203_00399.proxL01_eq_self_of_isGlobalMin_lipschitzWith`
* `Papers.arxiv_2203_00399.isKSVMPStationary_of_isGlobalMin_posDef`,
  `Papers.arxiv_2203_00399.ksvm_isPStationary_of_isGlobalMin`,
  `Papers.arxiv_2203_00399.isLocalMinOn_of_isKSVMPStationary`,
  `Papers.arxiv_2203_00399.ksvm_isLocalMinOn_of_isPStationary`,
  `Papers.arxiv_2203_00399.exists_ksvm_globalMin_of_posDef`
* `Papers.arxiv_2203_00399.proxL01_sub_smul_eq_self_iff`,
  `Papers.arxiv_2203_00399.ksvm_alpha_mem_Ico_of_mem_supportSet`,
  `Papers.arxiv_2203_00399.ksvmDecisionFun_eq_sum_supportSet`,
  `Papers.arxiv_2203_00399.ksvmDecisionFun_eq_label_of_mem_supportSet`,
  `Papers.arxiv_2203_00399.stoppingResiduals_eq_zero_iff_isKSVMPStationary`,
  `Papers.arxiv_2203_00399.exists_gaussianKernel_ksvm_nonempty_supportSet`

## Source correspondence

* `L01-KSVM.tex` (`arXiv:2203.00399v1`):
  - Section 3.2 Theorem 3 (`\label{gol-p}`, `\label{gol-prox1}`, `\label{gol-prox2}`, `L406-411`).
  - Section 3.3.1 (`\label{sec:alg11}`, `\label{index}`, `\label{proxm1}`, `\label{lambdaSV}`,
    `\label{proxm1222}`, `L417-462`).
  - Section 4 (`L594-598`): stopping criterion residuals $\theta_1^k$ and $\theta_2^k$.
  - Appendix A.2 Lemma A.1 (`\label{globalnew}`, `L1067-1091`) and Proofs of Theorem 3(i)–(ii)
    (`L1093-1207`).
-/

public noncomputable section

namespace Papers.arxiv_2203_00399

open Matrix Filter
open scoped InnerProductSpace RealInnerProductSpace Topology Matrix.Norms.L2Operator

/-! ### 1. Moreau-Yosida Resolvent Bridge and Spectral Reciprocal Identity -/

/-- Identification of `proxL01 γ C z` as a member of the canonical Moreau-Yosida resolvent set
`TauCeti.moreauYosidaResolvent` of the extended-real penalty
$\mathbf{u} \mapsto C \|\mathbf{u}_+\|_0$ when $\gamma > 0$ and $C > 0$. -/
theorem proxL01_mem_moreauYosidaResolvent {m : ℕ} {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C)
    (z : EuclideanSpace ℝ (Fin m)) :
    proxL01 γ C z ∈
      TauCeti.moreauYosidaResolvent
        (fun u : EuclideanSpace ℝ (Fin m) ↦ ((C * (l0PosCount u : ℝ) : ℝ) : EReal))
        (Real.toNNReal γ) z := by
  have hτ : (0 : NNReal) < Real.toNNReal γ := Real.toNNReal_pos.mpr hγ
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_iff]
  intro u _
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ z (proxL01 γ C z),
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ z u,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    Real.coe_toNNReal γ hγ.le,
    dist_comm z (proxL01 γ C z), dist_comm z u, dist_eq_norm, dist_eq_norm]
  exact proxL01_minimal hγ hC z u

/-- A real square matrix is positive definite if and only if it is positive semidefinite and has
invertible determinant. -/
theorem posDef_iff_posSemidef_and_isUnit_det {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} :
    M.PosDef ↔ M.PosSemidef ∧ IsUnit M.det := by
  rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det]

/-- When $k$ is a kernel function and $\det(\widetilde{\mathbf{K}})$ is a unit, the matrix
$\widetilde{\mathbf{K}}$ is positive definite. -/
theorem IsKernelFunction.posDef_ksvmTildeK_of_isUnit_det {m n : ℕ}
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : IsKernelFunction k) {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ}
    (hinv : IsUnit (ksvmTildeK k x y).det) : (ksvmTildeK k x y).PosDef :=
  posDef_iff_posSemidef_and_isUnit_det.mpr ⟨posSemidef_ksvmTildeK hk x y, hinv⟩

private theorem inner_toEuclideanLin_left_of_isHermitian {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, M.toEuclideanLin v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]

/-- Spectral reciprocal identity $1 / \lambda_{\max}(M^{-1}) = \lambda_{\min}(M)$ for a positive
definite real matrix $M$ ($m \ge 1$). -/
theorem inv_maxEigenvalue_inv_eq_minEigenvalue {m : ℕ} [NeZero m]
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    1 / hM.inv.isHermitian.maxEigenvalue = hM.isHermitian.minEigenvalue := by
  rw [hM.maxEigenvalue_inv, one_div, inv_inv]

/-! ### 2. Appendix A.2 Lemma A.1 (`\label{globalnew}`, `L1067-1091`) -/

/-- Quadratic upper bound (descent lemma) for a differentiable function $g$ on $\mathbb{R}^m$
whose gradient is $L$-Lipschitz continuous. -/
theorem le_add_inner_add_half_mul_norm_sq_of_lipschitzGrad {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L : ℝ} (hg : ∀ u, HasGradientAt g (gradG u) u)
    (hLip : ∀ u v, ‖gradG u - gradG v‖ ≤ L * ‖u - v‖)
    (u z : EuclideanSpace ℝ (Fin m)) :
    g z ≤ g u + ⟪gradG u, z - u⟫_ℝ + (L / 2) * ‖z - u‖ ^ 2 := by
  let d := z - u
  let φ : ℝ → ℝ := fun t ↦
    g (u + t • d) - g u - t * ⟪gradG u, d⟫_ℝ - (L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hderiv : ∀ t : ℝ,
      HasDerivAt φ (⟪gradG (u + t • d) - gradG u, d⟫_ℝ - L * t * ‖d‖ ^ 2) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ u + s • d) d t := by
      simpa using (hasDerivAt_id t).smul_const d |>.const_add u
    have hgcomp : HasDerivAt (fun s : ℝ ↦ g (u + s • d)) ⟪gradG (u + t • d), d⟫_ℝ t := by
      have hf : HasDerivAt (g ∘ fun s : ℝ ↦ u + s • d) (fderiv ℝ g (u + t • d) d) t :=
        HasFDerivAt.comp_hasDerivAt t (hg (u + t • d)).differentiableAt.hasFDerivAt hline
      rwa [(hg (u + t • d)).fderiv_apply] at hf
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradG u, d⟫_ℝ) ⟪gradG u, d⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradG u, d⟫_ℝ
    have hquad : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert (hsq.const_mul (L / 2)).mul_const (‖d‖ ^ 2) using 1
      ring
    convert ((hgcomp.sub_const (g u)).sub hlin).sub hquad using 1
    rw [inner_sub_left]
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv, sub_nonpos]
    have hlip_t : ‖gradG (u + t • d) - gradG u‖ ≤ L * (t * ‖d‖) := by
      have h1 := hLip (u + t • d) u
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at h1
    calc
      ⟪gradG (u + t • d) - gradG u, d⟫_ℝ ≤ ‖gradG (u + t • d) - gradG u‖ * ‖d‖ :=
        real_inner_le_norm _ _
      _ ≤ (L * (t * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right hlip_t (norm_nonneg d)
      _ = L * t * ‖d‖ ^ 2 := by ring
  have h10 : φ 1 ≤ φ 0 :=
    hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = g z - g u - ⟪gradG u, z - u⟫_ℝ - (L / 2) * ‖z - u‖ ^ 2 := by simp [φ, d]
  linarith

/-- If $g$ has $L$-Lipschitz continuous gradient on $\mathbb{R}^m$, $C > 0$, and $\mathbf{u}^*$
is a global minimizer of $\mathbf{u} \mapsto g(\mathbf{u}) + C \|\mathbf{u}_+\|_0$ on
$\mathbb{R}^m$, then for every $\gamma > 0$ with $\gamma L < 1$,
$\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{u}^* - \gamma \nabla g(\mathbf{u}^*)) =
\mathbf{u}^*$. -/
theorem proxL01_eq_self_of_isGlobalMin_lipschitzGrad {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L C γ : ℝ}
    {uStar : EuclideanSpace ℝ (Fin m)} (hg : ∀ u, HasGradientAt g (gradG u) u)
    (hLip : ∀ u v, ‖gradG u - gradG v‖ ≤ L * ‖u - v‖) (hC : 0 < C)
    (hmin : IsMinOn (fun u ↦ g u + C * (l0PosCount u : ℝ)) Set.univ uStar)
    (hγ : 0 < γ) (hγL : γ * L < 1) :
    proxL01 γ C (uStar - γ • gradG uStar) = uStar := by
  let lam := gradG uStar
  let z := proxL01 γ C (uStar - γ • lam)
  have hglob : g uStar + C * (l0PosCount uStar : ℝ) ≤ g z + C * (l0PosCount z : ℝ) :=
    hmin (Set.mem_univ z)
  have hdesc : g z ≤ g uStar + ⟪lam, z - uStar⟫_ℝ + (L / 2) * ‖z - uStar‖ ^ 2 :=
    le_add_inner_add_half_mul_norm_sq_of_lipschitzGrad hg hLip uStar z
  have hprox : C * (l0PosCount z : ℝ) + ‖z - (uStar - γ • lam)‖ ^ 2 / (2 * γ) ≤
      C * (l0PosCount uStar : ℝ) + ‖uStar - (uStar - γ • lam)‖ ^ 2 / (2 * γ) :=
    proxL01_minimal hγ hC (uStar - γ • lam) uStar
  have hdiv_diff :
      ‖uStar - (uStar - γ • lam)‖ ^ 2 / (2 * γ) - ‖z - (uStar - γ • lam)‖ ^ 2 / (2 * γ) =
        -⟪lam, z - uStar⟫_ℝ - (1 / (2 * γ)) * ‖z - uStar‖ ^ 2 := by
    have hnorm_diff :
        ‖uStar - (uStar - γ • lam)‖ ^ 2 - ‖z - (uStar - γ • lam)‖ ^ 2 =
          -‖z - uStar‖ ^ 2 - 2 * γ * ⟪lam, z - uStar⟫_ℝ := by
      have h1 : uStar - (uStar - γ • lam) = γ • lam := by abel
      have h2 : z - (uStar - γ • lam) = (z - uStar) + γ • lam := by abel
      rw [h1, h2, @norm_add_sq_real, real_inner_smul_right, real_inner_comm (z - uStar) lam]
      ring
    rw [← sub_div, hnorm_diff]
    field_simp [(by positivity : 2 * γ ≠ 0)]
    ring
  have hineq : 0 ≤ (L / 2 - 1 / (2 * γ)) * ‖z - uStar‖ ^ 2 := by linarith
  have hmul : (1 - γ * L) * ‖z - uStar‖ ^ 2 ≤ 0 := by
    have hscaled := mul_nonneg (by positivity : 0 ≤ 2 * γ) hineq
    have hident : 2 * γ * ((L / 2 - 1 / (2 * γ)) * ‖z - uStar‖ ^ 2) =
        -(1 - γ * L) * ‖z - uStar‖ ^ 2 := by
      field_simp [hγ.ne']
      ring
    linarith
  have hsq0 : ‖z - uStar‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hγL)) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Interval form $\gamma \in (0, 1/L)$ of proximal stationarity at a global minimizer when $g$
has $L$-Lipschitz continuous gradient. -/
theorem proxL01_eq_self_of_isGlobalMin_lt_inv {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L C γ : ℝ}
    {uStar : EuclideanSpace ℝ (Fin m)} (hg : ∀ u, HasGradientAt g (gradG u) u)
    (hLip : ∀ u v, ‖gradG u - gradG v‖ ≤ L * ‖u - v‖) (hC : 0 < C)
    (hmin : IsMinOn (fun u ↦ g u + C * (l0PosCount u : ℝ)) Set.univ uStar)
    (hγ : 0 < γ) (hγL : γ < 1 / L) :
    proxL01 γ C (uStar - γ • gradG uStar) = uStar := by
  have hL : 0 < L := one_div_pos.mp (hγ.trans hγL)
  exact proxL01_eq_self_of_isGlobalMin_lipschitzGrad hg hLip hC hmin hγ ((lt_div_iff₀ hL).mp hγL)

/-- Proximal stationarity at a global minimizer stated directly in terms of `gradient g` for a
differentiable function $g : \mathbb{R}^m \to \mathbb{R}$. -/
theorem proxL01_eq_self_of_isGlobalMin_gradient {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {L C γ : ℝ}
    {uStar : EuclideanSpace ℝ (Fin m)} (hg : Differentiable ℝ g)
    (hLip : ∀ u v, ‖gradient g u - gradient g v‖ ≤ L * ‖u - v‖) (hC : 0 < C)
    (hmin : IsMinOn (fun u ↦ g u + C * (l0PosCount u : ℝ)) Set.univ uStar)
    (hγ : 0 < γ) (hγL : γ * L < 1) :
    proxL01 γ C (uStar - γ • gradient g uStar) = uStar :=
  proxL01_eq_self_of_isGlobalMin_lipschitzGrad (fun u ↦ (hg u).hasGradientAt) hLip hC hmin hγ hγL

/-- Proximal stationarity at a global minimizer stated with `LipschitzWith` on the gradient
map. -/
theorem proxL01_eq_self_of_isGlobalMin_lipschitzWith {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {K : NNReal} {C γ : ℝ}
    {uStar : EuclideanSpace ℝ (Fin m)} (hg : ∀ u, HasGradientAt g (gradG u) u)
    (hLip : LipschitzWith K gradG) (hC : 0 < C)
    (hmin : IsMinOn (fun u ↦ g u + C * (l0PosCount u : ℝ)) Set.univ uStar)
    (hγ : 0 < γ) (hγK : γ * (K : ℝ) < 1) :
    proxL01 γ C (uStar - γ • gradG uStar) = uStar := by
  refine proxL01_eq_self_of_isGlobalMin_lipschitzGrad hg (fun u v ↦ ?_) hC hmin hγ hγK
  simpa [dist_eq_norm] using hLip.dist_le_mul u v

/-! ### 3. Section 3.2 Theorem 3 (`\label{gol-p}`) and Global Minimizer Existence -/

private theorem hasGradientAt_shifted_quadForm {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsHermitian) (e u : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun w ↦ (1 / 2 : ℝ) * ⟪w - e, B.toEuclideanLin (w - e)⟫_ℝ)
      (B.toEuclideanLin (u - e)) u := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h : EuclideanSpace ℝ (Fin m) ↦
      (1 / 2 : ℝ) * ⟪(u + h) - e, B.toEuclideanLin ((u + h) - e)⟫_ℝ -
        (1 / 2 : ℝ) * ⟪u - e, B.toEuclideanLin (u - e)⟫_ℝ -
        ⟪B.toEuclideanLin (u - e), h⟫_ℝ) =
      fun h ↦ (1 / 2 : ℝ) * ⟪h, B.toEuclideanLin h⟫_ℝ := by
    ext h
    have hsplit : (u + h) - e = (u - e) + h := by abel
    rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right,
      ← inner_toEuclideanLin_left_of_isHermitian hB (u - e) h,
      real_inner_comm h (B.toEuclideanLin (u - e))]
    ring
  rw [hrem, Asymptotics.isLittleO_iff]
  intro c hc
  let M := ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B‖ + 1
  have hMpos : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin m))
      (div_pos hc hMpos)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hBh : ‖B.toEuclideanLin h‖ ≤ M * ‖h‖ := by
    have h1 : ‖B.toEuclideanLin h‖ ≤
        ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B‖ * ‖h‖ := by
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
      exact (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B).le_opNorm h
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg h))
  calc
    ‖(1 / 2 : ℝ) * ⟪h, B.toEuclideanLin h⟫_ℝ‖
        = (1 / 2 : ℝ) * ‖⟪h, B.toEuclideanLin h⟫_ℝ‖ := by
          rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * (‖h‖ * ‖B.toEuclideanLin h‖) := by
          gcongr
          exact norm_inner_le_norm h _
    _ ≤ (1 / 2 : ℝ) * (‖h‖ * (M * ‖h‖)) := by gcongr
    _ ≤ (M * ‖h‖) * ‖h‖ := by
          have hnn : 0 ≤ M * ‖h‖ ^ 2 := by positivity
          linarith
    _ ≤ c * ‖h‖ :=
          mul_le_mul_of_nonneg_right (by linarith [(lt_div_iff₀ hMpos).mp hh]) (norm_nonneg h)

private theorem isKSVMFeasible_iff_alpha_eq_inv {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    (hdet : IsUnit tildeK.det) (α u : EuclideanSpace ℝ (Fin m)) :
    IsKSVMFeasible tildeK α u ↔ α = tildeK⁻¹.toEuclideanLin (u - onesVec m) := by
  rw [isKSVMFeasible_iff]
  constructor
  · intro hfeas
    have hKα : tildeK.toEuclideanLin α = u - onesVec m := by rw [← hfeas]; abel
    have hleft : tildeK⁻¹.toEuclideanLin (tildeK.toEuclideanLin α) = α := by
      apply WithLp.ofLp_injective 2
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]
    rw [← hleft, hKα]
  · intro hα
    have hright : tildeK.toEuclideanLin (tildeK⁻¹.toEuclideanLin (u - onesVec m)) =
        u - onesVec m := by
      apply WithLp.ofLp_injective 2
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet]
    rw [hα, hright]
    abel

private theorem ksvmObjective_eq_reduced {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    (hdet : IsUnit tildeK.det) (C : ℝ) {α u : EuclideanSpace ℝ (Fin m)}
    (hfeas : IsKSVMFeasible tildeK α u) :
    ksvmObjective tildeK C (α, u) =
      (1 / 2 : ℝ) * ⟪u - onesVec m, tildeK⁻¹.toEuclideanLin (u - onesVec m)⟫_ℝ +
        C * (l0PosCount u : ℝ) := by
  have hα : α = tildeK⁻¹.toEuclideanLin (u - onesVec m) :=
    (isKSVMFeasible_iff_alpha_eq_inv hdet α u).mp hfeas
  rw [isKSVMFeasible_iff] at hfeas
  have hKα : tildeK.toEuclideanLin α = u - onesVec m := by rw [← hfeas]; abel
  rw [ksvmObjective_mk, hKα, hα, real_inner_comm]

/-- If $\widetilde{\mathbf{K}}$ is positive definite ($m \ge 1$) and $(\alpha, \mathbf{u})$ is a
global minimizer of `ksvmObjective tildeK C` on `ksvmFeasibleSet tildeK` for $C > 0$, then
$(\alpha, \mathbf{u})$ is a P-stationary point of $L_{0/1}$-KSVM for every
$0 < \gamma < 1 / \lambda_{\max}(\widetilde{\mathbf{K}}^{-1})$. -/
theorem isKSVMPStationary_of_isGlobalMin_posDef {m : ℕ} [NeZero m]
    {tildeK : Matrix (Fin m) (Fin m) ℝ} {C γ : ℝ} {α u : EuclideanSpace ℝ (Fin m)}
    (hK : tildeK.PosDef) (hC : 0 < C) (hfeas : (α, u) ∈ ksvmFeasibleSet tildeK)
    (hmin : IsMinOn (ksvmObjective tildeK C) (ksvmFeasibleSet tildeK) (α, u))
    (hγ : 0 < γ) (hγMax : γ < 1 / hK.inv.isHermitian.maxEigenvalue) :
    IsKSVMPStationary tildeK C γ α u := by
  have hdet : IsUnit tildeK.det := (Matrix.isUnit_iff_isUnit_det tildeK).mp hK.isUnit
  rw [mem_ksvmFeasibleSet_iff] at hfeas
  have hα : α = tildeK⁻¹.toEuclideanLin (u - onesVec m) :=
    (isKSVMFeasible_iff_alpha_eq_inv hdet α u).mp hfeas
  let g : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun w ↦ (1 / 2 : ℝ) * ⟪w - onesVec m, tildeK⁻¹.toEuclideanLin (w - onesVec m)⟫_ℝ
  let gradG : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun w ↦ tildeK⁻¹.toEuclideanLin (w - onesVec m)
  have hg : ∀ w, HasGradientAt g (gradG w) w :=
    fun w ↦ hasGradientAt_shifted_quadForm hK.inv.isHermitian (onesVec m) w
  have hLip : ∀ w₁ w₂, ‖gradG w₁ - gradG w₂‖ ≤
      hK.inv.isHermitian.maxEigenvalue * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    have hsub : gradG w₁ - gradG w₂ = tildeK⁻¹.toEuclideanLin (w₁ - w₂) := by
      simp only [gradG, ← map_sub]
      congr 1
      abel
    rw [hsub, hK.maxEigenvalue_inv]
    exact hK.norm_toEuclideanLin_inv_le (w₁ - w₂)
  have hu_min : IsMinOn (fun w ↦ g w + C * (l0PosCount w : ℝ)) Set.univ u := by
    intro w _
    have hw_feas : IsKSVMFeasible tildeK (gradG w) w :=
      (isKSVMFeasible_iff_alpha_eq_inv hdet (gradG w) w).mpr rfl
    have hle : ksvmObjective tildeK C (α, u) ≤ ksvmObjective tildeK C (gradG w, w) :=
      hmin (mem_ksvmFeasibleSet_iff.mpr hw_feas)
    rwa [ksvmObjective_eq_reduced hdet C hfeas, ksvmObjective_eq_reduced hdet C hw_feas] at hle
  have hprox : proxL01 γ C (u - γ • gradG u) = u :=
    proxL01_eq_self_of_isGlobalMin_lt_inv hg hLip hC hu_min hγ hγMax
  rw [isKSVMPStationary_def]
  refine ⟨hγ, hfeas, ?_⟩
  have hα_grad : α = gradG u := hα
  rwa [hα_grad]

/-- Matrix-level global-to-P-stationary optimality condition stated in terms of the smallest
eigenvalue $0 < \gamma < \lambda_{\min}(\widetilde{\mathbf{K}})$. -/
theorem isKSVMPStationary_of_isGlobalMin_lt_minEigenvalue {m : ℕ} [NeZero m]
    {tildeK : Matrix (Fin m) (Fin m) ℝ} {C γ : ℝ} {α u : EuclideanSpace ℝ (Fin m)}
    (hK : tildeK.PosDef) (hC : 0 < C) (hfeas : (α, u) ∈ ksvmFeasibleSet tildeK)
    (hmin : IsMinOn (ksvmObjective tildeK C) (ksvmFeasibleSet tildeK) (α, u))
    (hγ : 0 < γ) (hγMin : γ < hK.isHermitian.minEigenvalue) :
    IsKSVMPStationary tildeK C γ α u := by
  rw [← inv_maxEigenvalue_inv_eq_minEigenvalue hK] at hγMin
  exact isKSVMPStationary_of_isGlobalMin_posDef hK hC hfeas hmin hγ hγMin

/-- For any kernel function $k$ with invertible $\widetilde{\mathbf{K}}$ ($m \ge 1$) and $C > 0$:
1. $1 / \lambda_{\max}(\widetilde{\mathbf{K}}^{-1}) = \lambda_{\min}(\widetilde{\mathbf{K}}) > 0$;
2. Every global minimizer $(\alpha, \mathbf{u})$ of $L_{0/1}$-KSVM is a P-stationary point for all
   $0 < \gamma < \lambda_{\min}(\widetilde{\mathbf{K}})$. -/
theorem ksvm_isPStationary_of_isGlobalMin {m n : ℕ} [NeZero m]
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C : ℝ}
    (hk : IsKernelFunction k) (hinv : IsUnit (ksvmTildeK k x y).det) (hC : 0 < C) :
    let hPosDef : (ksvmTildeK k x y).PosDef :=
      posDef_iff_posSemidef_and_isUnit_det.mpr ⟨posSemidef_ksvmTildeK hk x y, hinv⟩
    (1 / hPosDef.inv.isHermitian.maxEigenvalue = hPosDef.isHermitian.minEigenvalue ∧
      0 < hPosDef.isHermitian.minEigenvalue) ∧
      ∀ (α u : EuclideanSpace ℝ (Fin m)),
        (α, u) ∈ ksvmFeasibleSet (ksvmTildeK k x y) →
        IsMinOn (ksvmObjective (ksvmTildeK k x y) C) (ksvmFeasibleSet (ksvmTildeK k x y)) (α, u) →
        ∀ γ : ℝ, 0 < γ → γ < hPosDef.isHermitian.minEigenvalue →
          IsKSVMPStationary (ksvmTildeK k x y) C γ α u := by
  let hPosDef : (ksvmTildeK k x y).PosDef :=
    posDef_iff_posSemidef_and_isUnit_det.mpr ⟨posSemidef_ksvmTildeK hk x y, hinv⟩
  refine ⟨⟨inv_maxEigenvalue_inv_eq_minEigenvalue hPosDef, hPosDef.minEigenvalue_pos⟩, ?_⟩
  intro α u hfeas hmin γ hγ hγMin
  exact isKSVMPStationary_of_isGlobalMin_lt_minEigenvalue hPosDef hC hfeas hmin hγ hγMin

private theorem alpha_bounds_of_proxL01_eq_self {m : ℕ} {γ C : ℝ}
    {α u : EuclideanSpace ℝ (Fin m)} (hγ : 0 < γ)
    (hprox : proxL01 γ C (u - γ • α) = u) :
    (∀ i : Fin m, u i = 0 → -√(2 * C / γ) ≤ α i ∧ α i ≤ 0) ∧
      (∀ i : Fin m, u i ≠ 0 → α i = 0) := by
  constructor
  · intro i hui
    have hi : proxL01Coord γ C (u i - γ * α i) = u i := by
      simpa [proxL01_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hprox
    rw [hui, zero_sub, proxL01Coord_def] at hi
    by_cases hmem : 0 < -(γ * α i) ∧ -(γ * α i) ≤ √(2 * γ * C)
    · have hα_neg : α i < 0 := by nlinarith [hmem.1]
      have hdiv : -α i ≤ √(2 * γ * C) / γ := (le_div_iff₀ hγ).mpr (by linarith [hmem.2])
      have hsqrt_eq : √(2 * γ * C) / γ = √(2 * C / γ) := by
        have h2γC_pos : 0 < 2 * γ * C := by
          by_contra hle
          have h0 : √(2 * γ * C) = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle)
          linarith [hmem.1, hmem.2]
        conv_lhs =>
          arg 2
          rw [← Real.sqrt_sq hγ.le]
        rw [← Real.sqrt_div h2γC_pos.le]
        congr 1
        field_simp [hγ.ne']
      rw [hsqrt_eq] at hdiv
      exact ⟨by linarith, hα_neg.le⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem] at hi
      have hα0 : α i = 0 := by nlinarith [hi]
      rw [hα0]
      exact ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), le_rfl⟩
  · intro i hui
    have hi : proxL01Coord γ C (u i - γ * α i) = u i := by
      simpa [proxL01_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hprox
    rcases proxL01Coord_eq_zero_or_self γ C (u i - γ * α i) with h0 | hself
    · exact absurd (h0 ▸ hi).symm hui
    · rw [hself] at hi
      nlinarith

/-- For any symmetric positive semidefinite matrix $\widetilde{\mathbf{K}}$ (with no invertibility
assumption) and $C > 0$, every P-stationary point $(\alpha^*, \mathbf{u}^*)$ of $L_{0/1}$-KSVM is
feasible and a local minimizer of `ksvmObjective tildeK C` on `ksvmFeasibleSet tildeK`. -/
theorem isLocalMinOn_of_isKSVMPStationary {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {C γ : ℝ} {αStar uStar : EuclideanSpace ℝ (Fin m)}
    (hK : tildeK.PosSemidef) (hC : 0 < C)
    (hstat : IsKSVMPStationary tildeK C γ αStar uStar) :
    (αStar, uStar) ∈ ksvmFeasibleSet tildeK ∧
      IsLocalMinOn (ksvmObjective tildeK C) (ksvmFeasibleSet tildeK) (αStar, uStar) := by
  rw [isKSVMPStationary_def] at hstat
  obtain ⟨hγ, hfeasStar, hproxStar⟩ := hstat
  refine ⟨mem_ksvmFeasibleSet_iff.mpr hfeasStar, ?_⟩
  obtain ⟨hα_zero, hα_nonzero⟩ := alpha_bounds_of_proxL01_eq_self hγ hproxStar
  let q : EuclideanSpace ℝ (Fin m) → ℝ := fun α ↦ ⟪α, tildeK.toEuclideanLin α⟫_ℝ
  have hq_cont : Continuous q := by
    have hclm : q = fun α ↦ ⟪α, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) tildeK α⟫_ℝ := by
      ext α; simp [q]
    rw [hclm]
    exact continuous_id.inner (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) tildeK).continuous
  have hU_alpha : {α : EuclideanSpace ℝ (Fin m) | |q α - q αStar| < 2 * C} ∈ 𝓝 αStar := by
    have hopen : IsOpen {α : EuclideanSpace ℝ (Fin m) | |q α - q αStar| < 2 * C} :=
      isOpen_lt (hq_cont.sub continuous_const).abs continuous_const
    exact hopen.mem_nhds (by simp [hC])
  have hU_u : {u : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 < uStar i → 0 < u i} ∈ 𝓝 uStar := by
    have hEq : {u : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 < uStar i → 0 < u i} =
        ⋂ i : Fin m, {u : EuclideanSpace ℝ (Fin m) | 0 < uStar i → 0 < u i} := by ext u; simp
    rw [hEq, Filter.iInter_mem]
    intro i
    by_cases hi : 0 < uStar i
    · have hopen : IsOpen {u : EuclideanSpace ℝ (Fin m) | 0 < u i} :=
        isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)
      simpa [hi] using hopen.mem_nhds hi
    · simp [hi]
  have hW_nhds :
      {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
        |q p.1 - q αStar| < 2 * C ∧ ∀ i : Fin m, 0 < uStar i → 0 < p.2 i} ∈
        𝓝 (αStar, uStar) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hU_alpha hU_u
  filter_upwards [mem_nhdsWithin_of_mem_nhds hW_nhds, self_mem_nhdsWithin] with ⟨α, u⟩ hW hfeas
  obtain ⟨hq_close, hu_pos_keep⟩ := hW
  rw [mem_ksvmFeasibleSet_iff] at hfeas
  have hsub_sub :
      (Finset.univ.filter fun i : Fin m ↦ 0 < uStar i) ⊆
        (Finset.univ.filter fun i : Fin m ↦ 0 < u i) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hu_pos_keep i hi
  have hl0_le : l0PosCount uStar ≤ l0PosCount u := by
    rw [l0PosCount_eq_card_pos, l0PosCount_eq_card_pos]
    exact Finset.card_le_card hsub_sub
  by_cases hcase : ∀ i : Fin m, uStar i = 0 → u i ≤ 0
  · have hKdiff : tildeK.toEuclideanLin (α - αStar) = u - uStar := by
      rw [isKSVMFeasible_iff] at hfeas hfeasStar
      have h1 : tildeK.toEuclideanLin α = u - onesVec m := by rw [← hfeas]; abel
      have h2 : tildeK.toEuclideanLin αStar = uStar - onesVec m := by rw [← hfeasStar]; abel
      rw [map_sub, h1, h2]
      abel
    have hpsd_diff : 0 ≤ ⟪α - αStar, tildeK.toEuclideanLin (α - αStar)⟫_ℝ := by
      have hdot := hK.dotProduct_mulVec_nonneg (α - αStar).ofLp
      have heq : star (α - αStar).ofLp ⬝ᵥ (tildeK *ᵥ (α - αStar).ofLp) =
          ⟪α - αStar, tildeK.toEuclideanLin (α - αStar)⟫_ℝ := by
        simp only [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, star_trivial,
          RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rwa [← heq]
    have hquad_id :
        (1 / 2 : ℝ) * q α - (1 / 2 : ℝ) * q αStar =
          (1 / 2 : ℝ) * ⟪α - αStar, tildeK.toEuclideanLin (α - αStar)⟫_ℝ +
            ⟪αStar, tildeK.toEuclideanLin (α - αStar)⟫_ℝ := by
      dsimp [q]
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        ← inner_toEuclideanLin_left_of_isHermitian hK.isHermitian α αStar,
        real_inner_comm (tildeK.toEuclideanLin α) αStar]
      ring
    have hinner_nonneg : 0 ≤ ⟪αStar, u - uStar⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      by_cases hi0 : uStar i = 0
      · rw [hi0, sub_zero]
        exact mul_nonneg_of_nonpos_of_nonpos (hcase i hi0) (hα_zero i hi0).2
      · rw [hα_nonzero i hi0, mul_zero]
    have hq_ge : (1 / 2 : ℝ) * q αStar ≤ (1 / 2 : ℝ) * q α := by
      have hlin : ⟪αStar, tildeK.toEuclideanLin (α - αStar)⟫_ℝ = ⟪αStar, u - uStar⟫_ℝ := by
        rw [hKdiff]
      linarith
    have hc_ge : C * (l0PosCount uStar : ℝ) ≤ C * (l0PosCount u : ℝ) := by gcongr
    rw [ksvmObjective_mk, ksvmObjective_mk]
    dsimp [q] at hq_ge
    linarith
  · push Not at hcase
    obtain ⟨i₀, hi₀_zero, hi₀_pos⟩ := hcase
    have hl0_lt : l0PosCount uStar < l0PosCount u := by
      rw [l0PosCount_eq_card_pos, l0PosCount_eq_card_pos]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_sub, fun hEq ↦ ?_⟩)
      have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < u i) := by simp [hi₀_pos]
      rw [← hEq] at hmem
      simp [hi₀_zero] at hmem
    have hl0_step : (l0PosCount uStar : ℝ) + 1 ≤ (l0PosCount u : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hl0_lt
    have hq_bound : q αStar - q α ≤ 2 * C := by linarith [(abs_lt.mp hq_close).1]
    have hc_step : C * (l0PosCount uStar : ℝ) + C ≤ C * (l0PosCount u : ℝ) := by nlinarith
    rw [ksvmObjective_mk, ksvmObjective_mk]
    dsimp [q] at hq_bound
    linarith

/-- For any kernel function $k$, training dataset $(x, y)$, and $C > 0$, every P-stationary point
$(\alpha^*, \mathbf{u}^*)$ of $L_{0/1}$-KSVM is feasible and a local minimizer of $L_{0/1}$-KSVM
(with zero invertibility assumption on $\widetilde{\mathbf{K}}$). -/
theorem ksvm_isLocalMinOn_of_isPStationary {m n : ℕ}
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C γ : ℝ}
    {αStar uStar : EuclideanSpace ℝ (Fin m)}
    (hk : IsKernelFunction k) (hC : 0 < C)
    (hstat : IsKSVMPStationary (ksvmTildeK k x y) C γ αStar uStar) :
    (αStar, uStar) ∈ ksvmFeasibleSet (ksvmTildeK k x y) ∧
      IsLocalMinOn (ksvmObjective (ksvmTildeK k x y) C)
        (ksvmFeasibleSet (ksvmTildeK k x y)) (αStar, uStar) :=
  isLocalMinOn_of_isKSVMPStationary (posSemidef_ksvmTildeK hk x y) hC hstat

/-- For any positive definite matrix $\widetilde{\mathbf{K}}$ and $C > 0$, the non-convex
discontinuous $L_{0/1}$-KSVM problem attains a global minimum on `ksvmFeasibleSet tildeK`. -/
theorem exists_ksvm_globalMin_of_posDef {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ} {C : ℝ}
    (hK : tildeK.PosDef) (hC : 0 < C) :
    ∃ p ∈ ksvmFeasibleSet tildeK,
      IsMinOn (ksvmObjective tildeK C) (ksvmFeasibleSet tildeK) p := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨(0, 0), ?_, fun p _ ↦ ?_⟩
    · rw [mem_ksvmFeasibleSet_iff, isKSVMFeasible_iff]
      exact Subsingleton.elim _ _
    · rw [Subsingleton.elim p (0, 0)]
      exact le_rfl
  · have : NeZero m := ⟨hm⟩
    have hdet : IsUnit tildeK.det := (Matrix.isUnit_iff_isUnit_det tildeK).mp hK.isUnit
    let B := tildeK⁻¹
    have hB : B.PosDef := hK.inv
    let μ := hB.isHermitian.minEigenvalue
    have hμ : 0 < μ := hB.minEigenvalue_pos
    let q : EuclideanSpace ℝ (Fin m) → ℝ :=
      fun u ↦ (1 / 2 : ℝ) * ⟪u - onesVec m, B.toEuclideanLin (u - onesVec m)⟫_ℝ
    have hq_cont : Continuous q :=
      continuous_iff_continuousAt.mpr fun u ↦
        (hasGradientAt_shifted_quadForm hB.isHermitian (onesVec m) u).continuousAt
    have hq_coercive : ∀ u : EuclideanSpace ℝ (Fin m), (μ / 2) * ‖u - onesVec m‖ ^ 2 ≤ q u :=
      fun u ↦ by
        have hray : μ * ‖u - onesVec m‖ ^ 2 ≤
            ⟪u - onesVec m, B.toEuclideanLin (u - onesVec m)⟫_ℝ := by
          simpa [μ] using hB.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (u - onesVec m)
        dsimp [q]
        linarith
    have hq0_nonneg : 0 ≤ q 0 :=
      (by positivity : 0 ≤ (μ / 2) * ‖(0 : EuclideanSpace ℝ (Fin m)) - onesVec m‖ ^ 2).trans
        (hq_coercive 0)
    let R : ℝ := max ‖onesVec m‖ (√(2 * q 0 / μ))
    let polySet : Finset (Fin m) → Set (EuclideanSpace ℝ (Fin m)) :=
      fun S ↦ {u : EuclideanSpace ℝ (Fin m) | ∀ i ∈ S, u i ≤ 0}
    have hex_S : ∀ S : Finset (Fin m), ∃ uS ∈ polySet S, ∀ u ∈ polySet S, q uS ≤ q u := by
      intro S
      let KS := Metric.closedBall (onesVec m) R ∩ polySet S
      have hpoly_closed : IsClosed (polySet S) := by
        have hEq : polySet S = ⋂ i ∈ S, {u : EuclideanSpace ℝ (Fin m) | u i ≤ 0} := by
          ext u; simp [polySet]
        rw [hEq]
        exact isClosed_biInter fun i _ ↦ isClosed_Iic.preimage (PiLp.continuous_apply 2 _ i)
      have hKS_compact : IsCompact KS :=
        (ProperSpace.isCompact_closedBall (onesVec m) R).inter_right hpoly_closed
      have h0_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ KS :=
        ⟨by rw [Metric.mem_closedBall, dist_zero_left]; exact le_max_left _ _, fun _ _ ↦ le_rfl⟩
      obtain ⟨uS, huS_mem, huS_min⟩ :=
        hKS_compact.exists_isMinOn ⟨0, h0_mem⟩ hq_cont.continuousOn
      refine ⟨uS, huS_mem.2, fun u hu ↦ ?_⟩
      by_cases hball : u ∈ Metric.closedBall (onesVec m) R
      · exact huS_min ⟨hball, hu⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hball
        have hgt_sqrt : √(2 * q 0 / μ) < ‖u - onesVec m‖ := (le_max_right _ _).trans_lt hball
        have hsq_gt : 2 * q 0 / μ < ‖u - onesVec m‖ ^ 2 := by
          calc
            2 * q 0 / μ = √(2 * q 0 / μ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            _ < ‖u - onesVec m‖ ^ 2 :=
              pow_lt_pow_left₀ hgt_sqrt (Real.sqrt_nonneg _) (by decide)
        have hq0_lt : q 0 < q u := by
          have h1 : q 0 < (μ / 2) * ‖u - onesVec m‖ ^ 2 := by
            linarith [(div_lt_iff₀ hμ).mp hsq_gt]
          exact h1.trans_le (hq_coercive u)
        exact (huS_min h0_mem).trans hq0_lt.le
    choose uOpt huOpt_mem huOpt_min using hex_S
    let pieceVal : Finset (Fin m) → ℝ :=
      fun S ↦ q (uOpt S) + C * ((Finset.univ \ S).card : ℝ)
    obtain ⟨SStar, _, hSStar_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Finset (Fin m))) pieceVal
        Finset.univ_nonempty
    let uStar := uOpt SStar
    let αStar := B.toEuclideanLin (uStar - onesVec m)
    have hfeasStar : IsKSVMFeasible tildeK αStar uStar :=
      (isKSVMFeasible_iff_alpha_eq_inv hdet αStar uStar).mpr rfl
    have hl0_uStar : l0PosCount uStar ≤ (Finset.univ \ SStar).card := by
      rw [l0PosCount_eq_card_pos]
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact fun hiS ↦ (huOpt_mem SStar i hiS).not_gt hi
    refine ⟨(αStar, uStar), mem_ksvmFeasibleSet_iff.mpr hfeasStar, ?_⟩
    rintro ⟨α, u⟩ hfeas
    rw [mem_ksvmFeasibleSet_iff] at hfeas
    let Su : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ u i ≤ 0
    have hu_mem : u ∈ polySet Su := fun i hi ↦ by simpa [Su] using hi
    have hcard_Su : (Finset.univ \ Su).card = l0PosCount u := by
      rw [l0PosCount_eq_card_pos]
      congr 1
      ext i
      simp [Su, not_le]
    calc
      ksvmObjective tildeK C (αStar, uStar)
          = q uStar + C * (l0PosCount uStar : ℝ) := ksvmObjective_eq_reduced hdet C hfeasStar
      _ ≤ q uStar + C * ((Finset.univ \ SStar).card : ℝ) := by
            have hcast : (l0PosCount uStar : ℝ) ≤ ((Finset.univ \ SStar).card : ℝ) := by
              exact_mod_cast hl0_uStar
            nlinarith
      _ ≤ pieceVal Su := hSStar_min Su (Finset.mem_univ Su)
      _ = q (uOpt Su) + C * (l0PosCount u : ℝ) := by simp [pieceVal, hcard_Su]
      _ ≤ q u + C * (l0PosCount u : ℝ) := by linarith [huOpt_min Su u hu_mem]
      _ = ksvmObjective tildeK C (α, u) := (ksvmObjective_eq_reduced hdet C hfeas).symm

/-! ### 4. Section 3.3.1 Support Vectors (`\label{sec:alg11}`) and Section 4 Stopping Residuals -/

/-- On the support-vector index set $T^*$ (`ksvmSupportSet`), the proximal operator vanishes:
$(\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{u} - \gamma \alpha))_{T^*} = \mathbf{0}$. -/
theorem maskVec_ksvmSupportSet_proxL01 {m : ℕ} (γ C : ℝ)
    (α u : EuclideanSpace ℝ (Fin m)) :
    maskVec (ksvmSupportSet γ C α u) (proxL01 γ C (u - γ • α)) = 0 := by
  ext i
  by_cases hi : i ∈ ksvmSupportSet γ C α u
  · rw [maskVec_apply_of_mem _ hi, proxL01_apply]
    simpa using proxL01Coord_of_mem_Ioc (mem_ksvmSupportSet_iff.mp hi)
  · simp [maskVec_apply_of_notMem _ hi]

/-- On the complement $\overline{T}^*$ of `ksvmSupportSet`, the proximal operator acts as the
identity: $(\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{u} - \gamma \alpha))_{\overline{T}^*}
= (\mathbf{u} - \gamma \alpha)_{\overline{T}^*}$. -/
theorem maskVec_compl_ksvmSupportSet_proxL01 {m : ℕ} (γ C : ℝ)
    (α u : EuclideanSpace ℝ (Fin m)) :
    maskVec (ksvmSupportSet γ C α u)ᶜ (proxL01 γ C (u - γ • α)) =
      maskVec (ksvmSupportSet γ C α u)ᶜ (u - γ • α) := by
  ext i
  by_cases hi : i ∈ ksvmSupportSet γ C α u
  · have hni : i ∉ (ksvmSupportSet γ C α u)ᶜ := by simp [hi]
    rw [maskVec_apply_of_notMem _ hni, maskVec_apply_of_notMem _ hni]
  · have hci : i ∈ (ksvmSupportSet γ C α u)ᶜ := by simp [hi]
    rw [maskVec_apply_of_mem _ hci, maskVec_apply_of_mem _ hci, proxL01_apply]
    have hnot : u i - γ * α i ∉ Set.Ioc 0 (√(2 * γ * C)) := by simpa [Set.mem_Ioc] using hi
    simpa using proxL01Coord_of_notMem_Ioc hnot

/-- Coordinatewise support-vector block equivalence: for $\gamma > 0$,
$\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{u} - \gamma \alpha) = \mathbf{u}$ holds if and
only if $u_i = 0$ for all $i \in T^*$ and $\alpha_i = 0$ for all $i \notin T^*$. -/
theorem proxL01_sub_smul_eq_self_iff_forall {m : ℕ} {γ C : ℝ}
    {α u : EuclideanSpace ℝ (Fin m)} (hγ : 0 < γ) :
    proxL01 γ C (u - γ • α) = u ↔
      (∀ i ∈ ksvmSupportSet γ C α u, u i = 0) ∧
        (∀ i ∉ ksvmSupportSet γ C α u, α i = 0) := by
  constructor
  · intro hprox
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hprox
      rw [proxL01_apply] at hcoord
      have h0 := proxL01Coord_of_mem_Ioc (mem_ksvmSupportSet_iff.mp hi)
      simpa [h0] using hcoord.symm
    · have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hprox
      rw [proxL01_apply] at hcoord
      have hnot : u i - γ * α i ∉ Set.Ioc 0 (√(2 * γ * C)) := by simpa [Set.mem_Ioc] using hi
      have heq : u i - γ * α i = u i := by
        simpa [proxL01Coord_of_notMem_Ioc hnot] using hcoord
      nlinarith
  · rintro ⟨hu0, hα0⟩
    ext i
    rw [proxL01_apply]
    by_cases hi : i ∈ ksvmSupportSet γ C α u
    · simpa [hu0 i hi] using proxL01Coord_of_mem_Ioc (mem_ksvmSupportSet_iff.mp hi)
    · have hnot : u i - γ * α i ∉ Set.Ioc 0 (√(2 * γ * C)) := by simpa [Set.mem_Ioc] using hi
      simpa [hα0 i hi] using proxL01Coord_of_notMem_Ioc hnot

/-- Masked-vector support-vector block equivalence: for $\gamma > 0$,
$\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{u} - \gamma \alpha) = \mathbf{u}
\Longleftrightarrow \mathbf{u}_{T^*} = \mathbf{0} \wedge \alpha_{\overline{T}^*} = \mathbf{0}$. -/
theorem proxL01_sub_smul_eq_self_iff {m : ℕ} {γ C : ℝ} {α u : EuclideanSpace ℝ (Fin m)}
    (hγ : 0 < γ) :
    proxL01 γ C (u - γ • α) = u ↔
      maskVec (ksvmSupportSet γ C α u) u = 0 ∧
        maskVec (ksvmSupportSet γ C α u)ᶜ α = 0 := by
  rw [proxL01_sub_smul_eq_self_iff_forall hγ]
  constructor
  · rintro ⟨hu0, hα0⟩
    refine ⟨?_, ?_⟩
    · ext i
      by_cases hi : i ∈ ksvmSupportSet γ C α u
      · simp [maskVec_apply_of_mem _ hi, hu0 i hi]
      · simp [maskVec_apply_of_notMem _ hi]
    · ext i
      by_cases hi : i ∈ ksvmSupportSet γ C α u
      · simp [maskVec_apply_of_notMem _ (show i ∉ (ksvmSupportSet γ C α u)ᶜ by simp [hi])]
      · simp [maskVec_apply_of_mem _ (show i ∈ (ksvmSupportSet γ C α u)ᶜ by simp [hi]), hα0 i hi]
  · rintro ⟨hu_mask, hα_mask⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simpa [maskVec_apply_of_mem _ hi] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hu_mask
    · simpa [maskVec_apply_of_mem _ (show i ∈ (ksvmSupportSet γ C α u)ᶜ by simp [hi])] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hα_mask

/-- If $\gamma > 0$ and $\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{u} - \gamma \alpha) =
\mathbf{u}$, then every $i \in T^*$ satisfies $\alpha_i \in [-\sqrt{2 C / \gamma}, 0)$. -/
theorem ksvm_alpha_mem_Ico_of_mem_supportSet {m : ℕ} {γ C : ℝ}
    {α u : EuclideanSpace ℝ (Fin m)} {i : Fin m} (hγ : 0 < γ)
    (hprox : proxL01 γ C (u - γ • α) = u) (hi : i ∈ ksvmSupportSet γ C α u) :
    -√(2 * C / γ) ≤ α i ∧ α i < 0 := by
  have hu0 : u i = 0 := ((proxL01_sub_smul_eq_self_iff_forall hγ).mp hprox).1 i hi
  have hmem := mem_ksvmSupportSet_iff.mp hi
  rw [hu0, zero_sub] at hmem
  exact ⟨((alpha_bounds_of_proxL01_eq_self hγ hprox).1 i hu0).1, by nlinarith [hmem.1]⟩

/-- If $\gamma > 0$ and $\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{u} - \gamma \alpha) =
\mathbf{u}$, then every $i \notin T^*$ satisfies $\alpha_i = 0$. -/
theorem ksvm_alpha_eq_zero_of_notMem_supportSet {m : ℕ} {γ C : ℝ}
    {α u : EuclideanSpace ℝ (Fin m)} {i : Fin m} (hγ : 0 < γ)
    (hprox : proxL01 γ C (u - γ • α) = u) (hi : i ∉ ksvmSupportSet γ C α u) :
    α i = 0 :=
  ((proxL01_sub_smul_eq_self_iff_forall hγ).mp hprox).2 i hi

/-- Under the proximal fixed-point equation with $\gamma > 0$, an index $i$ belongs to the
support-vector set $T^*$ if and only if $\alpha_i \ne 0$. -/
theorem mem_ksvmSupportSet_iff_alpha_ne_zero {m : ℕ} {γ C : ℝ}
    {α u : EuclideanSpace ℝ (Fin m)} {i : Fin m} (hγ : 0 < γ)
    (hprox : proxL01 γ C (u - γ • α) = u) :
    i ∈ ksvmSupportSet γ C α u ↔ α i ≠ 0 :=
  ⟨fun hi ↦ (ksvm_alpha_mem_Ico_of_mem_supportSet hγ hprox hi).2.ne,
    fun hne ↦ by_contra fun hnot ↦ hne (ksvm_alpha_eq_zero_of_notMem_supportSet hγ hprox hnot)⟩

/-- When $\gamma > 0$ and $\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{u} - \gamma \alpha) =
\mathbf{u}$, the $L_{0/1}$-KSVM decision function sums only over the support-vector index set
$T^*$: $f(\widetilde{\mathbf{z}}) = -\sum_{i \in T^*} \alpha_i y_i k(\widetilde{\mathbf{x}}_i,
\widetilde{\mathbf{z}})$. -/
theorem ksvmDecisionFun_eq_sum_supportSet {m n : ℕ}
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    {γ C : ℝ} {α u : EuclideanSpace ℝ (Fin m)} (hγ : 0 < γ)
    (hprox : proxL01 γ C (u - γ • α) = u) (z : EuclideanSpace ℝ (Fin n)) :
    ksvmDecisionFun k x y α z =
      -∑ i ∈ ksvmSupportSet γ C α u, α i * y i * k (augmentPoint (x i)) (augmentPoint z) := by
  rw [ksvmDecisionFun_apply, neg_inj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [ksvm_alpha_eq_zero_of_notMem_supportSet hγ hprox hi]
  ring

/-- Margin-slack relation $u_i = 1 - y_i f(\widetilde{\mathbf{x}}_i)$ for any feasible point
$(\alpha, \mathbf{u})$ of $L_{0/1}$-KSVM with a kernel function $k$. -/
theorem slack_eq_one_sub_label_mul_ksvmDecisionFun {m n : ℕ}
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ}
    {α u : EuclideanSpace ℝ (Fin m)} (hk : IsKernelFunction k)
    (hfeas : IsKSVMFeasible (ksvmTildeK k x y) α u) (i : Fin m) :
    u i = 1 - y i * ksvmDecisionFun k x y α (x i) := by
  rw [isKSVMFeasible_iff] at hfeas
  have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hfeas
  simp only [PiLp.sub_apply, onesVec_apply, Matrix.toLpLin_apply, mulVec, dotProduct,
    ksvmTildeK_apply] at hi
  have hsum : (∑ j : Fin m, y i * k (augmentPoint (x i)) (augmentPoint (x j)) * y j * α j) =
      -y i * ksvmDecisionFun k x y α (x i) := by
    rw [ksvmDecisionFun_apply, neg_mul_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hk.symm (augmentPoint (x i)) (augmentPoint (x j))]
    ring
  linarith

/-- At any P-stationary point $(\alpha, \mathbf{u})$ of $L_{0/1}$-KSVM with binary labels
$y_i \in \{+1, -1\}$, every support vector $i \in T^*$ satisfies
$f(\widetilde{\mathbf{x}}_i) = y_i$. -/
theorem ksvmDecisionFun_eq_label_of_mem_supportSet {m n : ℕ}
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C γ : ℝ}
    {α u : EuclideanSpace ℝ (Fin m)} {i : Fin m}
    (hk : IsKernelFunction k) (hy : IsBinaryLabelVec y)
    (hstat : IsKSVMPStationary (ksvmTildeK k x y) C γ α u)
    (hi : i ∈ ksvmSupportSet γ C α u) :
    ksvmDecisionFun k x y α (x i) = y i := by
  rw [isKSVMPStationary_def] at hstat
  obtain ⟨hγ, hfeas, hprox⟩ := hstat
  have hu0 : u i = 0 := ((proxL01_sub_smul_eq_self_iff_forall hγ).mp hprox).1 i hi
  have hslack := slack_eq_one_sub_label_mul_ksvmDecisionFun hk hfeas i
  have hprod : y i * ksvmDecisionFun k x y α (x i) = 1 := by linarith
  calc
    ksvmDecisionFun k x y α (x i) = (y i * y i) * ksvmDecisionFun k x y α (x i) := by
      rw [hy.mul_self_eq_one i, one_mul]
    _ = y i * (y i * ksvmDecisionFun k x y α (x i)) := by ring
    _ = y i := by rw [hprod, mul_one]

/-- At any P-stationary point $(\alpha, \mathbf{u})$ of $L_{0/1}$-KSVM with binary labels
$y_i \in \{+1, -1\}$, every support vector $i \in T^*$ lies on one of the two parallel support
surfaces $f(\widetilde{\mathbf{x}}_i) = +1$ or $f(\widetilde{\mathbf{x}}_i) = -1$. -/
theorem ksvmDecisionFun_eq_one_or_neg_one_of_mem_supportSet {m n : ℕ}
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C γ : ℝ}
    {α u : EuclideanSpace ℝ (Fin m)} {i : Fin m}
    (hk : IsKernelFunction k) (hy : IsBinaryLabelVec y)
    (hstat : IsKSVMPStationary (ksvmTildeK k x y) C γ α u)
    (hi : i ∈ ksvmSupportSet γ C α u) :
    ksvmDecisionFun k x y α (x i) = 1 ∨ ksvmDecisionFun k x y α (x i) = -1 := by
  rw [ksvmDecisionFun_eq_label_of_mem_supportSet hk hy hstat hi]
  exact isBinaryLabelVec_iff.mp hy i

/-- Nonnegativity of the primal feasibility stopping residual $\theta_1^k \ge 0$. -/
theorem stoppingResidual1_nonneg {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ)
    (α u : EuclideanSpace ℝ (Fin m)) : 0 ≤ stoppingResidual1 tildeK α u := by
  rw [stoppingResidual1_def]
  positivity

/-- Nonnegativity of the proximal stationarity stopping residual $\theta_2^k \ge 0$. -/
theorem stoppingResidual2_nonneg {m : ℕ} (C γ : ℝ) (α u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ stoppingResidual2 C γ α u := by
  rw [stoppingResidual2_def]
  positivity

/-- Vanishing of the primal stopping residual $\theta_1^k$ ($m \ge 1$) is equivalent to primal
feasibility `IsKSVMFeasible tildeK α u`. -/
theorem stoppingResidual1_eq_zero_iff {m : ℕ} [NeZero m] (tildeK : Matrix (Fin m) (Fin m) ℝ)
    (α u : EuclideanSpace ℝ (Fin m)) :
    stoppingResidual1 tildeK α u = 0 ↔ IsKSVMFeasible tildeK α u := by
  have hm_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  rw [stoppingResidual1_def, div_eq_zero_iff, isKSVMFeasible_iff]
  simp only [hm_pos.ne', or_false, norm_eq_zero]
  constructor
  · intro h
    exact sub_eq_zero.mp (by rw [← h]; abel)
  · intro h
    rw [sub_right_comm, h, sub_self]

/-- Vanishing of the proximal stopping residual $\theta_2^k$ is equivalent to the proximal
fixed-point equation $\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{u} - \gamma \alpha) =
\mathbf{u}$. -/
theorem stoppingResidual2_eq_zero_iff {m : ℕ} (C γ : ℝ) (α u : EuclideanSpace ℝ (Fin m)) :
    stoppingResidual2 C γ α u = 0 ↔ proxL01 γ C (u - γ • α) = u := by
  have hden : 0 < 1 + ‖u‖ := by positivity
  rw [stoppingResidual2_def, div_eq_zero_iff]
  simp only [hden.ne', or_false, norm_eq_zero, sub_eq_zero]
  exact eq_comm

/-- For $m \ge 1$ and $\gamma > 0$, both stopping residuals $\theta_1^k$ and $\theta_2^k$ vanish
if and only if $(\alpha, \mathbf{u})$ is a P-stationary point of $L_{0/1}$-KSVM. -/
theorem stoppingResiduals_eq_zero_iff_isKSVMPStationary {m : ℕ} [NeZero m]
    {tildeK : Matrix (Fin m) (Fin m) ℝ} {C γ : ℝ} (hγ : 0 < γ)
    (α u : EuclideanSpace ℝ (Fin m)) :
    (stoppingResidual1 tildeK α u = 0 ∧ stoppingResidual2 C γ α u = 0) ↔
      IsKSVMPStationary tildeK C γ α u := by
  rw [stoppingResidual1_eq_zero_iff, stoppingResidual2_eq_zero_iff, isKSVMPStationary_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hγ, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-! ### 5. Gaussian-Kernel Joint Non-Vacuity and Nonempty Support Sets -/

/-- For any $m \ge 1$, distinct training points $x : \mathrm{Fin}\,m \to \mathbb{R}^n$, binary
labels $y_i \in \{+1, -1\}$, Gaussian bandwidth $\sigma > 0$, and penalty $C > 0$, the Gaussian
kernel satisfies `IsKernelFunction`, $\det(\widetilde{\mathbf{K}})$ is invertible, and there
exists a feasible global minimizer $(\alpha^*, \mathbf{u}^*)$ of $L_{0/1}$-KSVM that is both
P-stationary and a local minimizer. -/
theorem exists_gaussianKernel_ksvm_globalMin_and_pStationary {m n : ℕ} [NeZero m]
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {σ C : ℝ}
    (hx : Function.Injective x) (hy : IsBinaryLabelVec y) (hσ : 0 < σ) (hC : 0 < C) :
    let k := RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin (n + 1))) σ
    IsKernelFunction k ∧
      IsUnit (ksvmTildeK k x y).det ∧
      ∃ αStar uStar : EuclideanSpace ℝ (Fin m),
        ∃ γ : ℝ,
          0 < γ ∧
          (αStar, uStar) ∈ ksvmFeasibleSet (ksvmTildeK k x y) ∧
          IsMinOn (ksvmObjective (ksvmTildeK k x y) C)
            (ksvmFeasibleSet (ksvmTildeK k x y)) (αStar, uStar) ∧
          IsKSVMPStationary (ksvmTildeK k x y) C γ αStar uStar ∧
          IsLocalMinOn (ksvmObjective (ksvmTildeK k x y) C)
            (ksvmFeasibleSet (ksvmTildeK k x y)) (αStar, uStar) := by
  let k := RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin (n + 1))) σ
  have hk : IsKernelFunction k :=
    isKernelFunction_iff_isPsdKernel.mpr (RKHS.isPsdKernel_gaussianKernel σ)
  have hpd : (ksvmTildeK k x y).PosDef :=
    posDef_ksvmTildeK (RKHS.isStrictPdKernel_gaussianKernel hσ) hx hy
  have hdet : IsUnit (ksvmTildeK k x y).det :=
    (Matrix.isUnit_iff_isUnit_det (ksvmTildeK k x y)).mp hpd.isUnit
  obtain ⟨⟨αStar, uStar⟩, hfeas, hmin⟩ := exists_ksvm_globalMin_of_posDef hpd hC
  let γ := hpd.isHermitian.minEigenvalue / 2
  have heig_pos : 0 < hpd.isHermitian.minEigenvalue := hpd.minEigenvalue_pos
  have hγ_pos : 0 < γ := half_pos heig_pos
  have hγ_lt : γ < hpd.isHermitian.minEigenvalue := half_lt_self heig_pos
  have hstat : IsKSVMPStationary (ksvmTildeK k x y) C γ αStar uStar :=
    (ksvm_isPStationary_of_isGlobalMin hk hdet hC).2 αStar uStar hfeas hmin γ hγ_pos hγ_lt
  have hloc := (ksvm_isLocalMinOn_of_isPStationary hk hC hstat).2
  exact ⟨hk, hdet, αStar, uStar, γ, hγ_pos, hfeas, hmin, hstat, hloc⟩

/-- When $\widetilde{\mathbf{K}}$ is positive definite and the soft-margin penalty $C$ satisfies
$\frac{1}{2}\langle \mathbf{e}, \widetilde{\mathbf{K}}^{-1}\mathbf{e} \rangle < m C$, every
global minimizer $(\alpha^*, \mathbf{u}^*)$ of $L_{0/1}$-KSVM that is P-stationary at $\gamma$
has a nonempty support-vector index set $T^*$. -/
theorem ksvmSupportSet_nonempty_of_isGlobalMin_large_C {m : ℕ}
    {tildeK : Matrix (Fin m) (Fin m) ℝ} {C γ : ℝ}
    {αStar uStar : EuclideanSpace ℝ (Fin m)}
    (hK : tildeK.PosDef)
    (hC_large : (1 / 2 : ℝ) * ⟪onesVec m, tildeK⁻¹.toEuclideanLin (onesVec m)⟫_ℝ < (m : ℝ) * C)
    (hmin : IsMinOn (ksvmObjective tildeK C) (ksvmFeasibleSet tildeK) (αStar, uStar))
    (hstat : IsKSVMPStationary tildeK C γ αStar uStar) :
    (ksvmSupportSet γ C αStar uStar).Nonempty := by
  have hdet : IsUnit tildeK.det := (Matrix.isUnit_iff_isUnit_det tildeK).mp hK.isUnit
  rw [isKSVMPStationary_def] at hstat
  obtain ⟨hγ, hfeasStar, hproxStar⟩ := hstat
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hα0 : αStar = 0 := by
    ext i
    exact ksvm_alpha_eq_zero_of_notMem_supportSet hγ hproxStar (by simp [hemp])
  have hu_ones : uStar = onesVec m := by
    have h := isKSVMFeasible_iff.mp hfeasStar
    rw [hα0, map_zero, sub_zero] at h
    exact h
  have hl0_ones : (l0PosCount (onesVec m) : ℝ) = (m : ℝ) := by
    rw [← sum_zeroOneLoss_eq_l0PosCount]
    simp
  have hl0_zero : (l0PosCount (0 : EuclideanSpace ℝ (Fin m)) : ℝ) = 0 := by
    rw [← sum_zeroOneLoss_eq_l0PosCount]
    simp
  have hobjStar : ksvmObjective tildeK C (αStar, uStar) = (m : ℝ) * C := by
    rw [ksvmObjective_mk, hα0, hu_ones, hl0_ones, map_zero, inner_zero_left]
    ring
  let α₀ := tildeK⁻¹.toEuclideanLin (0 - onesVec m)
  have hfeas0 : IsKSVMFeasible tildeK α₀ 0 :=
    (isKSVMFeasible_iff_alpha_eq_inv hdet α₀ 0).mpr rfl
  have hle : ksvmObjective tildeK C (αStar, uStar) ≤ ksvmObjective tildeK C (α₀, 0) :=
    hmin (mem_ksvmFeasibleSet_iff.mpr hfeas0)
  rw [hobjStar, ksvmObjective_eq_reduced hdet C hfeas0, hl0_zero,
    mul_zero, add_zero, zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg] at hle
  linarith

/-- Concrete two-class Gaussian-kernel dataset in $\mathbb{R}^1$ ($m = 2$, $x_1 = -1$, $x_2 = 1$,
$y_1 = -1$, $y_2 = +1$, $\sigma = 1$) admitting a global minimizer and P-stationary point of
$L_{0/1}$-KSVM with a nonempty support-vector set $T^*$ whose members lie on the parallel support
surfaces $f(\widetilde{\mathbf{x}}_i) \in \{+1, -1\}$. -/
theorem exists_gaussianKernel_ksvm_nonempty_supportSet :
    let k := RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 fun _ ↦ (-1 : ℝ), WithLp.toLp 2 fun _ ↦ (1 : ℝ)]
    let y : Fin 2 → ℝ := ![-1, 1]
    let tildeK := ksvmTildeK k x y
    ∃ (C γ : ℝ) (αStar uStar : EuclideanSpace ℝ (Fin 2)),
      0 < C ∧ 0 < γ ∧
      IsKernelFunction k ∧
      IsBinaryLabelVec y ∧
      IsMinOn (ksvmObjective tildeK C) (ksvmFeasibleSet tildeK) (αStar, uStar) ∧
      IsKSVMPStationary tildeK C γ αStar uStar ∧
      (ksvmSupportSet γ C αStar uStar).Nonempty ∧
      ∀ i ∈ ksvmSupportSet γ C αStar uStar,
        ksvmDecisionFun k x y αStar (x i) = y i ∧
        (ksvmDecisionFun k x y αStar (x i) = 1 ∨ ksvmDecisionFun k x y αStar (x i) = -1) := by
  let k := RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 fun _ ↦ (-1 : ℝ), WithLp.toLp 2 fun _ ↦ (1 : ℝ)]
  let y : Fin 2 → ℝ := ![-1, 1]
  let tildeK := ksvmTildeK k x y
  have hx01 : x 0 ≠ x 1 := fun h ↦ by
    have h0 : (-1 : ℝ) = 1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num at h0
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hx01
    · exact absurd hij.symm hx01
    · rfl
  have hy : IsBinaryLabelVec y := by
    rw [isBinaryLabelVec_iff]
    intro i
    fin_cases i <;> simp [y]
  have hpd : tildeK.PosDef :=
    posDef_ksvmTildeK (RKHS.isStrictPdKernel_gaussianKernel zero_lt_one) hx_inj hy
  have hq_nonneg : 0 ≤ ⟪onesVec 2, tildeK⁻¹.toEuclideanLin (onesVec 2)⟫_ℝ := by
    have hle := hpd.inv.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (onesVec 2)
    have hpos := hpd.inv.minEigenvalue_pos
    simp only [RCLike.re_to_real] at hle
    nlinarith [sq_nonneg ‖onesVec 2‖]
  let C : ℝ := (1 / 2 : ℝ) * ⟪onesVec 2, tildeK⁻¹.toEuclideanLin (onesVec 2)⟫_ℝ + 1
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hC_large :
      (1 / 2 : ℝ) * ⟪onesVec 2, tildeK⁻¹.toEuclideanLin (onesVec 2)⟫_ℝ < (2 : ℝ) * C := by
    dsimp [C]; linarith
  obtain ⟨hk, _, αStar, uStar, γ, hγ_pos, _, hmin, hstat, _⟩ :=
    exists_gaussianKernel_ksvm_globalMin_and_pStationary hx_inj hy zero_lt_one hC_pos
  have hne : (ksvmSupportSet γ C αStar uStar).Nonempty :=
    ksvmSupportSet_nonempty_of_isGlobalMin_large_C hpd hC_large hmin hstat
  refine ⟨C, γ, αStar, uStar, hC_pos, hγ_pos, hk, hy, hmin, hstat, hne, fun i hi ↦ ?_⟩
  exact ⟨ksvmDecisionFun_eq_label_of_mem_supportSet hk hy hstat hi,
    ksvmDecisionFun_eq_one_or_neg_one_of_mem_supportSet hk hy hstat hi⟩

end Papers.arxiv_2203_00399
