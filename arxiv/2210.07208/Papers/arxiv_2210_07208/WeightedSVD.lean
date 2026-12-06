module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jannatul Ferdous Ema, Jing-Mei
   Qiu, "A Local Macroscopic Conservative (LoMaC) low rank tensor method with the discontinuous
   Galerkin method for the Vlasov dynamics", arXiv:2210.07208 (v1),
   https://arxiv.org/abs/2210.07208v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2210_07208.WeightedProjection

/-!
# Weighted Singular Value Truncation with Macroscopic Moment Preservation

Formalization of Section 3.2 (item 3, `\eqref{eq: inner_xv}`–`\eqref{eq: weighted_T}`) of Guo, Ema,
and Qiu (`arXiv:2210.07208v1`) under standard Lean axioms:
- Diagonal scaling `F / \sqrt{\omega_x \otimes (\omega_v \star w_M)}` and rescaling
  `\sqrt{\omega_x \otimes (\omega_v \star w_M)} \star \hat{F}` (`\eqref{eq: weighted_SVD}`),
  together with the exact Frobenius isometry `xvWeightedInner_eq_frobenius_rescale` for
  multiplication by `\sqrt{\omega_x \otimes (\omega_v \star w_M)}`, the inverse identity
  `xvWeightedInner_weightedSvdScale`, and `erratum_weighted_svd_scale_not_isometric` noting that
  division by `\sqrt{\omega \star w_M}` is not an isometry from `\eqref{eq: inner_xv}` to the
  Frobenius inner product.
- Weighted SVD truncation operator `\mathcal{T}_{\varepsilon, \omega \star w_M}`
  (`\eqref{eq: weighted_SVD}`–`\eqref{eq: weighted_T}`) and its `\eqref{eq: inner_xv}`-isometric
  counterpart `weightedSvdTruncIso`, both defined directly via `Matrix.truncSvdTol` from
  `PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD`.
- Proof that `Matrix.truncSvdTol` preserves the right kernel of the scaled matrix, and therefore
  both `\mathcal{T}_{\varepsilon, \omega \star w_M}(f_2)` and `weightedSvdTruncIso` preserve zero
  discrete mass, momentum, and kinetic energy whenever `f_2` has zero discrete mass, momentum, and
  kinetic energy.
-/

public section
namespace Papers.arxiv_2210_07208
open scoped Matrix

section WeightedSVD
variable {k : ℕ} (PM : PhaseMesh1D1V k) (wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)

/-- Spatial square-root quadrature weight `\sqrt{\omega_{x, p}}`. -/
noncomputable def sqrtOmegaX (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  Real.sqrt (omegaX PM p)
theorem sqrtOmegaX_def : sqrtOmegaX PM = fun p ↦ Real.sqrt (omegaX PM p) := by rfl
@[simp, grind =] theorem sqrtOmegaX_apply (p) : sqrtOmegaX PM p = Real.sqrt (omegaX PM p) := by rfl

/-- Velocity square-root quadrature-Maxwellian weight `\sqrt{\omega_{v, q} w_{M, q}}`. -/
noncomputable def sqrtOmegaVW (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ :=
  Real.sqrt (omegaV PM q * wM q)
theorem sqrtOmegaVW_def : sqrtOmegaVW PM wM = fun q ↦ Real.sqrt (omegaV PM q * wM q) := by rfl
@[simp, grind =] theorem sqrtOmegaVW_apply (q) :
    sqrtOmegaVW PM wM q = Real.sqrt (omegaV PM q * wM q) := by rfl

theorem sqrtOmegaX_pos (p) : 0 < sqrtOmegaX PM p := Real.sqrt_pos.mpr (omegaX_pos PM p)

theorem sqrtOmegaVW_pos {hwM : ∀ q, 0 < wM q} (q) : 0 < sqrtOmegaVW PM wM q :=
  Real.sqrt_pos.mpr (mul_pos (omegaV_pos PM q) (hwM q))

theorem sqrtOmegaX_sq (p) : sqrtOmegaX PM p * sqrtOmegaX PM p = omegaX PM p :=
  Real.mul_self_sqrt (omegaX_pos PM p).le

theorem sqrtOmegaVW_sq {hwM : ∀ q, 0 < wM q} (q) :
    sqrtOmegaVW PM wM q * sqrtOmegaVW PM wM q = omegaV PM q * wM q :=
  Real.mul_self_sqrt (mul_pos (omegaV_pos PM q) (hwM q)).le

/-- Scaling step `\tilde{F} = F / \sqrt{\omega \star w_M}` (`\eqref{eq: weighted_SVD}`). -/
noncomputable def weightedSvdScale
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  Matrix.of fun p q ↦ (sqrtOmegaX PM p)⁻¹ * F p q * (sqrtOmegaVW PM wM q)⁻¹
theorem weightedSvdScale_def (F) : weightedSvdScale PM wM F =
    Matrix.of fun p q ↦ (sqrtOmegaX PM p)⁻¹ * F p q * (sqrtOmegaVW PM wM q)⁻¹ := by rfl
@[simp, grind =] theorem weightedSvdScale_apply (F p q) :
    weightedSvdScale PM wM F p q = (sqrtOmegaX PM p)⁻¹ * F p q * (sqrtOmegaVW PM wM q)⁻¹ := by rfl

/-- Rescaling step `\sqrt{\omega \star w_M} \star \hat{F}` (`\eqref{eq: weighted_SVD}`). -/
noncomputable def weightedSvdRescale
    (Ftilde : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  Matrix.of fun p q ↦ sqrtOmegaX PM p * Ftilde p q * sqrtOmegaVW PM wM q
theorem weightedSvdRescale_def (Ftilde) : weightedSvdRescale PM wM Ftilde =
    Matrix.of fun p q ↦ sqrtOmegaX PM p * Ftilde p q * sqrtOmegaVW PM wM q := by rfl
@[simp, grind =] theorem weightedSvdRescale_apply (Ftilde p q) :
    weightedSvdRescale PM wM Ftilde p q =
      sqrtOmegaX PM p * Ftilde p q * sqrtOmegaVW PM wM q := by rfl

/-- Weighted SVD truncation operator `\mathcal{T}_{\varepsilon, \omega \star w_M}(F)`
(`\eqref{eq: weighted_T}`). -/
noncomputable def weightedSvdTrunc (ε : ℝ)
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  weightedSvdRescale PM wM ((weightedSvdScale PM wM F).truncSvdTol ε)
theorem weightedSvdTrunc_def (ε F) : weightedSvdTrunc PM wM ε F =
    weightedSvdRescale PM wM ((weightedSvdScale PM wM F).truncSvdTol ε) := by rfl
@[simp, grind =] theorem weightedSvdTrunc_apply (ε F p q) :
    weightedSvdTrunc PM wM ε F p q =
      sqrtOmegaX PM p * ((weightedSvdScale PM wM F).truncSvdTol ε p q) *
        sqrtOmegaVW PM wM q := by rfl

/-- `\eqref{eq: inner_xv}`-isometric weighted SVD truncation
`(\sqrt{\omega \star w_M})^{-1} \star \mathcal{T}_{\varepsilon}(\sqrt{\omega \star w_M} \star F)`.
-/
noncomputable def weightedSvdTruncIso (ε : ℝ)
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  weightedSvdScale PM wM ((weightedSvdRescale PM wM F).truncSvdTol ε)
theorem weightedSvdTruncIso_def (ε F) : weightedSvdTruncIso PM wM ε F =
    weightedSvdScale PM wM ((weightedSvdRescale PM wM F).truncSvdTol ε) := by rfl
@[simp, grind =] theorem weightedSvdTruncIso_apply (ε F p q) :
    weightedSvdTruncIso PM wM ε F p q =
      (sqrtOmegaX PM p)⁻¹ * ((weightedSvdRescale PM wM F).truncSvdTol ε p q) *
        (sqrtOmegaVW PM wM q)⁻¹ := by rfl

theorem weightedSvdRescale_weightedSvdScale (hwM : ∀ q, 0 < wM q)
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    weightedSvdRescale PM wM (weightedSvdScale PM wM F) = F := by
  ext p q
  have hx := (sqrtOmegaX_pos PM p).ne'
  have hv := (sqrtOmegaVW_pos PM wM (hwM := hwM) q).ne'
  simp only [weightedSvdRescale_apply, weightedSvdScale_apply]
  calc sqrtOmegaX PM p * ((sqrtOmegaX PM p)⁻¹ * F p q * (sqrtOmegaVW PM wM q)⁻¹) *
        sqrtOmegaVW PM wM q
      = (sqrtOmegaX PM p * (sqrtOmegaX PM p)⁻¹) * F p q *
          ((sqrtOmegaVW PM wM q)⁻¹ * sqrtOmegaVW PM wM q) := by ring
    _ = F p q := by rw [mul_inv_cancel₀ hx, inv_mul_cancel₀ hv, one_mul, mul_one]

theorem weightedSvdScale_weightedSvdRescale (hwM : ∀ q, 0 < wM q)
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    weightedSvdScale PM wM (weightedSvdRescale PM wM F) = F := by
  ext p q
  have hx := (sqrtOmegaX_pos PM p).ne'
  have hv := (sqrtOmegaVW_pos PM wM (hwM := hwM) q).ne'
  simp only [weightedSvdScale_apply, weightedSvdRescale_apply]
  calc (sqrtOmegaX PM p)⁻¹ * (sqrtOmegaX PM p * F p q * sqrtOmegaVW PM wM q) *
        (sqrtOmegaVW PM wM q)⁻¹
      = ((sqrtOmegaX PM p)⁻¹ * sqrtOmegaX PM p) * F p q *
          (sqrtOmegaVW PM wM q * (sqrtOmegaVW PM wM q)⁻¹) := by ring
    _ = F p q := by rw [inv_mul_cancel₀ hx, mul_inv_cancel₀ hv, one_mul, mul_one]

/-- When `\varepsilon \le 0`, weighted SVD truncation reduces to the identity. -/
theorem weightedSvdTrunc_eq_self_of_nonpos (hwM : ∀ q, 0 < wM q) {ε : ℝ} (hε : ε ≤ 0)
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    weightedSvdTrunc PM wM ε F = F := by
  rw [weightedSvdTrunc_def, Matrix.truncSvdTol_eq_self_of_nonpos _ hε,
    weightedSvdRescale_weightedSvdScale PM wM hwM F]

theorem weightedSvdTruncIso_eq_self_of_nonpos (hwM : ∀ q, 0 < wM q) {ε : ℝ} (hε : ε ≤ 0)
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    weightedSvdTruncIso PM wM ε F = F := by
  rw [weightedSvdTruncIso_def, Matrix.truncSvdTol_eq_self_of_nonpos _ hε,
    weightedSvdScale_weightedSvdRescale PM wM hwM F]

/-- Weighted phase-space inner product (`\eqref{eq: inner_xv}`) equals the Euclidean Frobenius
inner product after multiplying by `\sqrt{\omega \star w_M}` (`weightedSvdRescale`). -/
theorem xvWeightedInner_eq_frobenius_rescale (hwM : ∀ q, 0 < wM q)
    (F G : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    xvWeightedInner PM wM F G =
      ∑ p, ∑ q, weightedSvdRescale PM wM F p q * weightedSvdRescale PM wM G p q := by
  simp only [xvWeightedInner_apply, weightedSvdRescale_apply]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hxq : sqrtOmegaX PM p * sqrtOmegaX PM p = omegaX PM p := sqrtOmegaX_sq PM p
  have hvq : sqrtOmegaVW PM wM q * sqrtOmegaVW PM wM q = omegaV PM q * wM q :=
    sqrtOmegaVW_sq PM wM (hwM := hwM) q
  calc F p q * G p q * omegaX PM p * omegaV PM q * wM q
      = (F p q * G p q) * omegaX PM p * (omegaV PM q * wM q) := by ring
    _ = (F p q * G p q) * (sqrtOmegaX PM p * sqrtOmegaX PM p) *
          (sqrtOmegaVW PM wM q * sqrtOmegaVW PM wM q) := by rw [← hxq, ← hvq]
    _ = sqrtOmegaX PM p * F p q * sqrtOmegaVW PM wM q *
          (sqrtOmegaX PM p * G p q * sqrtOmegaVW PM wM q) := by ring

/-- Dual scaling identity: `weightedSvdScale` maps the inverse-weight inner product to Frobenius,
equivalently `xvWeightedInner PM wM (weightedSvdScale PM wM F) (weightedSvdScale PM wM G)` equals
the unweighted Frobenius inner product of `F` and `G`. -/
theorem xvWeightedInner_weightedSvdScale (hwM : ∀ q, 0 < wM q)
    (F G : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    xvWeightedInner PM wM (weightedSvdScale PM wM F) (weightedSvdScale PM wM G) =
      ∑ p, ∑ q, F p q * G p q := by
  simp only [xvWeightedInner_apply, weightedSvdScale_apply]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hx := (sqrtOmegaX_pos PM p).ne'
  have hv := (sqrtOmegaVW_pos PM wM (hwM := hwM) q).ne'
  have hxq : sqrtOmegaX PM p * sqrtOmegaX PM p = omegaX PM p := sqrtOmegaX_sq PM p
  have hvq : sqrtOmegaVW PM wM q * sqrtOmegaVW PM wM q = omegaV PM q * wM q :=
    sqrtOmegaVW_sq PM wM (hwM := hwM) q
  calc ((sqrtOmegaX PM p)⁻¹ * F p q * (sqrtOmegaVW PM wM q)⁻¹) *
        ((sqrtOmegaX PM p)⁻¹ * G p q * (sqrtOmegaVW PM wM q)⁻¹) *
        omegaX PM p * omegaV PM q * wM q
      = ((sqrtOmegaX PM p)⁻¹ * (sqrtOmegaX PM p)⁻¹ * omegaX PM p) *
          ((sqrtOmegaVW PM wM q)⁻¹ * (sqrtOmegaVW PM wM q)⁻¹ * (omegaV PM q * wM q)) *
          (F p q * G p q) := by ring
    _ = ((sqrtOmegaX PM p)⁻¹ * sqrtOmegaX PM p) ^ 2 *
          ((sqrtOmegaVW PM wM q)⁻¹ * sqrtOmegaVW PM wM q) ^ 2 * (F p q * G p q) := by
        rw [← hxq, ← hvq]; ring
    _ = F p q * G p q := by rw [inv_mul_cancel₀ hx, inv_mul_cancel₀ hv]; ring

/-- Counterexample showing that the literal scaling step `F / \sqrt{\omega \star w_M}` in
`\eqref{eq: weighted_SVD}` does not preserve the `l^2_{\omega \star w_M}` norm
(`\eqref{eq: inner_xv}`) on a symmetric 1-cell mesh `[0, 1] × [-1, 1]` with
`w_M(v) = \exp(-v^2 / 2)`. -/
theorem erratum_weighted_svd_scale_not_isometric :
    let xM : GridPartition1D := ⟨1, one_pos, ![0, 1], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num⟩
    let vM : GridPartition1D := ⟨1, one_pos, ![-1, 1], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num⟩
    let PM : PhaseMesh1D1V 0 := ⟨xM, vM⟩
    let wM := stdMaxwellianWeightVec PM
    let F : Matrix (Fin PM.xMesh.numCells × Fin 1) (Fin PM.vMesh.numCells × Fin 1) ℝ :=
      Matrix.of fun _ _ ↦ 1
    (∑ p, ∑ q, weightedSvdScale PM wM F p q * weightedSvdScale PM wM F p q) ≠
      xvWeightedInner PM wM F F := by
  intro xM vM PM wM F
  have hx : omegaX PM (0, 0) = 1 := by
    simp [PM, xM, omegaX_apply, GridPartition1D.physWeight_apply, GridPartition1D.cellWidth_apply,
      refGLWeights_apply]
  have hv : omegaV PM (0, 0) = 2 := by
    simp [PM, vM, omegaV_apply, GridPartition1D.physWeight_apply, GridPartition1D.cellWidth_apply,
      refGLWeights_apply]; norm_num
  have hvn : vGridVec PM (0, 0) = 0 := by
    simp [PM, vM, vGridVec_apply, GridPartition1D.physNode_apply, GridPartition1D.cellCenter_apply,
      GridPartition1D.cellWidth_apply, refGLNodes_apply,
      Quadrature.gaussLegendreUnitNodes_zero_zero]
  have hw : wM (0, 0) = 1 := by
    rw [show wM (0, 0) = stdMaxwellianWeightVec PM (0, 0) from rfl,
      stdMaxwellianWeightVec_apply, hvn]
    norm_num
  have hsx : sqrtOmegaX PM (0, 0) = 1 := by
    rw [sqrtOmegaX_apply, hx]; norm_num
  have hsv : sqrtOmegaVW PM wM (0, 0) = Real.sqrt 2 := by
    rw [sqrtOmegaVW_apply, hv, hw]; norm_num
  have hsum_x (g : Fin PM.xMesh.numCells × Fin 1 → ℝ) : ∑ p, g p = g (0, 0) := by
    rw [Fintype.sum_prod_type]; change ∑ i : Fin 1, ∑ ig : Fin 1, g (i, ig) = _
    simp
  have hsum_v (g : Fin PM.vMesh.numCells × Fin 1 → ℝ) : ∑ q, g q = g (0, 0) := by
    rw [Fintype.sum_prod_type]; change ∑ j : Fin 1, ∑ jg : Fin 1, g (j, jg) = _
    simp
  rw [xvWeightedInner_apply, hsum_x, hsum_v, hsum_x, hsum_v]
  simp only [weightedSvdScale_apply, F, Matrix.of_apply, hsx, hsv, hx, hv,
    hw, inv_one, one_mul, mul_one]
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [hsq]; norm_num

/-- Right-kernel preservation of `Matrix.truncSvdTol`: if `A *ᵥ y = 0`, then
`(A.truncSvdTol ε) *ᵥ y = 0`. -/
theorem truncSvdTol_mulVec_eq_zero {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (ε : ℝ) {y : n → ℝ}
    (hy : A *ᵥ y = 0) : A.truncSvdTol ε *ᵥ y = 0 := by
  classical
  have hproj : A.truncSvdPinv ε *ᵥ (A *ᵥ y) = 0 := by rw [hy, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.truncSvdPinv_mul_self] at hproj
  rw [Matrix.truncSvdTol_def, ← Matrix.mulVec_mulVec, hproj, Matrix.mulVec_zero]

/-- Weighted SVD truncation preserves zero discrete mass, momentum, and kinetic energy:
if `F` has zero discrete mass, momentum, and kinetic energy, then so does
`\mathcal{T}_{\varepsilon, \omega \star w_M}(F)` for every truncation threshold `\varepsilon`. -/
theorem discreteMoments_weightedSvdTrunc_eq_zero (hwM : ∀ q, 0 < wM q) (ε : ℝ)
    {F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ}
    (hρ : discreteRho PM F = 0) (hJ : discreteJ PM F = 0) (hκ : discreteKappa PM F = 0) :
    discreteRho PM (weightedSvdTrunc PM wM ε F) = 0 ∧
    discreteJ PM (weightedSvdTrunc PM wM ε F) = 0 ∧
    discreteKappa PM (weightedSvdTrunc PM wM ε F) = 0 := by
  have hker (g : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)
      (hg : ∀ p, vInner PM (fun q ↦ F p q) g = 0) :
      ∀ p, vInner PM (fun q ↦ weightedSvdTrunc PM wM ε F p q) g = 0 := by
    let y : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ :=
      fun q ↦ g q * omegaV PM q * sqrtOmegaVW PM wM q
    have hAy : weightedSvdScale PM wM F *ᵥ y = 0 := by
      ext p
      simp only [Matrix.mulVec, dotProduct, weightedSvdScale_apply, Pi.zero_apply, y]
      have hterm : ∑ q, (sqrtOmegaX PM p)⁻¹ * F p q * (sqrtOmegaVW PM wM q)⁻¹ *
          (g q * omegaV PM q * sqrtOmegaVW PM wM q) =
          (sqrtOmegaX PM p)⁻¹ * (∑ q, F p q * g q * omegaV PM q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hv := (sqrtOmegaVW_pos PM wM (hwM := hwM) q).ne'
        calc (sqrtOmegaX PM p)⁻¹ * F p q * (sqrtOmegaVW PM wM q)⁻¹ *
              (g q * omegaV PM q * sqrtOmegaVW PM wM q)
            = (sqrtOmegaX PM p)⁻¹ * (F p q * g q * omegaV PM q) *
                ((sqrtOmegaVW PM wM q)⁻¹ * sqrtOmegaVW PM wM q) := by ring
          _ = (sqrtOmegaX PM p)⁻¹ * (F p q * g q * omegaV PM q) := by
                rw [inv_mul_cancel₀ hv, mul_one]
      have hgp := hg p
      simp only [vInner_apply] at hgp
      rw [hterm, hgp, mul_zero]
    have hBy := truncSvdTol_mulVec_eq_zero (weightedSvdScale PM wM F) ε hAy
    intro p
    have hBy_p := congrFun hBy p
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, y] at hBy_p
    simp only [vInner_apply, weightedSvdTrunc_apply]
    have hterm2 : ∑ q, sqrtOmegaX PM p * ((weightedSvdScale PM wM F).truncSvdTol ε p q) *
        sqrtOmegaVW PM wM q * g q * omegaV PM q =
        sqrtOmegaX PM p * ∑ q, ((weightedSvdScale PM wM F).truncSvdTol ε p q) *
          (g q * omegaV PM q * sqrtOmegaVW PM wM q) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hterm2, hBy_p, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [discreteRho_def]; ext p
    exact hker (oneVVec PM) (fun q ↦ by
      simpa only [discreteRho_def, Pi.zero_apply] using congrFun hρ q) p
  · rw [discreteJ_def]; ext p
    exact hker (vGridVec PM) (fun q ↦ by
      simpa only [discreteJ_def, Pi.zero_apply] using congrFun hJ q) p
  · ext p; simp only [Pi.zero_apply]
    rw [discreteKappa_apply]
    have hk := hker (vGridSqVec PM) fun q ↦ by
      have hkq := congrFun hκ q; simp only [discreteKappa_def, Pi.zero_apply] at hkq
      linarith
    simp only [vInner_apply, vGridSqVec_apply] at hk
    rw [hk, mul_zero]

/-- The `\eqref{eq: inner_xv}`-isometric weighted SVD truncation `weightedSvdTruncIso` also
preserves zero discrete mass, momentum, and kinetic energy. -/
theorem discreteMoments_weightedSvdTruncIso_eq_zero (hwM : ∀ q, 0 < wM q) (ε : ℝ)
    {F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ}
    (hρ : discreteRho PM F = 0) (hJ : discreteJ PM F = 0) (hκ : discreteKappa PM F = 0) :
    discreteRho PM (weightedSvdTruncIso PM wM ε F) = 0 ∧
    discreteJ PM (weightedSvdTruncIso PM wM ε F) = 0 ∧
    discreteKappa PM (weightedSvdTruncIso PM wM ε F) = 0 := by
  have hker (g : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)
      (hg : ∀ p, vInner PM (fun q ↦ F p q) g = 0) :
      ∀ p, vInner PM (fun q ↦ weightedSvdTruncIso PM wM ε F p q) g = 0 := by
    let y : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ :=
      fun q ↦ g q * omegaV PM q * (sqrtOmegaVW PM wM q)⁻¹
    have hAy : weightedSvdRescale PM wM F *ᵥ y = 0 := by
      ext p
      simp only [Matrix.mulVec, dotProduct, weightedSvdRescale_apply, Pi.zero_apply, y]
      have hterm : ∑ q, sqrtOmegaX PM p * F p q * sqrtOmegaVW PM wM q *
          (g q * omegaV PM q * (sqrtOmegaVW PM wM q)⁻¹) =
          sqrtOmegaX PM p * (∑ q, F p q * g q * omegaV PM q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hv := (sqrtOmegaVW_pos PM wM (hwM := hwM) q).ne'
        calc sqrtOmegaX PM p * F p q * sqrtOmegaVW PM wM q *
              (g q * omegaV PM q * (sqrtOmegaVW PM wM q)⁻¹)
            = sqrtOmegaX PM p * (F p q * g q * omegaV PM q) *
                (sqrtOmegaVW PM wM q * (sqrtOmegaVW PM wM q)⁻¹) := by ring
          _ = sqrtOmegaX PM p * (F p q * g q * omegaV PM q) := by
                rw [mul_inv_cancel₀ hv, mul_one]
      have hgp := hg p
      simp only [vInner_apply] at hgp
      rw [hterm, hgp, mul_zero]
    have hBy := truncSvdTol_mulVec_eq_zero (weightedSvdRescale PM wM F) ε hAy
    intro p
    have hBy_p := congrFun hBy p
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, y] at hBy_p
    simp only [vInner_apply, weightedSvdTruncIso_apply]
    have hterm2 : ∑ q, (sqrtOmegaX PM p)⁻¹ *
        ((weightedSvdRescale PM wM F).truncSvdTol ε p q) *
        (sqrtOmegaVW PM wM q)⁻¹ * g q * omegaV PM q =
        (sqrtOmegaX PM p)⁻¹ * ∑ q, ((weightedSvdRescale PM wM F).truncSvdTol ε p q) *
          (g q * omegaV PM q * (sqrtOmegaVW PM wM q)⁻¹) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hterm2, hBy_p, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [discreteRho_def]; ext p
    exact hker (oneVVec PM) (fun q ↦ by
      simpa only [discreteRho_def, Pi.zero_apply] using congrFun hρ q) p
  · rw [discreteJ_def]; ext p
    exact hker (vGridVec PM) (fun q ↦ by
      simpa only [discreteJ_def, Pi.zero_apply] using congrFun hJ q) p
  · ext p; simp only [Pi.zero_apply]
    rw [discreteKappa_apply]
    have hk := hker (vGridSqVec PM) fun q ↦ by
      have hkq := congrFun hκ q; simp only [discreteKappa_def, Pi.zero_apply] at hkq
      linarith
    simp only [vInner_apply, vGridSqVec_apply] at hk
    rw [hk, mul_zero]

/-- Factorwise scaling and rescaling on rank-`r` low-rank tensor decompositions
(`algorithm.tex:287`). -/
theorem weightedSvdScale_lowRank {r : ℕ} (C : Fin r → ℝ)
    (U1 : Fin r → Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (U2 : Fin r → Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    weightedSvdScale PM wM (∑ l : Fin r, C l • outerProd PM (U1 l) (U2 l)) =
      ∑ l : Fin r, C l • outerProd PM (fun p ↦ (sqrtOmegaX PM p)⁻¹ * U1 l p)
        (fun q ↦ (sqrtOmegaVW PM wM q)⁻¹ * U2 l q) := by
  ext p q
  simp only [weightedSvdScale_apply, Matrix.sum_apply, Matrix.smul_apply, outerProd_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

theorem weightedSvdRescale_lowRank {r : ℕ} (C : Fin r → ℝ)
    (U1 : Fin r → Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (U2 : Fin r → Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    weightedSvdRescale PM wM (∑ l : Fin r, C l • outerProd PM (U1 l) (U2 l)) =
      ∑ l : Fin r, C l • outerProd PM (fun p ↦ sqrtOmegaX PM p * U1 l p)
        (fun q ↦ sqrtOmegaVW PM wM q * U2 l q) := by
  ext p q
  simp only [weightedSvdRescale_apply, Matrix.sum_apply, Matrix.smul_apply, outerProd_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

end WeightedSVD
end Papers.arxiv_2210_07208
