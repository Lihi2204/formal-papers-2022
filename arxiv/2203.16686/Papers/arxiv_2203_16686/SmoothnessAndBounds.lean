module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin, Oleg.
   O. Khamisov, Pavel Dvurechensky, Alexander Gasnikov, "Decentralized convex optimization under
   affine constraints for power systems control", arXiv:2203.16686 (v1),
   https://arxiv.org/abs/2203.16686. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16686.DomainAndSmoothness
public import Papers.arxiv_2203_16686.SaddleState

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Gradient Bounds, Consensus Dual Radii, Lemma 2, and Block Smoothness Constants

Formalization of Sections 6.2 and 6.3 of D. Yarmoshik, A. Rogozin, O. O. Khamisov,
P. Dvurechensky, and A. Gasnikov, *Decentralized convex optimization under affine constraints
for power systems control* (`arXiv:2203.16686v1`).

## Main declarations

- **Section 6.2 gradient bounds**: `boundGradY` (`M_y`), `norm_localResidual_le_boundGradY`,
  `boundGradTxLit`, `boundGradTx` (`M_{x̃}`), `norm_transpose_mul_dualRadiusTildeY_eq`,
  `boundGradTx_eq_add_sqrt_mul_boundGradTxLit`, `norm_gradSepSaddle_tx_le_boundGradTx`, and
  `hasGradientAt_localSaddleTerm_y` / `hasGradientAt_localSaddleTerm_tx`.
- **Consensus dual radii and Lemma 2**: `consRadiusZ` (`R_z`), `consRadiusTildeZ` (`R_{z̃}`),
  `exists_distSaddlePoint_consRadius_of_centralSaddlePoint`, six-block ball-localized domains
  (`ballAlgPrimalBlocks`, `ballAlgDualBlocks`, `ballAlgPrimalSet`, `ballAlgDualSet`,
  `ballAlgSaddleSet`), Lemma 2 (`isDistSaddlePoint_to_ballAlgSaddleSet`,
  `isDistSaddlePoint_of_ballAlgSaddleSet_lt`, `exists_ballAlg_distSaddlePoint_of_interior`), and
  `section6_omitted_gradTx_counterexample`.
- **Section 6.3 block smoothness constants**: `smoothLxx` (`L_{xx}`), `smoothLxy` (`L_{xy}`),
  `smoothLyy` (`L_{yy} = 0`), stacked Lipschitz bounds (`norm_sq_primalObjGrad_sub_le`,
  `norm_sq_adjoint_sub_le`, `norm_sq_residual_sub_le`), genuine `sepSaddleObj` gradients
  (`sepSaddleGradPrimal`, `sepSaddleGradDual`), and `sepSaddleGrad_lipschitz_*`.

## Source correspondence

- Section 6.2 (`main.tex:528-588`) and Section 6.3 (`main.tex:536-542, 589-684`) of
  `main.tex` (`arXiv:2203.16686v1`).

## Formalization Notes

In `main.tex:569`, `‖∇_{x̃^k} g^k‖` omits `∇_{x̃^k} f^k(x^k, x̃^k)`, `main.tex:574` drops `√l` in
`σ_max((Ãᵀ, C̃ᵀ)) R_{ỹ}`, and `main.tex:585` writes `M_{\tilde{\mathbf{x}}}` for `M_{x̃}`. Both
`boundGradTxLit` and the repaired `boundGradTx` are formalized, and
`section6_omitted_gradTx_counterexample` proves that the un-repaired radius can vanish and exclude
all distributed saddle points while `consRadiusTildeZ` succeeds.
-/

public section

open Module InnerProductSpace
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2203_16686

/-! ### 1. Section 6.2: Gradient Bounds `M_y` and `M_{x̃}` -/

section GradientBounds

private lemma l2_opNorm_transpose {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (M : Matrix α β ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  have h : Mᴴ = Mᵀ := Matrix.ext fun _ _ ↦ rfl
  rw [← h, Matrix.l2_opNorm_conjTranspose]

private lemma norm_apply_le_of_piLp {l : ℕ} {E : Fin l → Type*} [∀ k, NormedAddCommGroup (E k)]
    (v : PiLp 2 E) (k : Fin l) : ‖v k‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ k)

private lemma norm_piLp_le_sqrt_mul {l : ℕ} {E : Fin l → Type*} [∀ k, NormedAddCommGroup (E k)]
    (v : PiLp 2 E) {M : ℝ} (hM : 0 ≤ M) (hv : ∀ k : Fin l, ‖v k‖ ≤ M) :
    ‖v‖ ≤ Real.sqrt l * M := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM),
    PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg l)]
  exact (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hv k) 2).trans_eq (by simp)

private lemma hasGradientAt_of_affine_diff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {g x : E}
    (h : ∀ y, φ y - φ x = ⟪g, y - x⟫_ℝ) : HasGradientAt φ g x := by
  have hrew : φ = fun y ↦ ⟪g, y⟫_ℝ + (φ x - ⟪g, x⟫_ℝ) := funext fun y ↦ by
    have hy := h y; rw [inner_sub_right] at hy; linarith
  rw [hrew, hasGradientAt_iff_hasFDerivAt]
  exact (innerSL ℝ g).hasFDerivAt.add_const _

/-- Dual-gradient bound `M_y = max_k (σ_max((A^{k⊤}, C^{k⊤})) R_{x^k} + ‖(b^k, d^k)‖)`
(`main.tex:554-564`). -/
noncomputable def boundGradY {l : ℕ} (P : DistributedProgram l) : ℝ :=
  sSup (Set.range fun k : Fin l ↦ ‖(localConMatrix P k)ᵀ‖ * privateRadius P k + ‖localConRhs P k‖)

theorem boundGradY_def {l : ℕ} (P : DistributedProgram l) : boundGradY P =
    sSup (Set.range fun k : Fin l ↦
      ‖(localConMatrix P k)ᵀ‖ * privateRadius P k + ‖localConRhs P k‖) := by rfl

theorem boundGradY_nonneg {l : ℕ} (P : DistributedProgram l) : 0 ≤ boundGradY P :=
  Real.sSup_nonneg <| by
    rintro _ ⟨k, rfl⟩
    exact add_nonneg (mul_nonneg (norm_nonneg _) (privateRadius_nonneg P k)) (norm_nonneg _)

/-- Each agent's local affine bound is at most `boundGradY P`. -/
theorem le_boundGradY {l : ℕ} (P : DistributedProgram l) (k : Fin l) :
    ‖(localConMatrix P k)ᵀ‖ * privateRadius P k + ‖localConRhs P k‖ ≤ boundGradY P :=
  le_csSup (Set.finite_range _).bddAbove ⟨k, rfl⟩

/-- Partial gradient of `localSaddleTerm` (`g^k`) with respect to `y^k` (`main.tex:534, 554`). -/
theorem hasGradientAt_localSaddleTerm_y {l : ℕ} (P : DistributedProgram l) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (P.n k))) (tx : SharedSpace P)
    (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h))
    (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) :
    HasGradientAt (fun y' ↦ localSaddleTerm P k x tx y' ty) (localResidual P k x) y :=
  hasGradientAt_of_affine_diff fun y' ↦ by
    simp only [localSaddleTerm_def]
    have h : ⟪y', localResidual P k x⟫_ℝ - ⟪y, localResidual P k x⟫_ℝ =
        ⟪localResidual P k x, y' - y⟫_ℝ := by rw [← inner_sub_left, real_inner_comm]
    linarith

/-- Pointwise local residual bound `‖localResidual P k x‖ ≤ boundGradY P` for `x ∈ privateBox P k`
(`main.tex:534, 554-564`). -/
theorem norm_localResidual_le_boundGradY {l : ℕ} {P : DistributedProgram l} {k : Fin l}
    {x : EuclideanSpace ℝ (Fin (P.n k))} (hx : x ∈ privateBox P k) :
    ‖localResidual P k x‖ ≤ boundGradY P := by
  classical
  rw [localResidual_eq_toEuclideanLin_sub]
  calc ‖(localConMatrix P k).toEuclideanLin x - localConRhs P k‖
      ≤ ‖(localConMatrix P k).toEuclideanLin x‖ + ‖localConRhs P k‖ := norm_sub_le _ _
    _ ≤ ‖localConMatrix P k‖ * ‖x‖ + ‖localConRhs P k‖ :=
        add_le_add ((localConMatrix P k).l2_opNorm_mulVec x) le_rfl
    _ = ‖(localConMatrix P k)ᵀ‖ * ‖x‖ + ‖localConRhs P k‖ := by rw [l2_opNorm_transpose]
    _ ≤ ‖(localConMatrix P k)ᵀ‖ * privateRadius P k + ‖localConRhs P k‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_le_privateRadius hx) (norm_nonneg _)) le_rfl
    _ ≤ boundGradY P := le_boundGradY P k

/-- Literal expression `χ((Ãᵀ, C̃ᵀ)) * max_{X × X̃} ‖∇_{x̃} f(x, x̃)‖` in `main.tex:574-576`. -/
noncomputable def boundGradTxLit {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) : ℝ :=
  matrixChi (sharedConMatrix P)ᵀ * maxGradNormTx P gTx
theorem boundGradTxLit_def {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    boundGradTxLit P gTx = matrixChi (sharedConMatrix P)ᵀ * maxGradNormTx P gTx := by rfl
theorem boundGradTxLit_nonneg {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    0 ≤ boundGradTxLit P gTx :=
  mul_nonneg (div_nonneg (norm_nonneg _) (Matrix.minPosSingularValue_nonneg _))
    (maxGradNormTx_nonneg P gTx)

/-- Repaired shared-primal gradient bound
`M_{x̃} = maxLocalGradNormTx P gTx + ‖(sharedConMatrix P)ᵀ‖ * dualRadiusTildeY P gTx`
(`main.tex:535, 569-576`). -/
noncomputable def boundGradTx {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) : ℝ :=
  maxLocalGradNormTx P gTx + ‖(sharedConMatrix P)ᵀ‖ * dualRadiusTildeY P gTx
theorem boundGradTx_def {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    boundGradTx P gTx =
      maxLocalGradNormTx P gTx + ‖(sharedConMatrix P)ᵀ‖ * dualRadiusTildeY P gTx := by rfl
theorem boundGradTx_nonneg {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    0 ≤ boundGradTx P gTx :=
  add_nonneg (maxLocalGradNormTx_nonneg P gTx)
    (mul_nonneg (norm_nonneg _) (dualRadiusTildeY_nonneg P gTx))

/-- Exact algebraic relation `σ_max((Ãᵀ, C̃ᵀ)) * R_{ỹ} = √l * boundGradTxLit P gTx`
(`main.tex:572-574`). -/
theorem norm_transpose_mul_dualRadiusTildeY_eq {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    ‖(sharedConMatrix P)ᵀ‖ * dualRadiusTildeY P gTx = Real.sqrt l * boundGradTxLit P gTx := by
  rw [dualRadiusTildeY_def, boundGradTxLit_def, matrixChi_def]; ring

/-- Decomposition `boundGradTx P gTx = maxLocalGradNormTx P gTx + √l * boundGradTxLit P gTx`. -/
theorem boundGradTx_eq_add_sqrt_mul_boundGradTxLit {l : ℕ} (P : DistributedProgram l)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    boundGradTx P gTx = maxLocalGradNormTx P gTx + Real.sqrt l * boundGradTxLit P gTx := by
  rw [boundGradTx_def, norm_transpose_mul_dualRadiusTildeY_eq]

/-- Partial gradient of `localSaddleTerm` (`g^k`) with respect to `x̃^k` (`main.tex:535, 569`). -/
theorem hasGradientAt_localSaddleTerm_tx {l : ℕ} {P : DistributedProgram l} {L : Fin l → ℝ}
    {gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (P.n k))) (tx : SharedSpace P)
    (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h))
    (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) :
    HasGradientAt (fun tx' ↦ localSaddleTerm P k x tx' y ty)
      (gTx k x tx + sharedAdjoint P ty) tx := by
  let πL : SharedSpace P →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
    ⟨⟨fun w ↦ WithLp.toLp 2 (0, w), fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) rfl)⟩,
      fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) rfl)⟩
  let π : SharedSpace P →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
    ⟨πL, πL.continuous_of_finiteDimensional⟩
  have hpt : π tx + WithLp.toLp 2 (x, 0) = WithLp.toLp 2 (x, tx) :=
    WithLp.ofLp_injective 2 (Prod.ext (by simp [π, πL]) (by simp [π, πL]))
  have hcomp := (hpt ▸ (hObj.hasGradientAt k x tx).hasFDerivAt).comp tx
    (π.hasFDerivAt.add_const (WithLp.toLp 2 (x, 0)))
  have hfk : HasGradientAt (fun tx' ↦ P.f k x tx') (gTx k x tx) tx := by
    have hfun : ((fun z : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) ↦
        P.f k z.fst z.snd) ∘ fun w ↦ π w + WithLp.toLp 2 (x, 0)) = fun w ↦ P.f k x w :=
      funext fun w ↦ by simp [π, πL]
    rw [hfun] at hcomp; rw [hasGradientAt_iff_hasFDerivAt]
    convert hcomp using 1; ext w; simp [π, πL]
  have hres : HasGradientAt (fun tx' ↦ ⟪ty, sharedResidual P tx'⟫_ℝ) (sharedAdjoint P ty) tx :=
    hasGradientAt_of_affine_diff fun tx' ↦ sharedResidual_inner_sub P ty tx' tx
  have hrew : (fun tx' ↦ localSaddleTerm P k x tx' y ty) =
      fun tx' ↦ (P.f k x tx' + ⟪ty, sharedResidual P tx'⟫_ℝ) + ⟪y, localResidual P k x⟫_ℝ :=
    funext fun _ ↦ by simp only [localSaddleTerm_def]; ring
  rw [hrew, hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hfk.hasFDerivAt.add hres.hasFDerivAt).add_const _

/-- Bound `‖gTx k x tx + sharedAdjoint P ty‖ ≤ boundGradTx P gTx` for `x ∈ privateBox P k`,
`tx ∈ sharedBox P`, and `‖ty‖ ≤ dualRadiusTildeY P gTx` (`main.tex:535, 569-576`). -/
theorem norm_gradSepSaddle_tx_le_boundGradTx {l : ℕ} {P : DistributedProgram l} {L : Fin l → ℝ}
    {gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L) {k : Fin l}
    {x : EuclideanSpace ℝ (Fin (P.n k))} {tx : SharedSpace P}
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hx : x ∈ privateBox P k) (htx : tx ∈ sharedBox P) (hty : ‖ty‖ ≤ dualRadiusTildeY P gTx) :
    ‖gTx k x tx + sharedAdjoint P ty‖ ≤ boundGradTx P gTx := by
  rw [boundGradTx_def]
  exact (norm_add_le _ _).trans (add_le_add (norm_gTx_le_maxLocalGradNormTx hObj hx htx)
    ((norm_sharedAdjoint_le P ty).trans (mul_le_mul_of_nonneg_left hty (norm_nonneg _))))

/-- Distributed-dual specialization of `norm_gradSepSaddle_tx_le_boundGradTx`. -/
theorem norm_gradSepSaddle_tx_le_boundGradTx_of_distDual {l : ℕ} {P : DistributedProgram l}
    {L : Fin l → ℝ}
    {gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L) {k : Fin l}
    {x : EuclideanSpace ℝ (Fin (P.n k))} {tx : SharedSpace P}
    {tby : DistDualSpace l P.mShared P.hShared}
    (hx : x ∈ privateBox P k) (htx : tx ∈ sharedBox P) (htby : ‖tby‖ ≤ dualRadiusTildeY P gTx) :
    ‖gTx k x tx + sharedAdjoint P (tby k)‖ ≤ boundGradTx P gTx :=
  norm_gradSepSaddle_tx_le_boundGradTx hObj hx htx ((norm_apply_le_of_piLp tby k).trans htby)

end GradientBounds

/-! ### 2. Section 6.2: Consensus Dual Radii, Ball-Localized Saddle Set, and Lemma 2 -/

section ConsensusRadiiAndLemma2

/-- Consensus multiplier radius `R_z = √(2l) M_y / λ_min^+(W)` (`main.tex:584`). -/
noncomputable def consRadiusZ {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ) :
    ℝ := Real.sqrt (2 * l) * boundGradY P / W.lambdaMinPos
theorem consRadiusZ_def {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ) :
    consRadiusZ P W = Real.sqrt (2 * l) * boundGradY P / W.lambdaMinPos := by rfl
theorem consRadiusZ_nonneg {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ) :
    0 ≤ consRadiusZ P W :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (boundGradY_nonneg P)) (Matrix.lambdaMinPos_nonneg W)

/-- Shared-consensus multiplier radius `R_{z̃} = √(2l) M_{x̃} / λ_min^+(W)` (`main.tex:585`). -/
noncomputable def consRadiusTildeZ {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) : ℝ :=
  Real.sqrt (2 * l) * boundGradTx P gTx / W.lambdaMinPos
theorem consRadiusTildeZ_def {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    consRadiusTildeZ P W gTx = Real.sqrt (2 * l) * boundGradTx P gTx / W.lambdaMinPos := by rfl
theorem consRadiusTildeZ_nonneg {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P) :
    0 ≤ consRadiusTildeZ P W gTx :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (boundGradTx_nonneg P gTx))
    (Matrix.lambdaMinPos_nonneg W)

/-- Consensus lift bound (`main.tex:581-587`): any centralized saddle point `(bx, tx, y, ty)` with
`‖l⁻¹ • ty‖ ≤ dualRadiusTildeY P gTx` lifts to an unconstrained distributed saddle point satisfying
`‖bz‖ ≤ consRadiusZ P W` and `‖tbz‖ ≤ consRadiusTildeZ P W gTx`. -/
theorem exists_distSaddlePoint_consRadius_of_centralSaddlePoint {l : ℕ} [NeZero l]
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {P : DistributedProgram l} {L : Fin l → ℝ}
    {gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P} {y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hsp : IsCentralSaddlePoint P bx tx y ty)
    (hty_bound : ‖(l : ℝ)⁻¹ • ty‖ ≤ dualRadiusTildeY P gTx) :
    ∃ (bz : DistDualSpace l P.m P.h) (tbz : SharedCopies P),
      IsDistSaddlePoint P W bx (constSharedCopies P tx) bz
        (constDistDual l y) (constDistDual l ((l : ℝ)⁻¹ • ty)) tbz ∧
      ‖bz‖ ≤ consRadiusZ P W ∧ ‖tbz‖ ≤ consRadiusTildeZ P W gTx := by
  obtain ⟨bz, tbz, hsp_d, -, -, hbz_le, htbz_le⟩ :=
    centralSaddlePoint_to_distSaddlePoint hW hObj hsp
  have hsqrt_le : Real.sqrt l ≤ Real.sqrt (2 * l) :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have hu_y := (norm_piLp_le_sqrt_mul (WithLp.toLp 2 fun k ↦ localResidual P k (bx k))
    (boundGradY_nonneg P) fun k ↦ norm_localResidual_le_boundGradY (hsp.1.1 k)).trans
    (mul_le_mul_of_nonneg_right hsqrt_le (boundGradY_nonneg P))
  have hu_tx := (norm_piLp_le_sqrt_mul
    (WithLp.toLp 2 fun k ↦ gTx k (bx k) tx + (l : ℝ)⁻¹ • sharedAdjoint P ty)
    (boundGradTx_nonneg P gTx) fun k ↦ by
      change ‖gTx k (bx k) tx + (l : ℝ)⁻¹ • sharedAdjoint P ty‖ ≤ boundGradTx P gTx
      rw [← sharedAdjoint_smul]
      exact norm_gradSepSaddle_tx_le_boundGradTx hObj (hsp.1.1 k) hsp.1.2 hty_bound).trans
    (mul_le_mul_of_nonneg_right hsqrt_le (boundGradTx_nonneg P gTx))
  refine ⟨bz, tbz, hsp_d, ?_, ?_⟩
  · rw [consRadiusZ_def, div_eq_inv_mul]
    exact hbz_le.trans
      (mul_le_mul_of_nonneg_left hu_y (inv_nonneg.mpr (Matrix.lambdaMinPos_nonneg W)))
  · rw [consRadiusTildeZ_def, div_eq_inv_mul]
    exact htbz_le.trans
      (mul_le_mul_of_nonneg_left hu_tx (inv_nonneg.mpr (Matrix.lambdaMinPos_nonneg W)))

/-- Ball-localized primal block family `(X, X̃^l, B(0, R_z))`. -/
noncomputable def ballAlgPrimalBlocks {l : ℕ} (P : DistributedProgram l) (R_z : ℝ) :
    ∀ i : Fin 3, Set (PrimalBlockType P i) :=
  primalBlocksGen P (privateBox P) (sharedBox P) (Metric.closedBall 0 R_z)

theorem ballAlgPrimalBlocks_def {l : ℕ} (P : DistributedProgram l) (R_z : ℝ) :
    ballAlgPrimalBlocks P R_z =
      primalBlocksGen P (privateBox P) (sharedBox P) (Metric.closedBall 0 R_z) := by rfl
@[simp, grind =] theorem ballAlgPrimalBlocks_zero {l : ℕ} (P : DistributedProgram l) (R_z : ℝ) :
    ballAlgPrimalBlocks P R_z 0 = privateBoxSet P := by
  rw [ballAlgPrimalBlocks_def, primalBlocksGen_zero, privateBoxSet_def]
@[simp, grind =] theorem ballAlgPrimalBlocks_one {l : ℕ} (P : DistributedProgram l) (R_z : ℝ) :
    ballAlgPrimalBlocks P R_z 1 = sharedCopiesBox P := by
  rw [ballAlgPrimalBlocks_def, primalBlocksGen_one, sharedCopiesBox_def]
@[simp, grind =] theorem ballAlgPrimalBlocks_two {l : ℕ} (P : DistributedProgram l) (R_z : ℝ) :
    ballAlgPrimalBlocks P R_z 2 = Metric.closedBall 0 R_z := by
  rw [ballAlgPrimalBlocks_def, primalBlocksGen_two]

/-- Ball-localized dual block family `(Y^l ∩ B(0, R_y), Ỹ^l ∩ B(0, R_ty), B(0, R_tz))`. -/
noncomputable def ballAlgDualBlocks {l : ℕ} (P : DistributedProgram l) (R_y R_ty R_tz : ℝ) :
    ∀ j : Fin 3, Set (DualBlockType P j) :=
  dualBlocksGen P (distDualCone l P.m P.h ∩ Metric.closedBall 0 R_y)
    (distDualCone l P.mShared P.hShared ∩ Metric.closedBall 0 R_ty) (Metric.closedBall 0 R_tz)

theorem ballAlgDualBlocks_def {l : ℕ} (P : DistributedProgram l) (R_y R_ty R_tz : ℝ) :
    ballAlgDualBlocks P R_y R_ty R_tz =
      dualBlocksGen P (distDualCone l P.m P.h ∩ Metric.closedBall 0 R_y)
        (distDualCone l P.mShared P.hShared ∩ Metric.closedBall 0 R_ty)
        (Metric.closedBall 0 R_tz) := by rfl
@[simp, grind =] theorem ballAlgDualBlocks_zero {l : ℕ} (P : DistributedProgram l)
    (R_y R_ty R_tz : ℝ) :
    ballAlgDualBlocks P R_y R_ty R_tz 0 = distDualCone l P.m P.h ∩ Metric.closedBall 0 R_y := by
  rw [ballAlgDualBlocks_def, dualBlocksGen_zero]
@[simp, grind =] theorem ballAlgDualBlocks_one {l : ℕ} (P : DistributedProgram l)
    (R_y R_ty R_tz : ℝ) : ballAlgDualBlocks P R_y R_ty R_tz 1 =
      distDualCone l P.mShared P.hShared ∩ Metric.closedBall 0 R_ty := by
  rw [ballAlgDualBlocks_def, dualBlocksGen_one]
@[simp, grind =] theorem ballAlgDualBlocks_two {l : ℕ} (P : DistributedProgram l)
    (R_y R_ty R_tz : ℝ) : ballAlgDualBlocks P R_y R_ty R_tz 2 = Metric.closedBall 0 R_tz := by
  rw [ballAlgDualBlocks_def, dualBlocksGen_two]

/-- Product ball-localized primal domain `Optimization.productSet (ballAlgPrimalBlocks P R_z)`. -/
noncomputable def ballAlgPrimalSet {l : ℕ} (P : DistributedProgram l) (R_z : ℝ) :
    Set (PrimalState P) := Optimization.productSet (ballAlgPrimalBlocks P R_z)

theorem ballAlgPrimalSet_def {l : ℕ} (P : DistributedProgram l) (R_z : ℝ) :
    ballAlgPrimalSet P R_z = Optimization.productSet (ballAlgPrimalBlocks P R_z) := by rfl

/-- Product ball-localized dual domain `Optimization.productSet (ballAlgDualBlocks P ...)`. -/
noncomputable def ballAlgDualSet {l : ℕ} (P : DistributedProgram l) (R_y R_ty R_tz : ℝ) :
    Set (DualState P) := Optimization.productSet (ballAlgDualBlocks P R_y R_ty R_tz)

theorem ballAlgDualSet_def {l : ℕ} (P : DistributedProgram l) (R_y R_ty R_tz : ℝ) :
    ballAlgDualSet P R_y R_ty R_tz =
      Optimization.productSet (ballAlgDualBlocks P R_y R_ty R_tz) := by rfl

/-- Six-block ball-localized product saddle constraint domain (Lemmas 1 and 2). -/
noncomputable def ballAlgSaddleSet {l : ℕ} (P : DistributedProgram l) (R_z R_y R_ty R_tz : ℝ) :
    Set (SaddleState P) :=
  Optimization.productSet (Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
    (ballAlgPrimalBlocks P R_z) (ballAlgDualBlocks P R_y R_ty R_tz))

theorem ballAlgSaddleSet_def {l : ℕ} (P : DistributedProgram l) (R_z R_y R_ty R_tz : ℝ) :
    ballAlgSaddleSet P R_z R_y R_ty R_tz =
      Optimization.productSet (Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
        (ballAlgPrimalBlocks P R_z) (ballAlgDualBlocks P R_y R_ty R_tz)) := by rfl

theorem ballAlgSaddleSet_eq_sumProductSet {l : ℕ} (P : DistributedProgram l)
    (R_z R_y R_ty R_tz : ℝ) : ballAlgSaddleSet P R_z R_y R_ty R_tz =
      Optimization.sumProductSet (ballAlgPrimalSet P R_z) (ballAlgDualSet P R_y R_ty R_tz) := by
  rw [ballAlgSaddleSet_def, ballAlgPrimalSet_def, ballAlgDualSet_def]
  exact (Optimization.sumProductSet_productSet (H := SaddleBlockType P)
    (ballAlgPrimalBlocks P R_z) (ballAlgDualBlocks P R_y R_ty R_tz)).symm

theorem isClosed_ballAlgPrimalBlocks {l : ℕ} (P : DistributedProgram l) (R_z : ℝ) (i : Fin 3) :
    IsClosed (ballAlgPrimalBlocks P R_z i) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ballAlgPrimalBlocks_zero, ballAlgPrimalBlocks_one, ballAlgPrimalBlocks_two]
  exacts [isClosed_privateBoxSet P, isClosed_sharedCopiesBox P, Metric.isClosed_closedBall]

theorem convex_ballAlgPrimalBlocks {l : ℕ} (P : DistributedProgram l) (R_z : ℝ) (i : Fin 3) :
    Convex ℝ (ballAlgPrimalBlocks P R_z i) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ballAlgPrimalBlocks_zero, ballAlgPrimalBlocks_one, ballAlgPrimalBlocks_two]
  exacts [convex_privateBoxSet P, convex_sharedCopiesBox P, convex_closedBall 0 R_z]

theorem isClosed_ballAlgDualBlocks {l : ℕ} (P : DistributedProgram l) (R_y R_ty R_tz : ℝ)
    (j : Fin 3) : IsClosed (ballAlgDualBlocks P R_y R_ty R_tz j) := by
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ballAlgDualBlocks_zero, ballAlgDualBlocks_one, ballAlgDualBlocks_two]
  exacts [(isClosed_distDualCone l P.m P.h).inter Metric.isClosed_closedBall,
    (isClosed_distDualCone l P.mShared P.hShared).inter Metric.isClosed_closedBall,
    Metric.isClosed_closedBall]

theorem convex_ballAlgDualBlocks {l : ℕ} (P : DistributedProgram l) (R_y R_ty R_tz : ℝ)
    (j : Fin 3) : Convex ℝ (ballAlgDualBlocks P R_y R_ty R_tz j) := by
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ballAlgDualBlocks_zero, ballAlgDualBlocks_one, ballAlgDualBlocks_two]
  exacts [(convex_distDualCone l P.m P.h).inter (convex_closedBall 0 R_y),
    (convex_distDualCone l P.mShared P.hShared).inter (convex_closedBall 0 R_ty),
    convex_closedBall 0 R_tz]

theorem nonempty_ballAlgPrimalBlocks {l : ℕ} {P : DistributedProgram l} {R_z : ℝ}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (hRz : 0 ≤ R_z) (i : Fin 3) : (ballAlgPrimalBlocks P R_z i).Nonempty := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ballAlgPrimalBlocks_zero, ballAlgPrimalBlocks_one, ballAlgPrimalBlocks_two]
  exacts [Optimization.nonempty_productSet_iff.mpr fun k ↦ nonempty_privateBox_iff.mpr (hx k),
    Optimization.nonempty_productSet_iff.mpr fun _ ↦ nonempty_sharedBox_iff.mpr htx,
    ⟨0, Metric.mem_closedBall_self hRz⟩]

theorem nonempty_ballAlgDualBlocks {l : ℕ} (P : DistributedProgram l) {R_y R_ty R_tz : ℝ}
    (hRy : 0 ≤ R_y) (hRty : 0 ≤ R_ty) (hRtz : 0 ≤ R_tz) (j : Fin 3) :
    (ballAlgDualBlocks P R_y R_ty R_tz j).Nonempty := by
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ballAlgDualBlocks_zero, ballAlgDualBlocks_one, ballAlgDualBlocks_two]
  exacts [⟨0, fun _ ↦ zero_mem_dualCone P.m P.h, Metric.mem_closedBall_self hRy⟩,
    ⟨0, fun _ ↦ zero_mem_dualCone P.mShared P.hShared, Metric.mem_closedBall_self hRty⟩,
    ⟨0, Metric.mem_closedBall_self hRtz⟩]

theorem isClosed_ballAlgPrimalSet {l : ℕ} (P : DistributedProgram l) (R_z : ℝ) :
    IsClosed (ballAlgPrimalSet P R_z) :=
  Optimization.isClosed_productSet (isClosed_ballAlgPrimalBlocks P R_z)

theorem convex_ballAlgPrimalSet {l : ℕ} (P : DistributedProgram l) (R_z : ℝ) :
    Convex ℝ (ballAlgPrimalSet P R_z) :=
  Optimization.convex_productSet (convex_ballAlgPrimalBlocks P R_z)

theorem isClosed_ballAlgDualSet {l : ℕ} (P : DistributedProgram l) (R_y R_ty R_tz : ℝ) :
    IsClosed (ballAlgDualSet P R_y R_ty R_tz) :=
  Optimization.isClosed_productSet (isClosed_ballAlgDualBlocks P R_y R_ty R_tz)

theorem convex_ballAlgDualSet {l : ℕ} (P : DistributedProgram l) (R_y R_ty R_tz : ℝ) :
    Convex ℝ (ballAlgDualSet P R_y R_ty R_tz) :=
  Optimization.convex_productSet (convex_ballAlgDualBlocks P R_y R_ty R_tz)

theorem isClosed_ballAlgSaddleSet {l : ℕ} (P : DistributedProgram l) (R_z R_y R_ty R_tz : ℝ) :
    IsClosed (ballAlgSaddleSet P R_z R_y R_ty R_tz) :=
  Optimization.isClosed_productSet fun
    | .inl i => isClosed_ballAlgPrimalBlocks P R_z i
    | .inr j => isClosed_ballAlgDualBlocks P R_y R_ty R_tz j

theorem convex_ballAlgSaddleSet {l : ℕ} (P : DistributedProgram l) (R_z R_y R_ty R_tz : ℝ) :
    Convex ℝ (ballAlgSaddleSet P R_z R_y R_ty R_tz) :=
  Optimization.convex_productSet fun
    | .inl i => convex_ballAlgPrimalBlocks P R_z i
    | .inr j => convex_ballAlgDualBlocks P R_y R_ty R_tz j

theorem nonempty_ballAlgPrimalSet {l : ℕ} {P : DistributedProgram l} {R_z : ℝ}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (hRz : 0 ≤ R_z) : (ballAlgPrimalSet P R_z).Nonempty :=
  Optimization.nonempty_productSet_iff.mpr (nonempty_ballAlgPrimalBlocks hx htx hRz)

theorem nonempty_ballAlgDualSet {l : ℕ} (P : DistributedProgram l) {R_y R_ty R_tz : ℝ}
    (hRy : 0 ≤ R_y) (hRty : 0 ≤ R_ty) (hRtz : 0 ≤ R_tz) :
    (ballAlgDualSet P R_y R_ty R_tz).Nonempty :=
  Optimization.nonempty_productSet_iff.mpr (nonempty_ballAlgDualBlocks P hRy hRty hRtz)

theorem nonempty_ballAlgSaddleSet {l : ℕ} {P : DistributedProgram l} {R_z R_y R_ty R_tz : ℝ}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (hRz : 0 ≤ R_z) (hRy : 0 ≤ R_y) (hRty : 0 ≤ R_ty) (hRtz : 0 ≤ R_tz) :
    (ballAlgSaddleSet P R_z R_y R_ty R_tz).Nonempty :=
  Optimization.nonempty_productSet_iff.mpr fun
    | .inl i => nonempty_ballAlgPrimalBlocks hx htx hRz i
    | .inr j => nonempty_ballAlgDualBlocks P hRy hRty hRtz j

theorem mem_ballAlgPrimalSet_iff {l : ℕ} {P : DistributedProgram l} {R_z : ℝ}
    {u : PrimalState P} : u ∈ ballAlgPrimalSet P R_z ↔
      u 0 ∈ privateBoxSet P ∧ u 1 ∈ sharedCopiesBox P ∧ ‖u 2‖ ≤ R_z := by
  rw [ballAlgPrimalSet_def, Optimization.mem_productSet_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩,
    fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  fin_cases i <;> simp [h0, h1, h2]

theorem mem_ballAlgDualSet_iff {l : ℕ} {P : DistributedProgram l} {R_y R_ty R_tz : ℝ}
    {v : DualState P} : v ∈ ballAlgDualSet P R_y R_ty R_tz ↔
      v 0 ∈ distDualCone l P.m P.h ∧ ‖v 0‖ ≤ R_y ∧
        v 1 ∈ distDualCone l P.mShared P.hShared ∧ ‖v 1‖ ≤ R_ty ∧ ‖v 2‖ ≤ R_tz := by
  rw [ballAlgDualSet_def, Optimization.mem_productSet_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h0c, h0n, h1c, h1n, h2n⟩ j ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [ballAlgDualBlocks_zero, ballAlgDualBlocks_one, ballAlgDualBlocks_two,
      Set.mem_inter_iff, mem_closedBall_zero_iff] at h0 h1 h2
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2⟩
  · fin_cases j <;> simp [h0c, h0n, h1c, h1n, h2n]

@[simp, grind =] theorem mem_ballAlgSaddleSet_iff {l : ℕ} {P : DistributedProgram l}
    {R_z R_y R_ty R_tz : ℝ} {z : SaddleState P} : z ∈ ballAlgSaddleSet P R_z R_y R_ty R_tz ↔
      Optimization.sumLeftPiLp z ∈ ballAlgPrimalSet P R_z ∧
        Optimization.sumRightPiLp z ∈ ballAlgDualSet P R_y R_ty R_tz := by
  rw [ballAlgSaddleSet_eq_sumProductSet, Optimization.mem_sumProductSet_iff]

theorem ballAlgPrimalSet_subset_algPrimalSet {l : ℕ} (P : DistributedProgram l) (R_z : ℝ) :
    ballAlgPrimalSet P R_z ⊆ algPrimalSet P := fun _ hu ↦ by
  rw [mem_ballAlgPrimalSet_iff] at hu
  exact mem_algPrimalSet_iff.mpr ⟨hu.1, hu.2.1, Set.mem_univ _⟩

theorem ballAlgDualSet_subset_algDualSet {l : ℕ} (P : DistributedProgram l) (R_y R_ty R_tz : ℝ) :
    ballAlgDualSet P R_y R_ty R_tz ⊆ algDualSet P := fun _ hv ↦ by
  rw [mem_ballAlgDualSet_iff] at hv
  exact mem_algDualSet_iff.mpr ⟨hv.1, hv.2.2.1, Set.mem_univ _⟩

theorem ballAlgSaddleSet_subset_algSaddleSet {l : ℕ} (P : DistributedProgram l)
    (R_z R_y R_ty R_tz : ℝ) : ballAlgSaddleSet P R_z R_y R_ty R_tz ⊆ algSaddleSet P :=
  fun _ hz ↦ mem_algSaddleSet_iff.mpr
    ⟨ballAlgPrimalSet_subset_algPrimalSet P R_z (mem_ballAlgSaddleSet_iff.mp hz).1,
     ballAlgDualSet_subset_algDualSet P R_y R_ty R_tz (mem_ballAlgSaddleSet_iff.mp hz).2⟩

theorem convexOn_ballAlgPrimalSet_distSaddlePhi {l : ℕ} {P : DistributedProgram l}
    (W : Matrix (Fin l) (Fin l) ℝ) {L : Fin l → ℝ}
    {gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L) (R_z : ℝ) (v : DualState P) :
    ConvexOn ℝ (ballAlgPrimalSet P R_z) (fun u ↦ distSaddlePhi P W u v) := by
  rw [ballAlgPrimalSet_def, ballAlgPrimalBlocks_def]
  exact convexOn_distSaddlePhi_primal W hObj (fun _ ↦ Set.Subset.rfl) (convex_privateBox P)
    Set.Subset.rfl (convex_sharedBox P) (convex_closedBall 0 R_z) v

theorem concaveOn_ballAlgDualSet_distSaddlePhi {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ) (R_y R_ty R_tz : ℝ) (u : PrimalState P) :
    ConcaveOn ℝ (ballAlgDualSet P R_y R_ty R_tz) (fun v ↦ distSaddlePhi P W u v) := by
  rw [ballAlgDualSet_def, ballAlgDualBlocks_def]
  exact concaveOn_distSaddlePhi_dual P W
    ((convex_distDualCone l P.m P.h).inter (convex_closedBall 0 R_y))
    ((convex_distDualCone l P.mShared P.hShared).inter (convex_closedBall 0 R_ty))
    (convex_closedBall 0 R_tz) u

theorem metricProj_ballAlgSaddleSet_apply {l : ℕ} {P : DistributedProgram l}
    {R_z R_y R_ty R_tz : ℝ} (hx : ∀ k i, P.xLo k i ≤ P.xHi k i)
    (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i) (hRz : 0 ≤ R_z) (hRy : 0 ≤ R_y)
    (hRty : 0 ≤ R_ty) (hRtz : 0 ≤ R_tz) (q : SaddleState P) (idx : Fin 3 ⊕ Fin 3) :
    Optimization.metricProj (ballAlgSaddleSet P R_z R_y R_ty R_tz) q idx =
      Optimization.metricProj (Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
        (ballAlgPrimalBlocks P R_z) (ballAlgDualBlocks P R_y R_ty R_tz) idx) (q idx) := by
  rw [ballAlgSaddleSet_def]
  exact Optimization.metricProj_productSet
    (fun | .inl i => nonempty_ballAlgPrimalBlocks hx htx hRz i
         | .inr j => nonempty_ballAlgDualBlocks P hRy hRty hRtz j)
    (fun | .inl i => isClosed_ballAlgPrimalBlocks P R_z i
         | .inr j => isClosed_ballAlgDualBlocks P R_y R_ty R_tz j)
    (fun | .inl i => convex_ballAlgPrimalBlocks P R_z i
         | .inr j => convex_ballAlgDualBlocks P R_y R_ty R_tz j) q idx

/-- **Lemma 2 (forward, `main.tex:581-587`)**: any unconstrained distributed saddle point satisfying
`‖bz‖ ≤ R_z`, `‖by_‖ ≤ R_y`, `‖tby‖ ≤ R_ty`, and `‖tbz‖ ≤ R_tz` is a saddle point of
`distSaddlePhi P W` on `ballAlgPrimalSet P R_z × ballAlgDualSet P R_y R_ty R_tz`. -/
theorem isDistSaddlePoint_to_ballAlgSaddleSet {l : ℕ} {P : DistributedProgram l}
    {W : Matrix (Fin l) (Fin l) ℝ} {R_z R_y R_ty R_tz : ℝ}
    {bx : PrivateSpace P} {tbx : SharedCopies P} {bz by_ : DistDualSpace l P.m P.h}
    {tby : DistDualSpace l P.mShared P.hShared} {tbz : SharedCopies P}
    (hsp : IsDistSaddlePoint P W bx tbx bz by_ tby tbz)
    (hbz : ‖bz‖ ≤ R_z) (hby : ‖by_‖ ≤ R_y) (htby : ‖tby‖ ≤ R_ty) (htbz : ‖tbz‖ ≤ R_tz) :
    mkPrimalState P bx tbx bz ∈ ballAlgPrimalSet P R_z ∧
      mkDualState P by_ tby tbz ∈ ballAlgDualSet P R_y R_ty R_tz ∧
      IsSaddlePointOn (ballAlgPrimalSet P R_z) (ballAlgDualSet P R_y R_ty R_tz)
        (distSaddlePhi P W) (mkPrimalState P bx tbx bz) (mkDualState P by_ tby tbz) := by
  have halg : mkPrimalState P bx tbx bz ∈ algPrimalSet P ∧
      mkDualState P by_ tby tbz ∈ algDualSet P ∧
      IsSaddlePointOn (algPrimalSet P) (algDualSet P) (distSaddlePhi P W)
        (mkPrimalState P bx tbx bz) (mkDualState P by_ tby tbz) := by
    rw [isSaddlePointOn_algSet_iff_isDistSaddlePoint]
    simpa only [mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two,
      mkDualState_zero, mkDualState_one, mkDualState_two] using hsp
  have hu : mkPrimalState P bx tbx bz ∈ ballAlgPrimalSet P R_z := by
    rw [mem_ballAlgPrimalSet_iff]; simp [hsp.1.1, hsp.1.2.1, hbz]
  have hv : mkDualState P by_ tby tbz ∈ ballAlgDualSet P R_y R_ty R_tz := by
    rw [mem_ballAlgDualSet_iff]; simp [hsp.2.1.1, hby, hsp.2.1.2.1, htby, htbz]
  exact ⟨hu, hv, fun u' hu' v' hv' ↦
    halg.2.2 u' (ballAlgPrimalSet_subset_algPrimalSet P R_z hu')
      v' (ballAlgDualSet_subset_algDualSet P R_y R_ty R_tz hv')⟩

private lemma distSaddlePhi_dual_affine {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ) (u : PrimalState P) (v₁ v₂ : DualState P) (t : ℝ) :
    distSaddlePhi P W u ((1 - t) • v₁ + t • v₂) =
      (1 - t) * distSaddlePhi P W u v₁ + t * distSaddlePhi P W u v₂ := by
  have hcomm : commAction W (((1 - t) • v₁ + t • v₂) 0) =
      (1 - t) • commAction W (v₁ 0) + t • commAction W (v₂ 0) := by
    change commAction W ((1 - t) • v₁ 0 + t • v₂ 0) = _
    rw [commAction_add, commAction_smul, commAction_smul]
  rw [distSaddlePhi_def, distSaddlePhi_def, distSaddlePhi_def]; simp only [distLagrangian_def]
  rw [hcomm, show ((1 - t) • v₁ + t • v₂) 2 = (1 - t) • v₁ 2 + t • v₂ 2 from rfl]
  simp only [PiLp.add_apply, PiLp.smul_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ k : Fin l, ((1 - t) * P.f k (u 0 k) (u 1 k) + t * P.f k (u 0 k) (u 1 k)) =
      ∑ k : Fin l, P.f k (u 0 k) (u 1 k) := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

private lemma step_ball_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} {t R : ℝ} (ht : 0 ≤ t) (hle : t ≤ (R - ‖a‖) / (‖b - a‖ + 1)) :
    ‖(1 - t) • a + t • b‖ ≤ R := by
  have heq : (1 - t) • a + t • b = a + t • (b - a) := by rw [sub_smul, one_smul, smul_sub]; abel
  have hd : (0 : ℝ) < ‖b - a‖ + 1 := by positivity
  have hmul : t * ‖b - a‖ ≤ R - ‖a‖ := calc
    t * ‖b - a‖ ≤ t * (‖b - a‖ + 1) := by nlinarith
    _ ≤ ((R - ‖a‖) / (‖b - a‖ + 1)) * (‖b - a‖ + 1) := mul_le_mul_of_nonneg_right hle hd.le
    _ = R - ‖a‖ := div_mul_cancel₀ _ hd.ne'
  rw [heq]; calc ‖a + t • (b - a)‖ ≤ ‖a‖ + ‖t • (b - a)‖ := norm_add_le _ _
    _ = ‖a‖ + t * ‖b - a‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
    _ ≤ R := by linarith

/-- **Lemma 2 (strict-slack converse, `main.tex:581-587`)**: any saddle point `(u, v)` of
`distSaddlePhi P W` on `ballAlgPrimalSet P R_z × ballAlgDualSet P R_y R_ty R_tz` with strict slack
`‖u 2‖ < R_z`, `‖v 0‖ < R_y`, `‖v 1‖ < R_ty`, and `‖v 2‖ < R_tz` is an unconstrained distributed
saddle point (`IsDistSaddlePoint`). -/
theorem isDistSaddlePoint_of_ballAlgSaddleSet_lt {l : ℕ} {P : DistributedProgram l}
    {W : Matrix (Fin l) (Fin l) ℝ} {R_z R_y R_ty R_tz : ℝ} {u : PrimalState P} {v : DualState P}
    (hu : u ∈ ballAlgPrimalSet P R_z) (hv : v ∈ ballAlgDualSet P R_y R_ty R_tz)
    (hsaddle : IsSaddlePointOn (ballAlgPrimalSet P R_z) (ballAlgDualSet P R_y R_ty R_tz)
      (distSaddlePhi P W) u v)
    (hbz_lt : ‖u 2‖ < R_z) (hby_lt : ‖v 0‖ < R_y)
    (htby_lt : ‖v 1‖ < R_ty) (htbz_lt : ‖v 2‖ < R_tz) :
    IsDistSaddlePoint P W (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) := by
  rw [← isSaddlePointOn_algSet_iff_isDistSaddlePoint]
  refine ⟨ballAlgPrimalSet_subset_algPrimalSet P R_z hu,
    ballAlgDualSet_subset_algDualSet P R_y R_ty R_tz hv, fun u' hu' v' hv' ↦ ?_⟩
  have hu_mem := mem_ballAlgPrimalSet_iff.mp hu
  have hv_mem := mem_ballAlgDualSet_iff.mp hv
  have hcomm_v0 : commAction W (v 0) = 0 := by
    let w := commAction W (v 0)
    let s := (R_z - ‖u 2‖) / (‖w‖ + 1)
    have hs_pos : 0 < s := div_pos (sub_pos.mpr hbz_lt) (by positivity)
    have hnorm_bz : ‖u 2 - s • w‖ ≤ R_z := by
      have heq : (1 - s) • u 2 + s • (u 2 - w) = u 2 - s • w := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [← heq]; exact step_ball_norm (a := u 2) (b := u 2 - w) (R := R_z) hs_pos.le (by simp [s])
    let uTest := mkPrimalState P (u 0) (u 1) (u 2 - s • w)
    have huTest : uTest ∈ ballAlgPrimalSet P R_z := by
      rw [mem_ballAlgPrimalSet_iff]; simp [uTest, hu_mem.1, hu_mem.2.1, hnorm_bz]
    have hineq := hsaddle uTest huTest v hv
    rw [distSaddlePhi_def, distSaddlePhi_def] at hineq
    simp only [uTest, mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two,
      distLagrangian_def, inner_sub_left, real_inner_smul_left] at hineq
    have hinner : ⟪w, commAction W (v 0)⟫_ℝ ≤ 0 := by
      by_contra hpos; push Not at hpos; nlinarith [mul_pos hs_pos hpos]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by rwa [← real_inner_self_eq_norm_sq]) (sq_nonneg ‖w‖)))
  have hmin : distSaddlePhi P W u v ≤ distSaddlePhi P W u' v := by
    have hu'_mem := mem_distPrimalSet_iff.mp (mem_algPrimalSet_iff.mp hu')
    let uProj := mkPrimalState P (u' 0) (u' 1) (u 2)
    have huProj : uProj ∈ ballAlgPrimalSet P R_z := by
      rw [mem_ballAlgPrimalSet_iff]; simp [uProj, hu'_mem.1, hu'_mem.2.1, hu_mem.2.2]
    have heq : distSaddlePhi P W uProj v = distSaddlePhi P W u' v := by
      rw [distSaddlePhi_def, distSaddlePhi_def]; simp [uProj, distLagrangian_def, hcomm_v0]
    exact heq ▸ hsaddle uProj huProj v hv
  have hmax : distSaddlePhi P W u v' ≤ distSaddlePhi P W u v := by
    have hv'_mem := mem_distDualSet_iff.mp (mem_algDualSet_iff.mp hv')
    let t₀ := (R_y - ‖v 0‖) / (‖v' 0 - v 0‖ + 1)
    let t₁ := (R_ty - ‖v 1‖) / (‖v' 1 - v 1‖ + 1)
    let t₂ := (R_tz - ‖v 2‖) / (‖v' 2 - v 2‖ + 1)
    let t := min 1 (min t₀ (min t₁ t₂))
    have ht_pos : 0 < t := lt_min zero_lt_one (lt_min (div_pos (sub_pos.mpr hby_lt) (by positivity))
      (lt_min (div_pos (sub_pos.mpr htby_lt) (by positivity))
        (div_pos (sub_pos.mpr htbz_lt) (by positivity))))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have hvComb : (1 - t) • v + t • v' ∈ ballAlgDualSet P R_y R_ty R_tz :=
      mem_ballAlgDualSet_iff.mpr
        ⟨convex_distDualCone l P.m P.h hv_mem.1 hv'_mem.1 (sub_nonneg.mpr ht_le1)
            ht_pos.le (by ring),
          step_ball_norm (a := v 0) (b := v' 0) ht_pos.le
            ((min_le_right _ _).trans (min_le_left _ _)),
          convex_distDualCone l P.mShared P.hShared hv_mem.2.2.1 hv'_mem.2.1
            (sub_nonneg.mpr ht_le1) ht_pos.le (by ring),
          step_ball_norm (a := v 1) (b := v' 1) ht_pos.le
            (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)),
          step_ball_norm (a := v 2) (b := v' 2) ht_pos.le
            (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))⟩
    have hineq := hsaddle u hu ((1 - t) • v + t • v') hvComb
    rw [distSaddlePhi_dual_affine] at hineq; nlinarith
  exact hmax.trans hmin

/-- Combined Section 6.1–6.2 interior localization: any interior centralized saddle point with
kernel-orthogonal multipliers lifts to an unconstrained distributed saddle point that also lies in
and solves the six-block ball-constrained saddle problem. -/
theorem exists_ballAlg_distSaddlePoint_of_interior {l : ℕ} [NeZero l]
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {P : DistributedProgram l} {L : Fin l → ℝ}
    {gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P} {y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hsp : IsCentralSaddlePoint P bx tx y ty)
    (hbx_int : bx ∈ interior (privateBoxSet P)) (htx_int : tx ∈ interior (sharedBox P))
    (hy_orth : y ∈ (LinearMap.ker (coupledConMatrix P)ᵀ.toEuclideanLin)ᗮ)
    (hty_orth : ty ∈ (LinearMap.ker (sharedConMatrix P)ᵀ.toEuclideanLin)ᗮ) :
    ∃ (bz : DistDualSpace l P.m P.h) (tbz : SharedCopies P),
      IsDistSaddlePoint P W bx (constSharedCopies P tx) bz
        (constDistDual l y) (constDistDual l ((l : ℝ)⁻¹ • ty)) tbz ∧
      ‖bz‖ ≤ consRadiusZ P W ∧ ‖constDistDual l y‖ ≤ dualRadiusY P gX ∧
      ‖constDistDual l ((l : ℝ)⁻¹ • ty)‖ ≤ dualRadiusTildeY P gTx ∧
      ‖tbz‖ ≤ consRadiusTildeZ P W gTx ∧
      mkPrimalState P bx (constSharedCopies P tx) bz ∈ ballAlgPrimalSet P (consRadiusZ P W) ∧
      mkDualState P (constDistDual l y) (constDistDual l ((l : ℝ)⁻¹ • ty)) tbz ∈
        ballAlgDualSet P (dualRadiusY P gX) (dualRadiusTildeY P gTx) (consRadiusTildeZ P W gTx) ∧
      IsSaddlePointOn (ballAlgPrimalSet P (consRadiusZ P W))
        (ballAlgDualSet P (dualRadiusY P gX) (dualRadiusTildeY P gTx) (consRadiusTildeZ P W gTx))
        (distSaddlePhi P W) (mkPrimalState P bx (constSharedCopies P tx) bz)
        (mkDualState P (constDistDual l y) (constDistDual l ((l : ℝ)⁻¹ • ty)) tbz) := by
  have hy_b := (norm_dualY_le_of_interior hObj hsp hbx_int hy_orth).2
  obtain ⟨htby_b, hty_b⟩ := norm_scaled_dualTildeY_le_of_interior hObj hsp htx_int hty_orth
  obtain ⟨bz, tbz, hsp_d, hbz_b, htbz_b⟩ :=
    exists_distSaddlePoint_consRadius_of_centralSaddlePoint hW hObj hsp hty_b
  obtain ⟨hu, hv, hsaddle⟩ := isDistSaddlePoint_to_ballAlgSaddleSet hsp_d hbz_b hy_b htby_b htbz_b
  exact ⟨bz, tbz, hsp_d, hbz_b, hy_b, htby_b, htbz_b, hu, hv, hsaddle⟩

/-- **Source-discrepancy counterexample (`section6_omitted_gradTx_counterexample`,
`main.tex:569, 574, 585`)**: on a connected two-agent smooth convex problem
(`l = 2`, `X̃ = [-1, 1]²`, shared equality `x̃₀ = 0`, `f⁰(x, x̃) = 10 x̃₁`,
`f¹(x, x̃) = -10 x̃₁`) with strictly interior centralized saddle point `(0, 0, 0, 0)` and
strictly positive `((sharedConMatrix P)ᵀ).minPosSingularValue > 0` and `W.lambdaMinPos > 0`,
`boundGradTxLit P gTx = 0` and the un-repaired consensus radius vanishes, causing every
ball-constrained saddle point to have value `≤ -20 < 0` and fail feasibility and
`IsDistSaddlePoint`, whereas `consRadiusTildeZ P W gTx` contains a genuine `IsDistSaddlePoint`. -/
theorem section6_omitted_gradTx_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ) (P : DistributedProgram 2)
      (gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k)))
      (gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
      (L : Fin 2 → ℝ),
      G.Connected ∧ IsCommMatrix G W ∧ HasSmoothConvexObj P gX gTx L ∧
      IsCentralSaddlePoint P 0 0 0 0 ∧
      (0 : PrivateSpace P) ∈ interior (privateBoxSet P) ∧
      (0 : SharedSpace P) ∈ interior (sharedBox P) ∧
      0 < ((sharedConMatrix P)ᵀ).minPosSingularValue ∧ 0 < W.lambdaMinPos ∧
      boundGradTxLit P gTx = 0 ∧
      Real.sqrt (2 * 2) * boundGradTxLit P gTx / W.lambdaMinPos = 0 ∧
      (∃ bz tbz,
        IsDistSaddlePoint P W 0 (constSharedCopies P 0) bz 0 0 tbz ∧
        mkPrimalState P 0 (constSharedCopies P 0) bz ∈ ballAlgPrimalSet P (consRadiusZ P W) ∧
        mkDualState P 0 0 tbz ∈ ballAlgDualSet P (dualRadiusY P gX) (dualRadiusTildeY P gTx)
          (consRadiusTildeZ P W gTx)) ∧
      (∀ (R_z R_y R_ty : ℝ), 0 ≤ R_z → 0 ≤ R_y → 0 ≤ R_ty →
        ∀ (u : PrimalState P) (v : DualState P),
          u ∈ ballAlgPrimalSet P R_z →
          v ∈ ballAlgDualSet P R_y R_ty
            (Real.sqrt (2 * 2) * boundGradTxLit P gTx / W.lambdaMinPos) →
          IsSaddlePointOn (ballAlgPrimalSet P R_z)
            (ballAlgDualSet P R_y R_ty
              (Real.sqrt (2 * 2) * boundGradTxLit P gTx / W.lambdaMinPos))
            (distSaddlePhi P W) u v →
          distSaddlePhi P W u v ≤ -20 ∧
            ¬ IsDistributedFeasible P (u 0) (u 1) ∧
            ¬ IsDistSaddlePoint P W (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)) := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hG : G.Connected :=
    ⟨fun i j ↦ if h : i = j then h ▸ SimpleGraph.Reachable.refl _ else SimpleGraph.Adj.reachable h⟩
  let W : Matrix (Fin 2) (Fin 2) ℝ := G.lapMatrix ℝ
  have hW : IsCommMatrix G W := connected_lapMatrix_isCommMatrix hG
  have hW_pos : 0 < W.lambdaMinPos := hW.lambdaMinPos_pos (by omega)
  let P : DistributedProgram 2 :=
    { n := fun _ ↦ 0, nShared := 2, m := 0, h := 0, mShared := 1, hShared := 0
      f := fun k _ tx ↦ if k = 0 then 10 * tx 1 else -10 * tx 1
      A := fun _ ↦ 0, b := fun _ ↦ isEmptyElim, C := fun _ ↦ 0, d := fun _ ↦ isEmptyElim
      ATilde := Matrix.of ![![1, 0]], bTilde := ![0], CTilde := 0, dTilde := isEmptyElim
      xLo := fun _ ↦ isEmptyElim, xHi := fun _ ↦ isEmptyElim
      xTildeLo := fun _ ↦ -1, xTildeHi := fun _ ↦ 1 }
  let gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k)) :=
    fun _ _ _ ↦ 0
  let gTx : ∀ k : Fin 2, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P :=
    fun k _ _ ↦ WithLp.toLp 2 (if k = 0 then ![0, 10] else ![0, -10])
  let L : Fin 2 → ℝ := fun _ ↦ 0
  have hObj : HasSmoothConvexObj P gX gTx L := by
    refine ⟨fun _ ↦ le_rfl, fun k ↦ ⟨fun _ h₁ _ h₂ _ _ ha hb hab ↦ ⟨convex_privateBox P k h₁.1
        h₂.1 ha hb hab, convex_sharedBox P h₁.2 h₂.2 ha hb hab⟩, ?_⟩, fun k x tx ↦ ?_,
      fun k x₁ tx₁ x₂ tx₂ _ _ _ _ ↦ ?_⟩
    · intro z₁ _ z₂ _ a b _ _ _
      let c : ℝ := if k = 0 then 10 else -10
      have hf (z : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P)) :
          P.f k z.fst z.snd = c * z.snd 1 := by by_cases hk : k = 0 <;> simp [P, c, hk]
      change P.f k (a • z₁ + b • z₂).fst (a • z₁ + b • z₂).snd ≤
        a * P.f k z₁.fst z₁.snd + b * P.f k z₂.fst z₂.snd
      rw [hf, hf, hf, show (a • z₁ + b • z₂).snd 1 = a * z₁.snd 1 + b * z₂.snd 1 from rfl]
      linarith
    · refine hasGradientAt_of_affine_diff fun z ↦ ?_
      rw [show z - WithLp.toLp 2 (x, tx) = WithLp.toLp 2 (z.fst - x, z.snd - tx) from rfl,
        WithLp.prod_inner_apply]
      change P.f k z.fst z.snd - P.f k x tx = ⟪gX k x tx, z.fst - x⟫_ℝ + ⟪gTx k x tx, z.snd - tx⟫_ℝ
      simp only [gX, inner_zero_left, zero_add, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      fin_cases k <;> simp [P, gTx] <;> ring
    · have h0 : WithLp.toLp 2 (gX k x₁ tx₁ - gX k x₂ tx₂, gTx k x₁ tx₁ - gTx k x₂ tx₂) = 0 := by
        simp [gX, gTx]
      rw [h0, norm_zero, zero_mul]
  have hbx_univ : privateBoxSet P = Set.univ := Set.eq_univ_of_forall fun _ _ i ↦ isEmptyElim i
  have hbx_int : (0 : PrivateSpace P) ∈ interior (privateBoxSet P) := by
    rw [hbx_univ, interior_univ]; trivial
  have htx_int : (0 : SharedSpace P) ∈ interior (sharedBox P) := by
    rw [mem_interior]
    refine ⟨Metric.ball 0 (1 / 2), fun tx htx i ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_zero_right] at htx
    have hi : |tx i| ≤ ‖tx‖ := by simpa only [Real.norm_eq_abs] using norm_apply_le_of_piLp tx i
    have hlt := abs_lt.mp (hi.trans_lt htx)
    exact ⟨by change (-1 : ℝ) ≤ tx i; linarith, by change tx i ≤ (1 : ℝ); linarith⟩
  have hprimal_zero (bx' : PrivateSpace P) (tx' : SharedSpace P) : primalObj P bx' tx' = 0 := by
    simp [primalObj_def, Fin.sum_univ_two, P]
  have hsres_eval (tx' : SharedSpace P) (i : Fin P.mShared) :
      sharedEqResidual P tx' i = tx' 0 := by
    fin_cases i; simp [sharedEqResidual_def, dotProduct, Fin.sum_univ_two, P]
  have hsp_c : IsCentralSaddlePoint P 0 0 0 0 := by
    refine ⟨⟨by simp [hbx_univ], fun _ ↦ ⟨by change (-1 : ℝ) ≤ 0; norm_num,
        by change (0 : ℝ) ≤ 1; norm_num⟩⟩, ⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j⟩,
      fun ⟨bx', tx'⟩ _ ⟨y', ty'⟩ _ ↦ ?_⟩
    have hc0 : coupledResidual P 0 = 0 := Subsingleton.elim _ _
    have hs0 : sharedResidual P 0 = 0 := by
      ext r; rcases r with i | j; · simp [sharedResidual_inl, hsres_eval]
      · exact isEmptyElim j
    simp [centralLagrangian_def, hprimal_zero, hc0, hs0]
  have hσ_pos : 0 < ((sharedConMatrix P)ᵀ).minPosSingularValue := by
    let M := (sharedConMatrix P)ᵀ
    have hMv0 (w : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) :
        (M.toEuclideanLin w) 0 = w (Sum.inl 0) := by
      change (∑ s : Fin P.mShared ⊕ Fin P.hShared, M 0 s * w s) = w (Sum.inl 0)
      rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
      exact one_mul _
    have hM_ne : M.toEuclideanLin.toContinuousLinearMap ≠ 0 := fun h0 ↦ by
      let e₀ : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared) :=
        WithLp.toLp 2 (Sum.elim ![1] isEmptyElim)
      have hev : (M.toEuclideanLin e₀) 0 = 0 := by
        simpa using congr_fun (congrArg WithLp.ofLp (ContinuousLinearMap.ext_iff.mp h0 e₀)) 0
      rw [hMv0] at hev; exact one_ne_zero hev
    obtain ⟨v, -, hv_norm, hv_app⟩ :=
      M.toEuclideanLin.toContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq
        hM_ne
    rw [← Matrix.minPosSingularValue_eq_smallestNonzeroSingularValue] at hv_app
    change ‖M.toEuclideanLin v‖ = M.minPosSingularValue at hv_app
    have hv_ne : v (Sum.inl 0) ≠ 0 := fun hz ↦ by
      have hv0 : v = 0 := by
        ext r; rcases r with i | j; · (fin_cases i; exact hz)
        · exact isEmptyElim j
      rw [hv0, norm_zero] at hv_norm; norm_num at hv_norm
    rw [← hv_app]
    exact norm_pos_iff.mpr fun h0 ↦
      hv_ne (by simpa [hMv0 v] using congr_fun (congrArg WithLp.ofLp h0) 0)
  have hmax_zero : maxGradNormTx P gTx = 0 := by
    refine le_antisymm ?_ (maxGradNormTx_nonneg P gTx)
    rw [maxGradNormTx_def]; refine csSup_le ⟨_, ⟨(0, 0), hsp_c.1, rfl⟩⟩ ?_
    rintro _ ⟨⟨bx, tx⟩, -, rfl⟩; dsimp only
    have hsum0 : (∑ k : Fin 2, gTx k (bx k) tx) = 0 := by
      ext i; rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two]; fin_cases i <;> simp [gTx]
    rw [hsum0, norm_zero]
  have hlit_zero : boundGradTxLit P gTx = 0 := by rw [boundGradTxLit_def, hmax_zero, mul_zero]
  have hRlit_zero : Real.sqrt (2 * 2) * boundGradTxLit P gTx / W.lambdaMinPos = 0 := by
    rw [hlit_zero, mul_zero, zero_div]
  have hex_repaired : ∃ bz tbz,
      IsDistSaddlePoint P W 0 (constSharedCopies P 0) bz 0 0 tbz ∧
      mkPrimalState P 0 (constSharedCopies P 0) bz ∈ ballAlgPrimalSet P (consRadiusZ P W) ∧
      mkDualState P 0 0 tbz ∈ ballAlgDualSet P (dualRadiusY P gX) (dualRadiusTildeY P gTx)
        (consRadiusTildeZ P W gTx) := by
    obtain ⟨bz, tbz, hsp_d, -, -, -, -, hu, hv, -⟩ :=
      exists_ballAlg_distSaddlePoint_of_interior hW hObj hsp_c hbx_int htx_int
        (Submodule.zero_mem _) (Submodule.zero_mem _)
    have hc1 : constDistDual 2 (0 : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)) = 0 := by ext k r; rfl
    have hc2 : constDistDual 2
        (((2 : ℕ) : ℝ)⁻¹ • (0 : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared))) = 0 := by
      ext k r; simp
    rw [hc1, hc2] at hsp_d hv; exact ⟨bz, tbz, hsp_d, hu, hv⟩
  refine ⟨G, W, P, gX, gTx, L, hG, hW, hObj, hsp_c, hbx_int, htx_int, hσ_pos, hW_pos,
    hlit_zero, hRlit_zero, hex_repaired, ?_⟩
  intro R_z R_y R_ty hRz hRy hRty u v hu hv hsaddle
  rw [hRlit_zero] at hv hsaddle
  have hv2_zero : v 2 = 0 := norm_le_zero_iff.mp (mem_ballAlgDualSet_iff.mp hv).2.2.2.2
  let tbxTest : SharedCopies P := WithLp.toLp 2 ![WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![0, 1]]
  let uTest : PrimalState P := mkPrimalState P 0 tbxTest 0
  have huTest : uTest ∈ ballAlgPrimalSet P R_z := by
    rw [mem_ballAlgPrimalSet_iff]
    refine ⟨by simp [uTest, hbx_univ], fun k i ↦ ?_, by simpa [uTest] using hRz⟩
    fin_cases k <;> fin_cases i <;> simp [uTest, tbxTest, P]
  have hval_test : distSaddlePhi P W uTest v = -20 := by
    have hlr0 (k : Fin 2) : localResidual P k 0 = 0 := Subsingleton.elim _ _
    have hsr_test (k : Fin 2) : sharedResidual P (tbxTest k) = 0 := by
      ext r; rcases r with i | j
      · rw [sharedResidual_inl, hsres_eval]; fin_cases k <;> simp [tbxTest]
      · exact isEmptyElim j
    rw [distSaddlePhi_def]
    simp only [uTest, mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two, PiLp.zero_apply,
      distLagrangian_def, hlr0, hsr_test, hv2_zero, inner_zero_left, inner_zero_right, add_zero,
      Fin.sum_univ_two]
    simp [tbxTest, P]; norm_num
  have hval_le : distSaddlePhi P W u v ≤ -20 := (hsaddle uTest huTest v hv).trans_eq hval_test
  have hnot_feas : ¬ IsDistributedFeasible P (u 0) (u 1) := fun hfeas ↦ by
    obtain ⟨hconst, -⟩ :=
      (isDistributedFeasible_iff_const_isCentralizedFeasible P (u 0) (u 1)).mp hfeas
    have hv0_mem : (0 : DualState P) ∈ ballAlgDualSet P R_y R_ty 0 :=
      mem_ballAlgDualSet_iff.mpr ⟨fun _ j ↦ isEmptyElim j, by simpa using hRy,
        fun _ j ↦ isEmptyElim j, by simpa using hRty, by simp⟩
    have h0 := hsaddle u hu 0 hv0_mem
    rw [distSaddlePhi_zero_dual, hconst, distPrimalObj_constSharedCopies, hprimal_zero] at h0
    linarith
  have hnot_sp : ¬ IsDistSaddlePoint P W (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) := fun hsp_d ↦ by
    obtain ⟨hc, -, hsp_cent⟩ := distSaddlePoint_to_centralSaddlePoint hW hsp_d
    exact hnot_feas ((isDistributedFeasible_iff_const_isCentralizedFeasible P (u 0) (u 1)).mpr
      ⟨hc, (centralSaddlePoint_to_isCentralizedOpt hsp_cent).1⟩)
  exact ⟨hval_le, hnot_feas, hnot_sp⟩

end ConsensusRadiiAndLemma2

/-! ### 3. Section 6.3: Block Smoothness Constants `L_{xx}`, `L_{xy}`, `L_{yx}`, `L_{yy}` -/

section SmoothnessConstants

/-- Primal-primal smoothness constant `L_{xx} = max_k L_k` (`main.tex:615`). -/
noncomputable def smoothLxx {l : ℕ} (L : Fin l → ℝ) : ℝ := sSup (Set.range L)
theorem smoothLxx_def {l : ℕ} (L : Fin l → ℝ) : smoothLxx L = sSup (Set.range L) := by rfl
theorem smoothLxx_nonneg {l : ℕ} {L : Fin l → ℝ} (hL : ∀ k, 0 ≤ L k) : 0 ≤ smoothLxx L :=
  Real.sSup_nonneg <| by rintro _ ⟨k, rfl⟩; exact hL k
theorem le_smoothLxx {l : ℕ} (L : Fin l → ℝ) (k : Fin l) : L k ≤ smoothLxx L :=
  le_csSup (Set.finite_range L).bddAbove ⟨k, rfl⟩

/-- Primal-dual / dual-primal smoothness constant
`L_{xy} = L_{yx} = max(max_k σ_max((A^{k⊤}, C^{k⊤})), σ_max((Ãᵀ, C̃ᵀ)))` (`main.tex:660-662`). -/
noncomputable def smoothLxy {l : ℕ} (P : DistributedProgram l) : ℝ :=
  max (sSup (Set.range fun k : Fin l ↦ ‖(localConMatrix P k)ᵀ‖)) ‖(sharedConMatrix P)ᵀ‖
theorem smoothLxy_def {l : ℕ} (P : DistributedProgram l) : smoothLxy P =
    max (sSup (Set.range fun k : Fin l ↦ ‖(localConMatrix P k)ᵀ‖)) ‖(sharedConMatrix P)ᵀ‖ := by rfl
theorem smoothLxy_nonneg {l : ℕ} (P : DistributedProgram l) : 0 ≤ smoothLxy P :=
  le_max_of_le_right (norm_nonneg _)

theorem norm_localConMatrix_transpose_le_smoothLxy {l : ℕ} (P : DistributedProgram l) (k : Fin l) :
    ‖(localConMatrix P k)ᵀ‖ ≤ smoothLxy P :=
  (le_csSup (Set.finite_range (fun j : Fin l ↦ ‖(localConMatrix P j)ᵀ‖)).bddAbove
    ⟨k, rfl⟩).trans (le_max_left _ _)

theorem norm_sharedConMatrix_transpose_le_smoothLxy {l : ℕ} (P : DistributedProgram l) :
    ‖(sharedConMatrix P)ᵀ‖ ≤ smoothLxy P := le_max_right _ _

theorem norm_localConMatrix_le_smoothLxy {l : ℕ} (P : DistributedProgram l) (k : Fin l) :
    ‖localConMatrix P k‖ ≤ smoothLxy P := by
  classical rw [← l2_opNorm_transpose]; exact norm_localConMatrix_transpose_le_smoothLxy P k

theorem norm_sharedConMatrix_le_smoothLxy {l : ℕ} (P : DistributedProgram l) :
    ‖sharedConMatrix P‖ ≤ smoothLxy P := by
  classical rw [← l2_opNorm_transpose]; exact norm_sharedConMatrix_transpose_le_smoothLxy P

/-- Symmetry `L_{xy} = L_{yx}` (`main.tex:660-662`). -/
theorem smoothLxy_eq_max_opNorm {l : ℕ} (P : DistributedProgram l) : smoothLxy P =
    max (sSup (Set.range fun k : Fin l ↦ ‖localConMatrix P k‖)) ‖sharedConMatrix P‖ := by
  classical
  have hfun : (fun k : Fin l ↦ ‖(localConMatrix P k)ᵀ‖) = fun k ↦ ‖localConMatrix P k‖ :=
    funext fun k ↦ l2_opNorm_transpose (localConMatrix P k)
  rw [smoothLxy_def, l2_opNorm_transpose, hfun]

/-- Dual-dual smoothness constant `L_{yy} = 0` (`main.tex:682`). -/
def smoothLyy : ℝ := 0
theorem smoothLyy_def : smoothLyy = 0 := by rfl

/-- Squared-norm Lipschitz bound for stacked primal objective gradients (`main.tex:595-616`). -/
theorem norm_sq_primalObjGrad_sub_le {l : ℕ} {P : DistributedProgram l} {L : Fin l → ℝ}
    {gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L)
    {bx₁ bx₂ : PrivateSpace P} {tbx₁ tbx₂ : SharedCopies P}
    (hbx₁ : bx₁ ∈ privateBoxSet P) (hbx₂ : bx₂ ∈ privateBoxSet P)
    (htbx₁ : tbx₁ ∈ sharedCopiesBox P) (htbx₂ : tbx₂ ∈ sharedCopiesBox P) :
    ‖WithLp.toLp 2 (fun k ↦ gX k (bx₁ k) (tbx₁ k) - gX k (bx₂ k) (tbx₂ k))‖ ^ 2 +
      ‖WithLp.toLp 2 (fun k ↦ gTx k (bx₁ k) (tbx₁ k) - gTx k (bx₂ k) (tbx₂ k))‖ ^ 2 ≤
      smoothLxx L ^ 2 * (‖bx₁ - bx₂‖ ^ 2 + ‖tbx₁ - tbx₂‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 _), PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 _),
    ← Finset.sum_add_distrib, PiLp.norm_sq_eq_of_L2 _ (bx₁ - bx₂),
    PiLp.norm_sq_eq_of_L2 _ (tbx₁ - tbx₂), ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (hObj.grad_lipschitz k (bx₁ k) (tbx₁ k) (bx₂ k) (tbx₂ k)
      (hbx₁ k) (htbx₁ k) (hbx₂ k) (htbx₂ k)) 2
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hObj.nonneg_L k) (le_smoothLxx L k) 2) (by positivity))

/-- Squared-norm Lipschitz bound for stacked constraint adjoints (`main.tex:620-640, 660-662`). -/
theorem norm_sq_adjoint_sub_le {l : ℕ} (P : DistributedProgram l)
    (by₁ by₂ : DistDualSpace l P.m P.h) (tby₁ tby₂ : DistDualSpace l P.mShared P.hShared) :
    ‖WithLp.toLp 2 (fun k ↦ localAdjoint P k (by₁ k - by₂ k))‖ ^ 2 +
      ‖WithLp.toLp 2 (fun k ↦ sharedAdjoint P (tby₁ k - tby₂ k))‖ ^ 2 ≤
      smoothLxy P ^ 2 * (‖by₁ - by₂‖ ^ 2 + ‖tby₁ - tby₂‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 _), PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 _),
    ← Finset.sum_add_distrib, PiLp.norm_sq_eq_of_L2 _ (by₁ - by₂),
    PiLp.norm_sq_eq_of_L2 _ (tby₁ - tby₂), ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) ((norm_localAdjoint_le P k (by₁ k - by₂ k)).trans
    (mul_le_mul_of_nonneg_right (norm_localConMatrix_transpose_le_smoothLxy P k) (norm_nonneg _))) 2
  have hsq2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sharedAdjoint_le P (tby₁ k - tby₂ k)).trans
    (mul_le_mul_of_nonneg_right (norm_sharedConMatrix_transpose_le_smoothLxy P) (norm_nonneg _))) 2
  rw [mul_pow] at hsq1 hsq2
  simp only [PiLp.sub_apply] at *; linarith

/-- Squared-norm Lipschitz bound for stacked constraint residuals (`main.tex:642-662`). -/
theorem norm_sq_residual_sub_le {l : ℕ} (P : DistributedProgram l)
    (bx₁ bx₂ : PrivateSpace P) (tbx₁ tbx₂ : SharedCopies P) :
    ‖WithLp.toLp 2 (fun k ↦ localResidual P k (bx₁ k) - localResidual P k (bx₂ k))‖ ^ 2 +
      ‖WithLp.toLp 2 (fun k ↦ sharedResidual P (tbx₁ k) - sharedResidual P (tbx₂ k))‖ ^ 2 ≤
      smoothLxy P ^ 2 * (‖bx₁ - bx₂‖ ^ 2 + ‖tbx₁ - tbx₂‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 _), PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 _),
    ← Finset.sum_add_distrib, PiLp.norm_sq_eq_of_L2 _ (bx₁ - bx₂),
    PiLp.norm_sq_eq_of_L2 _ (tbx₁ - tbx₂), ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 : ‖localResidual P k (bx₁ k) - localResidual P k (bx₂ k)‖ ≤
      smoothLxy P * ‖(bx₁ - bx₂) k‖ := by
    rw [localResidual_eq_toEuclideanLin_sub, localResidual_eq_toEuclideanLin_sub,
      sub_sub_sub_cancel_right, ← map_sub]
    exact ((localConMatrix P k).l2_opNorm_mulVec (bx₁ k - bx₂ k)).trans
      (mul_le_mul_of_nonneg_right (norm_localConMatrix_le_smoothLxy P k) (norm_nonneg _))
  have h2 : ‖sharedResidual P (tbx₁ k) - sharedResidual P (tbx₂ k)‖ ≤
      smoothLxy P * ‖(tbx₁ - tbx₂) k‖ := by
    rw [sharedResidual_eq_toEuclideanLin_sub, sharedResidual_eq_toEuclideanLin_sub,
      sub_sub_sub_cancel_right, ← map_sub]
    exact ((sharedConMatrix P).l2_opNorm_mulVec (tbx₁ k - tbx₂ k)).trans
      (mul_le_mul_of_nonneg_right (norm_sharedConMatrix_le_smoothLxy P) (norm_nonneg _))
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow] at hsq1 hsq2
  simp only [PiLp.sub_apply] at *; linarith

/-- Primal gradient `∇_{\bar x} G` of `sepSaddleObj` (`main.tex:536-537, 591-640`). -/
noncomputable def sepSaddleGradPrimal {l : ℕ} (P : DistributedProgram l)
    (gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (ubx : WithLp 2 (PrivateSpace P × SharedCopies P))
    (uby : WithLp 2 (DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared)) :
    WithLp 2 (PrivateSpace P × SharedCopies P) :=
  WithLp.toLp 2
    (WithLp.toLp 2 (fun k ↦ gX k (ubx.fst k) (ubx.snd k) + localAdjoint P k (uby.fst k)),
     WithLp.toLp 2 (fun k ↦ gTx k (ubx.fst k) (ubx.snd k) + sharedAdjoint P (uby.snd k)))

theorem sepSaddleGradPrimal_def {l : ℕ} (P : DistributedProgram l)
    (gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (ubx : WithLp 2 (PrivateSpace P × SharedCopies P))
    (uby : WithLp 2 (DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared)) :
    sepSaddleGradPrimal P gX gTx ubx uby = WithLp.toLp 2
      (WithLp.toLp 2 (fun k ↦ gX k (ubx.fst k) (ubx.snd k) + localAdjoint P k (uby.fst k)),
       WithLp.toLp 2 (fun k ↦ gTx k (ubx.fst k) (ubx.snd k) + sharedAdjoint P (uby.snd k))) := by
  rfl

/-- Dual gradient `∇_{\bar y} G` of `sepSaddleObj` (`main.tex:538-539, 642-656`). -/
noncomputable def sepSaddleGradDual {l : ℕ} (P : DistributedProgram l)
    (ubx : WithLp 2 (PrivateSpace P × SharedCopies P)) :
    WithLp 2 (DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared) →
      WithLp 2 (DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared) :=
  Function.const _ <| WithLp.toLp 2 (WithLp.toLp 2 (fun k ↦ localResidual P k (ubx.fst k)),
    WithLp.toLp 2 (fun k ↦ sharedResidual P (ubx.snd k)))

theorem sepSaddleGradDual_def {l : ℕ} (P : DistributedProgram l)
    (ubx : WithLp 2 (PrivateSpace P × SharedCopies P))
    (uby : WithLp 2 (DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared)) :
    sepSaddleGradDual P ubx uby = WithLp.toLp 2
      (WithLp.toLp 2 (fun k ↦ localResidual P k (ubx.fst k)),
       WithLp.toLp 2 (fun k ↦ sharedResidual P (ubx.snd k))) := by rfl

/-- `sepSaddleGradPrimal` is the genuine Fréchet gradient of `sepSaddleObj` in `(bx, tbx)`. -/
theorem hasGradientAt_sepSaddleObj_primal {l : ℕ} {P : DistributedProgram l} {L : Fin l → ℝ}
    {gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L)
    (ubx : WithLp 2 (PrivateSpace P × SharedCopies P))
    (uby : WithLp 2 (DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared)) :
    HasGradientAt (fun ubx' ↦ sepSaddleObj P ubx'.fst ubx'.snd uby.fst uby.snd)
      (sepSaddleGradPrimal P gX gTx ubx uby) ubx := by
  let U := WithLp 2 (PrivateSpace P × SharedCopies P)
  let embL : U →ₗ[ℝ] PrimalState P :=
    ⟨⟨fun w ↦ mkPrimalState P w.fst w.snd 0, fun w₁ w₂ ↦ by
        ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          PiLp.add_apply, mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two, add_zero] <;>
          rfl⟩,
      fun c w ↦ by
        ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          PiLp.smul_apply, mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two, smul_zero] <;>
          rfl⟩
  let emb : U →L[ℝ] PrimalState P := ⟨embL, embL.continuous_of_finiteDimensional⟩
  let v0 : DualState P := mkDualState P uby.fst uby.snd 0
  have hphi :=
    (hasGradientAt_distSaddlePhi_primal Matrix.isSymm_zero hObj (emb ubx) v0).hasFDerivAt.comp
      ubx emb.hasFDerivAt
  have hfun : ((fun u' : PrimalState P ↦ distSaddlePhi P 0 u' v0) ∘ emb) =
      fun ubx' : U ↦ sepSaddleObj P ubx'.fst ubx'.snd uby.fst uby.snd := funext fun w ↦ by
    simp [emb, embL, v0, distSaddlePhi_def, distLagrangian_eq_sepSaddleObj_add]
  have hderiv : InnerProductSpace.toDual ℝ U (sepSaddleGradPrimal P gX gTx ubx uby) =
      (InnerProductSpace.toDual ℝ (PrimalState P)
        (distPrimalGrad P 0 gX gTx (emb ubx) v0)).comp emb := by
    ext w
    change ⟪sepSaddleGradPrimal P gX gTx ubx uby, w⟫_ℝ =
      ⟪distPrimalGrad P 0 gX gTx (emb ubx) v0, emb w⟫_ℝ
    rw [sepSaddleGradPrimal_def, WithLp.prod_inner_apply, PiLp.inner_apply _ (emb w),
      Fin.sum_univ_three]
    change ⟪WithLp.toLp 2 (fun k ↦ gX k (ubx.fst k) (ubx.snd k) + localAdjoint P k (uby.fst k)),
        w.fst⟫_ℝ + ⟪WithLp.toLp 2 (fun k ↦ gTx k (ubx.fst k) (ubx.snd k) +
          sharedAdjoint P (uby.snd k)), w.snd⟫_ℝ =
      ⟪distPrimalGrad P 0 gX gTx (emb ubx) v0 0, (emb w) 0⟫_ℝ +
        ⟪distPrimalGrad P 0 gX gTx (emb ubx) v0 1, (emb w) 1⟫_ℝ +
        ⟪distPrimalGrad P 0 gX gTx (emb ubx) v0 2, (emb w) 2⟫_ℝ
    simp [emb, embL, v0, commAction_zero]
  rw [hfun] at hphi; rw [hasGradientAt_iff_hasFDerivAt, hderiv]; exact hphi

/-- `sepSaddleGradDual` is the genuine Fréchet gradient of `sepSaddleObj` in `(by_, tby)`. -/
theorem hasGradientAt_sepSaddleObj_dual {l : ℕ} (P : DistributedProgram l)
    (ubx : WithLp 2 (PrivateSpace P × SharedCopies P))
    (uby : WithLp 2 (DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared)) :
    HasGradientAt (fun uby' ↦ sepSaddleObj P ubx.fst ubx.snd uby'.fst uby'.snd)
      (sepSaddleGradDual P ubx uby) uby :=
  hasGradientAt_of_affine_diff fun uby' ↦ by
    rw [sepSaddleGradDual_def, show uby' - uby =
        WithLp.toLp 2 (uby'.fst - uby.fst, uby'.snd - uby.snd) from rfl, WithLp.prod_inner_apply]
    change sepSaddleObj P ubx.fst ubx.snd uby'.fst uby'.snd -
        sepSaddleObj P ubx.fst ubx.snd uby.fst uby.snd =
      ⟪WithLp.toLp 2 fun k ↦ localResidual P k (ubx.fst k), uby'.fst - uby.fst⟫_ℝ +
        ⟪WithLp.toLp 2 fun k ↦ sharedResidual P (ubx.snd k), uby'.snd - uby.snd⟫_ℝ
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [sepSaddleObj_def, localSaddleTerm_def, PiLp.sub_apply, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin l, ⟪uby'.fst k, localResidual P k (ubx.fst k)⟫_ℝ -
        ∑ k : Fin l, ⟪uby.fst k, localResidual P k (ubx.fst k)⟫_ℝ =
        ∑ k : Fin l, ⟪localResidual P k (ubx.fst k), uby'.fst k - uby.fst k⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← inner_sub_left, real_inner_comm]
    have h2 : ∑ k : Fin l, ⟪uby'.snd k, sharedResidual P (ubx.snd k)⟫_ℝ -
        ∑ k : Fin l, ⟪uby.snd k, sharedResidual P (ubx.snd k)⟫_ℝ =
        ∑ k : Fin l, ⟪sharedResidual P (ubx.snd k), uby'.snd k - uby.snd k⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← inner_sub_left, real_inner_comm]
    linarith

/-- Primal-primal block Lipschitz inequality (`main.tex:536, 591-616`). -/
theorem sepSaddleGrad_lipschitz_primal_primal {l : ℕ} {P : DistributedProgram l} {L : Fin l → ℝ}
    {gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L)
    {ubx ubx' : WithLp 2 (PrivateSpace P × SharedCopies P)}
    (hubx : ubx.fst ∈ privateBoxSet P ∧ ubx.snd ∈ sharedCopiesBox P)
    (hubx' : ubx'.fst ∈ privateBoxSet P ∧ ubx'.snd ∈ sharedCopiesBox P)
    (uby : WithLp 2 (DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared)) :
    ‖sepSaddleGradPrimal P gX gTx ubx uby - sepSaddleGradPrimal P gX gTx ubx' uby‖ ≤
      smoothLxx L * ‖ubx - ubx'‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (smoothLxx_nonneg hObj.nonneg_L) (norm_nonneg _)), mul_pow]
  have hsub : sepSaddleGradPrimal P gX gTx ubx uby - sepSaddleGradPrimal P gX gTx ubx' uby =
      WithLp.toLp 2
        (WithLp.toLp 2 (fun k ↦ gX k (ubx.fst k) (ubx.snd k) - gX k (ubx'.fst k) (ubx'.snd k)),
         WithLp.toLp 2
           (fun k ↦ gTx k (ubx.fst k) (ubx.snd k) - gTx k (ubx'.fst k) (ubx'.snd k))) :=
    WithLp.ofLp_injective 2 <| Prod.ext (by ext k i; simp [sepSaddleGradPrimal_def])
      (by ext k i; simp [sepSaddleGradPrimal_def])
  rw [hsub, WithLp.prod_norm_sq_eq_of_L2,
    show ubx - ubx' = WithLp.toLp 2 (ubx.fst - ubx'.fst, ubx.snd - ubx'.snd) from rfl,
    WithLp.prod_norm_sq_eq_of_L2]
  exact norm_sq_primalObjGrad_sub_le hObj hubx.1 hubx'.1 hubx.2 hubx'.2

/-- Primal-dual block Lipschitz inequality (`main.tex:537, 620-640, 660-662`). -/
theorem sepSaddleGrad_lipschitz_primal_dual {l : ℕ} (P : DistributedProgram l)
    (gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (ubx : WithLp 2 (PrivateSpace P × SharedCopies P))
    (uby uby' : WithLp 2 (DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared)) :
    ‖sepSaddleGradPrimal P gX gTx ubx uby - sepSaddleGradPrimal P gX gTx ubx uby'‖ ≤
      smoothLxy P * ‖uby - uby'‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (smoothLxy_nonneg P) (norm_nonneg _)), mul_pow]
  have hsub : sepSaddleGradPrimal P gX gTx ubx uby - sepSaddleGradPrimal P gX gTx ubx uby' =
      WithLp.toLp 2 (WithLp.toLp 2 (fun k ↦ localAdjoint P k (uby.fst k - uby'.fst k)),
        WithLp.toLp 2 (fun k ↦ sharedAdjoint P (uby.snd k - uby'.snd k))) :=
    WithLp.ofLp_injective 2 <| Prod.ext
      (by ext k i; simp [sepSaddleGradPrimal_def, localAdjoint_sub])
      (by ext k i; simp [sepSaddleGradPrimal_def, sharedAdjoint_sub])
  rw [hsub, WithLp.prod_norm_sq_eq_of_L2,
    show uby - uby' = WithLp.toLp 2 (uby.fst - uby'.fst, uby.snd - uby'.snd) from rfl,
    WithLp.prod_norm_sq_eq_of_L2]
  exact norm_sq_adjoint_sub_le P uby.fst uby'.fst uby.snd uby'.snd

/-- Dual-primal block Lipschitz inequality (`main.tex:538, 642-662`, `L_{yx} = L_{xy}`). -/
theorem sepSaddleGrad_lipschitz_dual_primal {l : ℕ} (P : DistributedProgram l)
    (ubx ubx' : WithLp 2 (PrivateSpace P × SharedCopies P))
    (uby : WithLp 2 (DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared)) :
    ‖sepSaddleGradDual P ubx uby - sepSaddleGradDual P ubx' uby‖ ≤
      smoothLxy P * ‖ubx - ubx'‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (smoothLxy_nonneg P) (norm_nonneg _)), mul_pow]
  have hsub : sepSaddleGradDual P ubx uby - sepSaddleGradDual P ubx' uby = WithLp.toLp 2
      (WithLp.toLp 2 (fun k ↦ localResidual P k (ubx.fst k) - localResidual P k (ubx'.fst k)),
       WithLp.toLp 2 (fun k ↦ sharedResidual P (ubx.snd k) - sharedResidual P (ubx'.snd k))) :=
    WithLp.ofLp_injective 2 <| Prod.ext (by ext k r; simp [sepSaddleGradDual_def])
      (by ext k r; simp [sepSaddleGradDual_def])
  rw [hsub, WithLp.prod_norm_sq_eq_of_L2,
    show ubx - ubx' = WithLp.toLp 2 (ubx.fst - ubx'.fst, ubx.snd - ubx'.snd) from rfl,
    WithLp.prod_norm_sq_eq_of_L2]
  exact norm_sq_residual_sub_le P ubx.fst ubx'.fst ubx.snd ubx'.snd

/-- Dual-dual block Lipschitz inequality (`main.tex:539, 681-684`, `L_{yy} = 0`). -/
theorem sepSaddleGrad_lipschitz_dual_dual {l : ℕ} (P : DistributedProgram l)
    (ubx : WithLp 2 (PrivateSpace P × SharedCopies P))
    (uby uby' : WithLp 2 (DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared)) :
    ‖sepSaddleGradDual P ubx uby - sepSaddleGradDual P ubx uby'‖ ≤
      smoothLyy * ‖uby - uby'‖ := by
  rw [sepSaddleGradDual_def, sepSaddleGradDual_def, sub_self, norm_zero, smoothLyy_def, zero_mul]

end SmoothnessConstants

end Papers.arxiv_2203_16686
