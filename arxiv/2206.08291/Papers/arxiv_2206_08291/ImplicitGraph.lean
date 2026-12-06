module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youchan Kim, Pilsoo Shin, "A geometric
   result for composite materials with $C^{1,\gamma}$-boundaries", arXiv:2206.08291 (v1),
   https://arxiv.org/abs/2206.08291. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08291.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Global Implicit Graph Extension and Tangent-Frame Flattening

This module formalizes the first two coordinate-system lemmas in Section 2 of Kim and Shin
(`arXiv:2206.08291v1`):

1. **Global continuation of local implicit rotated graphs**: if a $C^1$ graph hypersurface
   $S \subset \mathbb{R}^n$ meets $B_R$, has non-vanishing rotated vertical derivative
   $O_{11} - \sum_{j=2}^n O_{j1} D_{x^j}\psi$ on $B'_{8R}$, and admits local $C^1$ rotated-graph
   charts of slope at most $\tau \in (0, 1]$, then those local charts glue uniquely into a global
   $C^1$ graph $\varphi : B'_R \to \mathbb{R}$ over $B'_R$.
2. **Tangent-frame rotated graph flattening under small gradient Hölder oscillation**: when
   $n [D_{x'}\psi]_{C^\gamma(B'_{8R})} (16 R)^\gamma \le 1 / 4$ and $S \cap B_R \neq \emptyset$,
   aligning the normal coordinate with the surface normal at the minimum-norm point
   $\bar{x} \in S \cap B_R$ produces $O \in \mathrm{SO}(n)$ and a $C^{1,\gamma}(B'_R)$ graph
   $\varphi$ with $|\varphi(0')| < R$, $D_{y'}\varphi(0') = 0'$,
   $\|D_{y'}\varphi\|_{L^\infty(B'_R)} \le 2\sqrt{n}$, and
   $[D_{y'}\varphi]_{C^\gamma(B'_R)} \le 18 n [D_{x'}\psi]_{C^\gamma(B'_{8R})} /
   \|(-1, D_{x'}\psi)\|_{L^\infty(B'_{8R})}$.

## Main declarations

* `Papers.arxiv_2206_08291.rotatedGraphVerticalDeriv`
* `Papers.arxiv_2206_08291.local_implicit_rotatedGraph`
* `Papers.arxiv_2206_08291.tangentialGrad_of_rotatedGraphResidual_eq_zero`
* `Papers.arxiv_2206_08291.exists_rotated_graph_of_implicit`,
  `Papers.arxiv_2206_08291.exists_rotated_graph_of_implicit_full`
* `Papers.arxiv_2206_08291.exists_tangentFrame_graph_of_small_holder`

## Source correspondence

* `arXiv:2206.08291v1` (Section 2):
  * Lemma 2.1: `exists_rotated_graph_of_implicit`,
    `exists_rotated_graph_of_implicit_full`.
  * Lemma 2.2: `exists_tangentFrame_graph_of_small_holder`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08291

open Metric Set Matrix Filter EuclideanGeometry
open scoped InnerProductSpace BigOperators Topology

/-! ### 1. Calculus of `rotatedGraphResidual` and Implicit-Graph Derivatives -/

section ResidualCalculus

variable {n : ℕ}

/-- Rotated vertical partial-derivative coefficient
`O_{11} - ∑_{2 ≤ j ≤ n} O_{j1} D_{x^j} ψ(x')` of `rotatedGraphResidual O ψ`. -/
def rotatedGraphVerticalDeriv (O : Matrix (Fin n) (Fin n) ℝ)
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  headCoord (frameFirstVec Oᵀ) - ⟪tailCoords (frameFirstVec Oᵀ), tangentialGrad ψ x'⟫_ℝ

theorem rotatedGraphVerticalDeriv_def (O : Matrix (Fin n) (Fin n) ℝ)
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    rotatedGraphVerticalDeriv O ψ x' =
      headCoord (frameFirstVec Oᵀ) - ⟪tailCoords (frameFirstVec Oᵀ), tangentialGrad ψ x'⟫_ℝ := by
  rfl

@[simp]
theorem rotatedGraphVerticalDeriv_of_pos (hn : 0 < n) (O : Matrix (Fin n) (Fin n) ℝ)
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    rotatedGraphVerticalDeriv O ψ x' =
      O ⟨0, hn⟩ ⟨0, hn⟩ -
        ∑ i : Fin (n - 1), O ⟨i.1 + 1, by omega⟩ ⟨0, hn⟩ * tangentialGrad ψ x' i := by
  rw [rotatedGraphVerticalDeriv_def, headCoord_apply_of_pos hn, frameFirstVec_of_pos hn,
    frameVec_apply, Matrix.transpose_apply, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tailCoords_apply, frameVec_apply, Matrix.transpose_apply]
  simp [mul_comm]

private lemma mem_graphSurface_iff {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {ρ : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ graphSurface ψ ρ ↔ tailCoords z ∈ ball 0 ρ ∧ headCoord z = ψ (tailCoords z) := by
  rw [graphSurface_def]; rfl
private lemma mem_graphSurfaceInBall_iff {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {ρ : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ graphSurfaceInBall ψ ρ ↔
      (tailCoords z ∈ ball 0 ρ ∧ headCoord z = ψ (tailCoords z)) ∧ z ∈ ball 0 ρ := by
  rw [graphSurfaceInBall_def, mem_inter_iff, mem_graphSurface_iff]
private def headCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := headCoord, map_add' := headCoord_add, map_smul' := headCoord_smul }
private def tailCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := tailCoords, map_add' := tailCoords_add, map_smul' := tailCoords_smul }
private def consFirstCLM (n : ℕ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t ↦ consCoords t 0
      map_add' := fun a b ↦ by ext i; simp [consCoords_apply]; split_ifs <;> ring
      map_smul' := fun c a ↦ by ext i; simp [consCoords_apply] }
private def consTailCLM (n : ℕ) : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y' ↦ consCoords 0 y'
      map_add' := fun a b ↦ by ext i; simp [consCoords_apply]; split_ifs <;> simp
      map_smul' := fun c a ↦ by ext i; simp [consCoords_apply] }
private def rowMulCLM (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ rowMulMat y A
      map_add' := fun x y ↦ rowMulMat_add x y A, map_smul' := fun c x ↦ rowMulMat_smul c x A }
private lemma consCoords_eq_clm (t : ℝ) (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    consCoords t y' = consFirstCLM n t + consTailCLM n y' := by
  ext i
  change consCoords t y' i = consCoords t 0 i + consCoords 0 y' i
  simp only [consCoords_apply]; split_ifs <;> simp

private lemma consCoords_add (t₁ t₂ : ℝ) (y₁' y₂' : EuclideanSpace ℝ (Fin (n - 1))) :
    consCoords (t₁ + t₂) (y₁' + y₂') = consCoords t₁ y₁' + consCoords t₂ y₂' := by
  simp only [consCoords_eq_clm, map_add]; abel

private lemma consCoords_sub (t₁ t₂ : ℝ) (y₁' y₂' : EuclideanSpace ℝ (Fin (n - 1))) :
    consCoords (t₁ - t₂) (y₁' - y₂') = consCoords t₁ y₁' - consCoords t₂ y₂' := by
  simp only [consCoords_eq_clm, map_sub]; abel

private lemma consCoords_smul (c t : ℝ) (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    consCoords (c * t) (c • y') = c • consCoords t y' := by
  ext i; simp only [consCoords_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma norm_consCoords_zero (hn : 0 < n) (w' : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖consCoords 0 w'‖ = ‖w'‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq, headCoord_consCoords hn,
    tailCoords_consCoords, zero_pow two_ne_zero, zero_add]

private lemma tailCoords_rowMulMat_mem_ball {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) {y : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hy : y ∈ ball 0 ρ) :
    tailCoords (rowMulMat y Oᵀ) ∈ ball 0 ρ := by
  have hOt : Oᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rwa [Matrix.transpose_mem_unitaryGroup_iff]
  rw [mem_ball_zero_iff] at hy ⊢
  exact (norm_tailCoords_le _).trans_lt ((norm_rowMulMat_of_mem_orthogonalGroup hOt y).trans_lt hy)

private lemma rowMulMat_firstBasisVec_transpose (hn : 0 < n) (O : Matrix (Fin n) (Fin n) ℝ) :
    rowMulMat (firstBasisVec n) Oᵀ = frameFirstVec Oᵀ := by
  ext j
  rw [firstBasisVec_of_pos hn, rowMulMat_apply, frameFirstVec_of_pos hn, frameVec_apply]
  simp [PiLp.single_apply]

private lemma consCoords_one_zero_eq_firstBasisVec (hn : 0 < n) :
    consCoords (1 : ℝ) (0 : EuclideanSpace ℝ (Fin (n - 1))) = firstBasisVec n := by
  ext j
  rw [firstBasisVec_of_pos hn, consCoords_apply, PiLp.single_apply]
  by_cases hj : j.1 = 0
  · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
    subst hj0; simp
  · simp [hj, show j ≠ ⟨0, hn⟩ from fun h ↦ hj (congrArg Fin.val h)]

private lemma consFirstCLM_apply_eq_smul (hn : 0 < n) (c : ℝ) :
    consFirstCLM n c = c • firstBasisVec n := by
  have h : consFirstCLM n c = consCoords (c * 1) (c • (0 : EuclideanSpace ℝ (Fin (n - 1)))) := by
    change consCoords c 0 = _
    rw [mul_one, smul_zero]
  rw [h, consCoords_smul, consCoords_one_zero_eq_firstBasisVec hn]

private lemma inner_consCoords_right (hn : 0 < n) (w : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin (n - 1))) :
    ⟪w, consCoords a b⟫_ℝ = headCoord w * a + ⟪tailCoords w, b⟫_ℝ := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  rw [PiLp.inner_apply, Fin.sum_univ_succ, headCoord_apply_of_pos (Nat.succ_pos m),
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [show consCoords a b 0 = a by simp, mul_comm a (w 0)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tailCoords_apply]
  have hi : consCoords a b i.succ = b i := by simp [consCoords_apply]
  have hw : w ⟨i.1 + 1, by omega⟩ = w i.succ := rfl
  rw [hi, hw]

private lemma rowMulMat_consCoords_zero_single_transpose (hn : 0 < n)
    (O : Matrix (Fin n) (Fin n) ℝ) (k : Fin (n - 1)) :
    rowMulMat (consCoords 0 (EuclideanSpace.single k 1)) Oᵀ =
      frameVec Oᵀ ⟨k.1 + 1, by omega⟩ := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  let k' : Fin m := ⟨k.1, by omega⟩
  ext j
  rw [rowMulMat_apply, frameVec_apply, Fin.sum_univ_succ]
  simp only [consCoords_apply, Fin.val_zero, ↓reduceDIte, zero_mul, Fin.val_succ,
    Nat.succ_ne_zero, Nat.add_sub_cancel, PiLp.single_apply, ite_mul, one_mul, zero_add]
  have heq : ∀ x : Fin m, (⟨x.1, by omega⟩ : Fin (m.succ - 1)) = k ↔ x = k' :=
    fun x ↦ ⟨fun h ↦ Fin.ext (congrArg Fin.val h), fun h ↦ Fin.ext (congrArg Fin.val h)⟩
  simp_rw [heq]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
  rfl

private lemma rotatedGraphResidual_fun_eq (O : Matrix (Fin n) (Fin n) ℝ)
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    rotatedGraphResidual O ψ =
      fun z ↦ headCoord (rowMulMat z Oᵀ) - ψ (tailCoords (rowMulMat z Oᵀ)) :=
  funext (rotatedGraphResidual_def O ψ)

private lemma hasFDerivAt_rotatedGraphResidual {O : Matrix (Fin n) (Fin n) ℝ}
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hψ : DifferentiableAt ℝ ψ (tailCoords (rowMulMat y Oᵀ))) :
    HasFDerivAt (rotatedGraphResidual O ψ)
      ((headCLM n).comp (rowMulCLM Oᵀ) -
        (fderiv ℝ ψ (tailCoords (rowMulMat y Oᵀ))).comp ((tailCLM n).comp (rowMulCLM Oᵀ)))
      y := by
  rw [rotatedGraphResidual_fun_eq]
  exact ((headCLM n).comp (rowMulCLM Oᵀ)).hasFDerivAt.sub
    (hψ.hasFDerivAt.comp y ((tailCLM n).comp (rowMulCLM Oᵀ)).hasFDerivAt)

private lemma contDiffOn_rotatedGraphResidual {O : Matrix (Fin n) (Fin n) ℝ}
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {ρ : ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (ball 0 ρ)) :
    ContDiffOn ℝ 1 (rotatedGraphResidual O ψ)
      {y : EuclideanSpace ℝ (Fin n) | tailCoords (rowMulMat y Oᵀ) ∈ ball 0 ρ} := by
  rw [rotatedGraphResidual_fun_eq]
  exact (((headCLM n).comp (rowMulCLM Oᵀ)).contDiff (n := 1)).contDiffOn.sub
    (hψ.comp (((tailCLM n).comp (rowMulCLM Oᵀ)).contDiff (n := 1)).contDiffOn fun _ hy ↦ hy)

private lemma hasDerivAt_rotatedGraphResidual_vertical (hn : 0 < n)
    {O : Matrix (Fin n) (Fin n) ℝ} {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {t : ℝ} {y' : EuclideanSpace ℝ (Fin (n - 1))}
    (hψ : DifferentiableAt ℝ ψ (tailCoords (rowMulMat (consCoords t y') Oᵀ))) :
    HasDerivAt (fun s : ℝ ↦ rotatedGraphResidual O ψ (consCoords s y'))
      (rotatedGraphVerticalDeriv O ψ (tailCoords (rowMulMat (consCoords t y') Oᵀ))) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ consCoords s y') (firstBasisVec n) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ consFirstCLM n s + consTailCLM n y')
        (consFirstCLM n 1) t := by
      simpa using ((consFirstCLM n).hasFDerivAt (x := t)).hasDerivAt.add_const (consTailCLM n y')
    have heq : (fun s : ℝ ↦ consCoords s y') =
        fun s : ℝ ↦ consFirstCLM n s + consTailCLM n y' := funext fun s ↦ consCoords_eq_clm s y'
    have he1 : firstBasisVec n = consFirstCLM n 1 := by
      rw [consFirstCLM_apply_eq_smul hn 1, one_smul]
    rw [heq, he1]; exact h1
  refine ((hasFDerivAt_rotatedGraphResidual hψ).comp_hasDerivAt t hline).congr_deriv ?_
  change headCoord (rowMulMat (firstBasisVec n) Oᵀ) -
      fderiv ℝ ψ (tailCoords (rowMulMat (consCoords t y') Oᵀ))
        (tailCoords (rowMulMat (firstBasisVec n) Oᵀ)) =
    rotatedGraphVerticalDeriv O ψ (tailCoords (rowMulMat (consCoords t y') Oᵀ))
  rw [rowMulMat_firstBasisVec_transpose hn, ← inner_tangentialGrad, real_inner_comm]; rfl

/-- Explicit partial-derivative formula (`\label{BBB7900}`, `\label{DDD3300}`) for any $C^1$ local
solution `φ` of `rotatedGraphResidual O ψ (consCoords (φ y') y') = 0` on an open set `U`. -/
theorem tangentialGrad_of_rotatedGraphResidual_eq_zero (hn : 0 < n)
    {O : Matrix (Fin n) (Fin n) ℝ} {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {ρ : ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (ball 0 ρ))
    {U : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hφ : DifferentiableOn ℝ φ U)
    (hres : ∀ y' ∈ U, rotatedGraphResidual O ψ (consCoords (φ y') y') = 0)
    {w' : EuclideanSpace ℝ (Fin (n - 1))} (hw' : w' ∈ U)
    (hx'_mem : tailCoords (rowMulMat (consCoords (φ w') w') Oᵀ) ∈ ball 0 ρ)
    (hvert : rotatedGraphVerticalDeriv O ψ
      (tailCoords (rowMulMat (consCoords (φ w') w') Oᵀ)) ≠ 0)
    (k : Fin (n - 1)) :
    tangentialGrad φ w' k =
      -(O ⟨0, hn⟩ ⟨k.1 + 1, by omega⟩ -
          ∑ i : Fin (n - 1),
            O ⟨i.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ *
              tangentialGrad ψ (tailCoords (rowMulMat (consCoords (φ w') w') Oᵀ)) i) /
        rotatedGraphVerticalDeriv O ψ (tailCoords (rowMulMat (consCoords (φ w') w') Oᵀ)) := by
  set y₀ := consCoords (φ w') w'
  set x' := tailCoords (rowMulMat y₀ Oᵀ)
  have hφ_at : DifferentiableAt ℝ φ w' := (hφ w' hw').differentiableAt (hU.mem_nhds hw')
  have hψ_at : DifferentiableAt ℝ ψ x' :=
    (hψ.contDiffAt (isOpen_ball.mem_nhds hx'_mem)).differentiableAt one_ne_zero
  have hlift_fderiv : HasFDerivAt (fun y' ↦ consCoords (φ y') y')
      ((consFirstCLM n).comp (fderiv ℝ φ w') + consTailCLM n) w' := by
    rw [show (fun y' ↦ consCoords (φ y') y') = fun y' ↦ consFirstCLM n (φ y') + consTailCLM n y'
      from funext fun y' ↦ consCoords_eq_clm (φ y') y']
    exact ((consFirstCLM n).hasFDerivAt.comp w' hφ_at.hasFDerivAt).add (consTailCLM n).hasFDerivAt
  have hcomp_fderiv := HasFDerivAt.comp w' (g := rotatedGraphResidual O ψ)
    (f := fun y' ↦ consCoords (φ y') y') (hasFDerivAt_rotatedGraphResidual hψ_at) hlift_fderiv
  have hzero_ev : (fun y' ↦ rotatedGraphResidual O ψ (consCoords (φ y') y')) =ᶠ[𝓝 w'] 0 := by
    filter_upwards [hU.mem_nhds hw'] with y' hy'; exact hres y' hy'
  have hzero_fderiv : HasFDerivAt (fun y' ↦ rotatedGraphResidual O ψ (consCoords (φ y') y'))
      (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) w' :=
    (hasFDerivAt_const (0 : ℝ) w').congr_of_eventuallyEq hzero_ev
  have happ := congrArg (fun L ↦ L (EuclideanSpace.single k 1)) (hcomp_fderiv.unique hzero_fderiv)
  dsimp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, zero_apply] at happ
  have hvec : consFirstCLM n (fderiv ℝ φ w' (EuclideanSpace.single k 1)) +
      consTailCLM n (EuclideanSpace.single k 1) =
        tangentialGrad φ w' k • firstBasisVec n + consCoords 0 (EuclideanSpace.single k 1) := by
    rw [tangentialGrad_apply, consFirstCLM_apply_eq_smul hn]; rfl
  change headCoord (rowMulMat (consFirstCLM n (fderiv ℝ φ w' (EuclideanSpace.single k 1)) +
        consTailCLM n (EuclideanSpace.single k 1)) Oᵀ) -
      fderiv ℝ ψ x' (tailCoords (rowMulMat
        (consFirstCLM n (fderiv ℝ φ w' (EuclideanSpace.single k 1)) +
          consTailCLM n (EuclideanSpace.single k 1)) Oᵀ)) = 0 at happ
  rw [hvec, rowMulMat_add, rowMulMat_smul, rowMulMat_firstBasisVec_transpose hn,
    rowMulMat_consCoords_zero_single_transpose hn, headCoord_add, headCoord_smul,
    tailCoords_add, tailCoords_smul, map_add, map_smul, smul_eq_mul,
    ← inner_tangentialGrad, ← inner_tangentialGrad] at happ
  have hcoeff1 : headCoord (frameFirstVec Oᵀ) -
      ⟪tangentialGrad ψ x', tailCoords (frameFirstVec Oᵀ)⟫_ℝ =
        rotatedGraphVerticalDeriv O ψ x' := by rw [real_inner_comm]; rfl
  have hcoeff2 : headCoord (frameVec Oᵀ ⟨k.1 + 1, by omega⟩) -
      ⟪tangentialGrad ψ x', tailCoords (frameVec Oᵀ ⟨k.1 + 1, by omega⟩)⟫_ℝ =
        O ⟨0, hn⟩ ⟨k.1 + 1, by omega⟩ -
          ∑ i : Fin (n - 1),
            O ⟨i.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ * tangentialGrad ψ x' i := by
    rw [headCoord_apply_of_pos hn, frameVec_apply, Matrix.transpose_apply, PiLp.inner_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tailCoords_apply, frameVec_apply, Matrix.transpose_apply]; simp
  have hlin : tangentialGrad φ w' k * rotatedGraphVerticalDeriv O ψ x' =
      -(O ⟨0, hn⟩ ⟨k.1 + 1, by omega⟩ -
        ∑ i : Fin (n - 1), O ⟨i.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ * tangentialGrad ψ x' i) := by
    rw [← hcoeff1, ← hcoeff2]
    linarith [happ]
  exact eq_div_of_mul_eq hvert hlin

end ResidualCalculus

/-! ### 2. Global Continuation of Local Implicit Graphs (`\label{AAA1000}`) -/

section GlobalImplicitExtension

private lemma consCoords_mem_ball_of_mem_Icc {n : ℕ} {a b ρ : ℝ}
    {y' : EuclideanSpace ℝ (Fin (n - 1))}
    (ha : consCoords a y' ∈ ball 0 ρ) (hb : consCoords b y' ∈ ball 0 ρ)
    {s : ℝ} (hs : s ∈ Icc a b) :
    consCoords s y' ∈ ball 0 ρ := by
  by_cases heq : a = b
  · subst heq; rwa [le_antisymm hs.2 hs.1]
  · have hlt : a < b := lt_of_le_of_ne (hs.1.trans hs.2) heq
    let θ : ℝ := (s - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hs.1) (sub_pos.mpr hlt).le
    have hθ1 : 0 ≤ 1 - θ := by
      have : θ ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hs.2 a)
      linarith
    have hcomb : (1 - θ) • consCoords a y' + θ • consCoords b y' = consCoords s y' := by
      rw [← consCoords_smul, ← consCoords_smul, ← consCoords_add, ← add_smul,
        sub_add_cancel, one_smul]
      congr 1
      have hne : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
      dsimp [θ]; field_simp [hne]; ring
    rw [← hcomb]
    exact (convex_ball 0 ρ) ha hb hθ1 hθ0 (by ring)

/-- Pointwise uniqueness across `B_{8R}` for solutions `(t, y')` of
`rotatedGraphResidual O ψ (consCoords t y') = 0` when `rotatedGraphVerticalDeriv O ψ ≠ 0` on
`B'_{8R}` (`\label{AAA3000}`). -/
private lemma eq_of_rotatedGraphResidual_eq_zero {n : ℕ} (hn : 0 < n) {R : ℝ}
    {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : ContDiffOn ℝ 1 ψ (ball 0 (8 * R)))
    (hderiv : ∀ x' ∈ ball 0 (8 * R), rotatedGraphVerticalDeriv O ψ x' ≠ 0)
    {t₁ t₂ : ℝ} {y' : EuclideanSpace ℝ (Fin (n - 1))}
    (hb₁ : consCoords t₁ y' ∈ ball 0 (8 * R)) (hb₂ : consCoords t₂ y' ∈ ball 0 (8 * R))
    (hr₁ : rotatedGraphResidual O ψ (consCoords t₁ y') = 0)
    (hr₂ : rotatedGraphResidual O ψ (consCoords t₂ y') = 0) :
    t₁ = t₂ := by
  let a := min t₁ t₂
  let b := max t₁ t₂
  have hseg : ∀ s ∈ Icc a b,
      tailCoords (rowMulMat (consCoords s y') Oᵀ) ∈ ball 0 (8 * R) := by
    intro s hs
    dsimp only [a, b] at hs
    refine tailCoords_rowMulMat_mem_ball hO ?_
    rcases le_total t₁ t₂ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hs
      exact consCoords_mem_ball_of_mem_Icc hb₁ hb₂ hs
    · rw [min_eq_right hle, max_eq_left hle] at hs
      exact consCoords_mem_ball_of_mem_Icc hb₂ hb₁ hs
  by_contra hne
  have hab : a < b := by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · simpa [a, b, min_eq_left hlt.le, max_eq_right hlt.le] using hlt
    · exact False.elim (hne rfl)
    · simpa [a, b, min_eq_right hgt.le, max_eq_left hgt.le] using hgt
  let g : ℝ → ℝ := fun s ↦ rotatedGraphResidual O ψ (consCoords s y')
  have hg_hd : ∀ s ∈ Icc a b,
      HasDerivAt g (rotatedGraphVerticalDeriv O ψ
        (tailCoords (rowMulMat (consCoords s y') Oᵀ))) s := fun s hs ↦
    hasDerivAt_rotatedGraphResidual_vertical hn
      ((hψ.contDiffAt (isOpen_ball.mem_nhds (hseg s hs))).differentiableAt one_ne_zero)
  have hg_cont : ContinuousOn g (Icc a b) :=
    fun s hs ↦ (hg_hd s hs).continuousAt.continuousWithinAt
  have hg_ab : g a = g b := by
    dsimp only [a, b, g]
    rcases min_choice t₁ t₂ with hm | hm <;> rcases max_choice t₁ t₂ with hM | hM <;>
      rw [hm, hM] <;> simp [hr₁, hr₂]
  obtain ⟨c, hcIoo, hc0⟩ := exists_deriv_eq_zero hab hg_cont hg_ab
  have hcIcc : c ∈ Icc a b := Ioo_subset_Icc_self hcIoo
  have hcd := (hg_hd c hcIcc).deriv
  rw [hc0] at hcd
  exact hderiv _ (hseg c hcIcc) hcd.symm

/-- First-exit continuation step (`\label{AAA1500}`): if an open subset `U_all ⊆ ℝⁿ⁻¹` carries a
$C^1$ solution `φ` of `rotatedGraphResidual O ψ (consCoords (φ y') y') = 0` with slope `≤ τ ≤ 1`,
meets `ball 0 R` at `q'` with `|φ q'| < R`, and satisfies `z ∈ S → (zO)' ∈ U_all`, then
`closedBall 0 R ⊆ U_all`. -/
private lemma closedBall_subset_of_glued_implicit {n : ℕ} (hn0 : 0 < n) {τ R : ℝ}
    (hR : 0 < R) (hτ1 : τ ≤ 1) {O : Matrix (Fin n) (Fin n) ℝ}
    (hOO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : ContDiffOn ℝ 1 ψ (ball 0 (8 * R)))
    {U_all : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hU_open : IsOpen U_all)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hφ_cd : ContDiffOn ℝ 1 φ U_all)
    (hφ_grad : ∀ y' ∈ U_all, ‖fderiv ℝ φ y'‖ ≤ τ)
    (hφ_res : ∀ y' ∈ U_all, rotatedGraphResidual O ψ (consCoords (φ y') y') = 0)
    (hS_to_U : ∀ z ∈ graphSurfaceInBall ψ (8 * R), tailCoords (rowMulMat z O) ∈ U_all)
    {q' : EuclideanSpace ℝ (Fin (n - 1))} (hq'_B : q' ∈ ball 0 R) (hq'_U : q' ∈ U_all)
    (habs_φ_q' : |φ q'| < R) :
    closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) R ⊆ U_all := by
  have hOt : Oᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rwa [Matrix.transpose_mem_unitaryGroup_iff]
  intro p' hp'
  by_contra hp'_nU
  let γ_ray : ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun t ↦ (1 - t) • q' + t • p'
  have hγ_cont : Continuous γ_ray :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let E : Set ℝ := Icc 0 1 ∩ γ_ray ⁻¹' U_allᶜ
  have h1E : (1 : ℝ) ∈ E := ⟨⟨zero_le_one, le_rfl⟩, by simpa [γ_ray] using hp'_nU⟩
  have hE_closed : IsClosed E := isClosed_Icc.inter (hU_open.isClosed_compl.preimage hγ_cont)
  have hE_bdd : BddBelow E := ⟨0, fun t ht ↦ ht.1.1⟩
  let t_star : ℝ := sInf E
  have ht_star_E : t_star ∈ E := hE_closed.csInf_mem ⟨1, h1E⟩ hE_bdd
  have ht_star_pos : 0 < t_star :=
    lt_of_le_of_ne ht_star_E.1.1 fun h0 ↦ (h0 ▸ ht_star_E).2 (by simpa [γ_ray] using hq'_U)
  have hbefore : ∀ t ∈ Ico 0 t_star, γ_ray t ∈ U_all := fun t ht ↦ by
    by_contra htn
    exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨ht.1, ht.2.le.trans ht_star_E.1.2⟩, htn⟩) ht.2
  let w' := γ_ray t_star
  have hw'_norm : ‖w'‖ ≤ R := by
    have hw'_cb : w' ∈ closedBall 0 R :=
      (convex_closedBall 0 R) (ball_subset_closedBall hq'_B) hp'
        (sub_nonneg.mpr ht_star_E.1.2) ht_star_E.1.1 (by ring)
    simpa [mem_closedBall_zero_iff] using hw'_cb
  let t_seq : ℕ → ℝ := fun m ↦ (1 - 1 / ((m : ℝ) + 2)) * t_star
  have ht_seq_mem : ∀ m : ℕ, t_seq m ∈ Ico 0 t_star := by
    intro m
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hfrac_lt : 1 - 1 / ((m : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    have hfrac_pos : 0 ≤ 1 - 1 / ((m : ℝ) + 2) := by
      have : 1 / ((m : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hm2.le
      linarith
    exact ⟨mul_nonneg hfrac_pos ht_star_pos.le, mul_lt_of_lt_one_left ht_star_pos hfrac_lt⟩
  have ht_seq_tendsto : Tendsto t_seq atTop (𝓝 t_star) := by
    have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto t_seq atTop (𝓝 (((1 : ℝ) - 0) * t_star)) :=
      ((tendsto_const_nhds.sub hdiv).mul_const t_star)
    simpa using h1
  let w_seq : ℕ → EuclideanSpace ℝ (Fin (n - 1)) := fun m ↦ γ_ray (t_seq m)
  have hw_seq_tendsto : Tendsto w_seq atTop (𝓝 w') := (hγ_cont.tendsto t_star).comp ht_seq_tendsto
  have hw_seq_norm : ∀ m : ℕ, ‖w_seq m‖ ≤ R := fun m ↦ by
    have ht := ht_seq_mem m
    have ht1 : t_seq m ≤ 1 := ht.2.le.trans ht_star_E.1.2
    simpa [mem_closedBall_zero_iff] using
      (convex_closedBall 0 R) (ball_subset_closedBall hq'_B) hp' (sub_nonneg.mpr ht1) ht.1 (by ring)
  have hφ_seq_bdd : ∀ m : ℕ, φ (w_seq m) ∈ Icc (-(3 * R)) (3 * R) := by
    intro m
    let seg := segment ℝ q' (w_seq m)
    have hseg_sub : seg ⊆ U_all := by
      rintro x ⟨a, b, ha, hb, hab, rfl⟩
      have hb1 : b ≤ 1 := by linarith
      have hb' : b * t_seq m < t_star :=
        (mul_le_mul_of_nonneg_right hb1 (ht_seq_mem m).1).trans_lt
          (by simpa using (ht_seq_mem m).2)
      have heq_ray : a • q' + b • w_seq m = γ_ray (b * t_seq m) := by
        dsimp [w_seq, γ_ray]; rw [show a = 1 - b by linarith]
        simp only [smul_add, smul_smul]; ext i; simp; ring
      rw [heq_ray]
      exact hbefore (b * t_seq m) ⟨mul_nonneg hb (ht_seq_mem m).1, hb'⟩
    have hdiff_seg : ∀ x ∈ seg, DifferentiableAt ℝ φ x := fun x hx ↦
      (hφ_cd.contDiffAt (hU_open.mem_nhds (hseg_sub hx))).differentiableAt one_ne_zero
    have hmvt := (convex_segment q' (w_seq m)).norm_image_sub_le_of_norm_fderiv_le
      hdiff_seg (fun x hx ↦ hφ_grad x (hseg_sub hx))
      (left_mem_segment ℝ q' (w_seq m)) (right_mem_segment ℝ q' (w_seq m))
    rw [Real.norm_eq_abs] at hmvt
    have hd_le : ‖w_seq m - q'‖ ≤ 2 * R := by
      calc
        ‖w_seq m - q'‖ ≤ ‖w_seq m‖ + ‖q'‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hw_seq_norm m) (mem_ball_zero_iff.mp hq'_B).le
        _ = 2 * R := by ring
    have habs_diff : |φ (w_seq m) - φ q'| ≤ 2 * R :=
      hmvt.trans ((mul_le_mul hτ1 hd_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    exact abs_le.mp (by linarith [abs_sub_abs_le_abs_sub (φ (w_seq m)) (φ q')])
  obtain ⟨w₁, hw₁_mem, sub, hsub_mono, hsub_tendsto⟩ := isCompact_Icc.tendsto_subseq hφ_seq_bdd
  let y_lim := consCoords w₁ w'
  have hy_lim_B : y_lim ∈ ball 0 (8 * R) := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by positivity),
      norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq, headCoord_consCoords hn0,
      tailCoords_consCoords]
    have hw₁_sq : w₁ ^ 2 ≤ (3 * R) ^ 2 := by
      rw [← sq_abs w₁]
      exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (abs_le.mpr hw₁_mem)
    have hw'_sq : ‖w'‖ ^ 2 ≤ R ^ 2 := sq_le_sq₀ (norm_nonneg _) hR.le |>.mpr hw'_norm
    nlinarith [hw₁_sq, hw'_sq, hR]
  let z_lim := rowMulMat y_lim Oᵀ
  have hz_lim_B : z_lim ∈ ball 0 (8 * R) := by
    rw [mem_ball_zero_iff] at hy_lim_B ⊢
    rwa [norm_rowMulMat_of_mem_orthogonalGroup hOt]
  have hz_lim_tail : tailCoords z_lim ∈ ball 0 (8 * R) :=
    tailCoords_rowMulMat_mem_ball hOO hy_lim_B
  have hy_sub_tendsto :
      Tendsto (fun k ↦ consCoords (φ (w_seq (sub k))) (w_seq (sub k))) atTop (𝓝 y_lim) := by
    have h1 : Tendsto (fun k ↦ consFirstCLM n (φ (w_seq (sub k)))) atTop
        (𝓝 (consFirstCLM n w₁)) :=
      ((consFirstCLM n).continuous.tendsto w₁).comp hsub_tendsto
    have h2 : Tendsto (fun k ↦ consTailCLM n (w_seq (sub k))) atTop
        (𝓝 (consTailCLM n w')) :=
      ((consTailCLM n).continuous.tendsto w').comp (hw_seq_tendsto.comp hsub_mono.tendsto_atTop)
    have h3 := h1.add h2
    dsimp only [y_lim]
    rw [consCoords_eq_clm]
    exact h3.congr fun k ↦ (consCoords_eq_clm _ _).symm
  have hres_cont : ContinuousAt (rotatedGraphResidual O ψ) y_lim :=
    (contDiffOn_rotatedGraphResidual (O := O) hψ).continuousOn.continuousAt
      ((isOpen_ball.preimage ((continuous_tailCoords n).comp
        (rowMulCLM Oᵀ).continuous)).mem_nhds hz_lim_tail)
  have hres_zero_seq : ∀ k : ℕ,
      rotatedGraphResidual O ψ (consCoords (φ (w_seq (sub k))) (w_seq (sub k))) = 0 :=
    fun k ↦ hφ_res _ (hbefore _ (ht_seq_mem (sub k)))
  have hres_lim : rotatedGraphResidual O ψ y_lim = 0 :=
    tendsto_nhds_unique (hres_cont.tendsto.comp hy_sub_tendsto)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ (hres_zero_seq k).symm)
  have hz_lim_S : z_lim ∈ graphSurfaceInBall ψ (8 * R) := by
    rw [mem_graphSurfaceInBall_iff]
    exact ⟨⟨hz_lim_tail, sub_eq_zero.mp (by rwa [rotatedGraphResidual_def] at hres_lim)⟩,
      hz_lim_B⟩
  have hw'_in_U : w' ∈ U_all := by
    have hmem := hS_to_U z_lim hz_lim_S
    rwa [rowMulMat_cancel_transpose_of_mem_orthogonalGroup hOO y_lim,
      tailCoords_consCoords] at hmem
  exact ht_star_E.2 hw'_in_U

/-- **Lemma 2.1 (`\label{AAA1000}`)**: global continuation of local rotated implicit graphs from
`S = graphSurfaceInBall ψ (8 * R)` onto the full tangential ball `ball 0 R`. -/
theorem exists_rotated_graph_of_implicit {n : ℕ} (hn : 2 ≤ n) {τ R : ℝ}
    (hτ : τ ∈ Ioc 0 1) {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (ball 0 (8 * R)))
    (hS_ne : (graphSurfaceInBall ψ (8 * R) ∩ ball 0 R).Nonempty)
    (hderiv : ∀ x' ∈ ball 0 (8 * R), rotatedGraphVerticalDeriv O ψ x' ≠ 0)
    (hlift : ∀ z ∈ graphSurfaceInBall ψ (8 * R),
      ∃ U_z : Set (EuclideanSpace ℝ (Fin (n - 1))),
        ∃ φ_z : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
          IsOpen U_z ∧
          tailCoords (rowMulMat z O) ∈ U_z ∧
          headCoord (rowMulMat z O) = φ_z (tailCoords (rowMulMat z O)) ∧
          IsC1BoundedOn φ_z U_z ∧
          gradSupNormOn φ_z U_z ≤ τ ∧
          (∀ y' ∈ U_z, rotatedGraphResidual O ψ (consCoords (φ_z y') y') = 0) ∧
          (∀ y' ∈ U_z, consCoords (φ_z y') y' ∈ ball 0 (8 * R))) :
    ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      IsC1BoundedOn φ (ball 0 R) ∧
      (∀ y' ∈ ball 0 R, rotatedGraphResidual O ψ (consCoords (φ y') y') = 0) ∧
      (∀ z ∈ graphSurfaceInBall ψ (8 * R) ∩ ball 0 R,
        headCoord (rowMulMat z O) = φ (tailCoords (rowMulMat z O))) ∧
      gradSupNormOn φ (ball 0 R) ≤ τ ∧
      (∀ y' ∈ ball 0 R, consCoords (φ y') y' ∈ ball 0 (8 * R)) := by
  classical
  have hn0 : 0 < n := by omega
  have hOO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ := hO.1
  rcases hS_ne with ⟨z_bar, hz_bar_S, hz_bar_B⟩
  have hR : 0 < R := (norm_nonneg z_bar).trans_lt (mem_ball_zero_iff.mp hz_bar_B)
  let U_loc : graphSurfaceInBall ψ (8 * R) → Set (EuclideanSpace ℝ (Fin (n - 1))) :=
    fun z ↦ (hlift z.1 z.2).choose
  let φ_loc : graphSurfaceInBall ψ (8 * R) → EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
    fun z ↦ (hlift z.1 z.2).choose_spec.choose
  have hspec : ∀ z : graphSurfaceInBall ψ (8 * R),
      IsOpen (U_loc z) ∧ tailCoords (rowMulMat z.1 O) ∈ U_loc z ∧
      headCoord (rowMulMat z.1 O) = φ_loc z (tailCoords (rowMulMat z.1 O)) ∧
      IsC1BoundedOn (φ_loc z) (U_loc z) ∧ gradSupNormOn (φ_loc z) (U_loc z) ≤ τ ∧
      (∀ y' ∈ U_loc z, rotatedGraphResidual O ψ (consCoords (φ_loc z y') y') = 0) ∧
      (∀ y' ∈ U_loc z, consCoords (φ_loc z y') y' ∈ ball 0 (8 * R)) :=
    fun z ↦ (hlift z.1 z.2).choose_spec.choose_spec
  let U_all : Set (EuclideanSpace ℝ (Fin (n - 1))) := ⋃ z, U_loc z
  have hU_open : IsOpen U_all := isOpen_iUnion fun z ↦ (hspec z).1
  let φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
    fun y' ↦ if hy' : y' ∈ U_all then φ_loc (mem_iUnion.mp hy').choose y' else 0
  have hφ_eq : ∀ (z : graphSurfaceInBall ψ (8 * R)) {y' : EuclideanSpace ℝ (Fin (n - 1))},
      y' ∈ U_loc z → φ y' = φ_loc z y' := by
    intro z y' hy'
    have hyU : y' ∈ U_all := mem_iUnion.mpr ⟨z, hy'⟩
    simp only [φ, hyU, ↓reduceDIte]
    exact eq_of_rotatedGraphResidual_eq_zero hn0 hOO hψ hderiv
      ((hspec (mem_iUnion.mp hyU).choose).2.2.2.2.2.2 y' (mem_iUnion.mp hyU).choose_spec)
      ((hspec z).2.2.2.2.2.2 y' hy')
      ((hspec (mem_iUnion.mp hyU).choose).2.2.2.2.2.1 y' (mem_iUnion.mp hyU).choose_spec)
      ((hspec z).2.2.2.2.2.1 y' hy')
  have hφ_cd_U : ContDiffOn ℝ 1 φ U_all := by
    intro y' hy'
    rcases mem_iUnion.mp hy' with ⟨z, hz⟩
    have hc1b := (isC1BoundedOn_def _ _).mp (hspec z).2.2.2.1
    have hev : φ =ᶠ[𝓝 y'] φ_loc z := by
      filter_upwards [(hspec z).1.mem_nhds hz] with w' hw'; exact hφ_eq z hw'
    exact ((hc1b.1.contDiffAt ((hspec z).1.mem_nhds hz)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hφ_grad_U : ∀ y' ∈ U_all, ‖fderiv ℝ φ y'‖ ≤ τ := by
    intro y' hy'
    rcases mem_iUnion.mp hy' with ⟨z, hz⟩
    have hc1b := (isC1BoundedOn_def _ _).mp (hspec z).2.2.2.1
    have hev : φ =ᶠ[𝓝 y'] φ_loc z := by
      filter_upwards [(hspec z).1.mem_nhds hz] with w' hw'; exact hφ_eq z hw'
    rw [hev.fderiv_eq, ← norm_tangentialGrad]
    exact (norm_tangentialGrad_le_gradSupNormOn hc1b.2 hz).trans (hspec z).2.2.2.2.1
  have hφ_res_U : ∀ y' ∈ U_all, rotatedGraphResidual O ψ (consCoords (φ y') y') = 0 := by
    intro y' hy'; rcases mem_iUnion.mp hy' with ⟨z, hz⟩
    rw [hφ_eq z hz]; exact (hspec z).2.2.2.2.2.1 y' hz
  have hφ_ball_U : ∀ y' ∈ U_all, consCoords (φ y') y' ∈ ball 0 (8 * R) := by
    intro y' hy'; rcases mem_iUnion.mp hy' with ⟨z, hz⟩
    rw [hφ_eq z hz]; exact (hspec z).2.2.2.2.2.2 y' hz
  let q' := tailCoords (rowMulMat z_bar O)
  have hq'_B : q' ∈ ball 0 R := by
    rw [mem_ball_zero_iff] at hz_bar_B ⊢
    exact (norm_tailCoords_le _).trans_lt
      ((norm_rowMulMat_of_mem_orthogonalGroup hOO z_bar).trans_lt hz_bar_B)
  have hq'_U : q' ∈ U_all := mem_iUnion.mpr ⟨⟨z_bar, hz_bar_S⟩, (hspec ⟨z_bar, hz_bar_S⟩).2.1⟩
  have habs_φ_q' : |φ q'| < R := by
    rw [hφ_eq ⟨z_bar, hz_bar_S⟩ (hspec ⟨z_bar, hz_bar_S⟩).2.1,
      ← (hspec ⟨z_bar, hz_bar_S⟩).2.2.1]
    exact (abs_headCoord_le_norm _).trans_lt
      ((norm_rowMulMat_of_mem_orthogonalGroup hOO z_bar).trans_lt (mem_ball_zero_iff.mp hz_bar_B))
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R ⊆ U_all :=
    ball_subset_closedBall.trans (closedBall_subset_of_glued_implicit hn0 hR hτ.2 hOO hψ
      hU_open hφ_cd_U hφ_grad_U hφ_res_U
      (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, (hspec ⟨z, hz⟩).2.1⟩) hq'_B hq'_U habs_φ_q')
  refine ⟨φ, (isC1BoundedOn_def _ _).mpr ⟨hφ_cd_U.mono hball_sub, ⟨τ, hτ.1.le, fun y' hy' ↦ ?_⟩⟩,
    fun y' hy' ↦ hφ_res_U y' (hball_sub hy'),
    fun z ⟨hzS, _⟩ ↦ ?_,
    gradSupNormOn_le_of_forall hτ.1.le fun y' hy' ↦ ?_,
    fun y' hy' ↦ hφ_ball_U y' (hball_sub hy')⟩
  · rw [norm_tangentialGrad]; exact hφ_grad_U y' (hball_sub hy')
  · rw [hφ_eq ⟨z, hzS⟩ (hspec ⟨z, hzS⟩).2.1]; exact (hspec ⟨z, hzS⟩).2.2.1
  · rw [norm_tangentialGrad]; exact hφ_grad_U y' (hball_sub hy')

/-- Literal `graphSurface ψ (8 * R)` / ball-chart form of Lemma 2.1 (`\label{AAA1000}`), derived
directly from `exists_rotated_graph_of_implicit`. -/
theorem exists_rotated_graph_of_implicit_full {n : ℕ} (hn : 2 ≤ n) {τ R : ℝ}
    (hτ : τ ∈ Ioc 0 1) {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (ball 0 (8 * R)))
    (hS_ne : (graphSurface ψ (8 * R) ∩ ball 0 R).Nonempty)
    (hderiv : ∀ x' ∈ ball 0 (8 * R), rotatedGraphVerticalDeriv O ψ x' ≠ 0)
    (hlift : ∀ z ∈ graphSurface ψ (8 * R),
      ∃ (c_z : EuclideanSpace ℝ (Fin (n - 1))) (ρ_z : ℝ)
        (φ_z : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
          tailCoords (rowMulMat z O) ∈ ball c_z ρ_z ∧
          headCoord (rowMulMat z O) = φ_z (tailCoords (rowMulMat z O)) ∧
          IsC1BoundedOn φ_z (ball c_z ρ_z) ∧
          gradSupNormOn φ_z (ball c_z ρ_z) ≤ τ ∧
          (∀ y' ∈ ball c_z ρ_z, rotatedGraphResidual O ψ (consCoords (φ_z y') y') = 0) ∧
          (∀ y' ∈ ball c_z ρ_z, consCoords (φ_z y') y' ∈ ball 0 (8 * R))) :
    ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      IsC1BoundedOn φ (ball 0 R) ∧
      (∀ y' ∈ ball 0 R, rotatedGraphResidual O ψ (consCoords (φ y') y') = 0) ∧
      (∀ z ∈ graphSurface ψ (8 * R) ∩ ball 0 R,
        headCoord (rowMulMat z O) = φ (tailCoords (rowMulMat z O))) ∧
      gradSupNormOn φ (ball 0 R) ≤ τ ∧
      (∀ y' ∈ ball 0 R, consCoords (φ y') y' ∈ ball 0 (8 * R)) := by
  rcases hS_ne with ⟨z₀, hz₀S, hz₀B⟩
  have hR : 0 < R := (norm_nonneg z₀).trans_lt (mem_ball_zero_iff.mp hz₀B)
  have hinter_eq : graphSurface ψ (8 * R) ∩ ball 0 R = graphSurfaceInBall ψ (8 * R) ∩ ball 0 R := by
    ext z; simp only [graphSurfaceInBall_def, mem_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, ball_subset_ball (by linarith) h2⟩, h2⟩,
      fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [hinter_eq]
  refine exists_rotated_graph_of_implicit hn hτ hO hψ ⟨z₀, ?_⟩ hderiv fun z hz ↦ ?_
  · rw [← hinter_eq]; exact ⟨hz₀S, hz₀B⟩
  · rw [graphSurfaceInBall_def] at hz
    obtain ⟨c_z, ρ_z, φ_z, h1, h2, h3, h4, h5, h6⟩ := hlift z hz.1
    exact ⟨ball c_z ρ_z, φ_z, isOpen_ball, h1, h2, h3, h4, h5, h6⟩

end GlobalImplicitExtension

/-! ### 3. Local Implicit Function Chart for `rotatedGraphResidual` -/

section LocalImplicitChart

/-- Upper-triangular continuous linear equivalence `(t, v') ↦ (c * t + L v', v')` on
`EuclideanSpace ℝ (Fin n) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin (n - 1))` when `0 < n` and `c ≠ 0`. -/
private def upperTriEquiv {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : c ≠ 0)
    (L : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin (n - 1)) :=
  ContinuousLinearEquiv.equivOfInverse
    (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).comp (headCLM n) +
        L.comp (tailCLM n)).prod (tailCLM n))
    ((consFirstCLM n).comp
        (c⁻¹ • (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1))) -
          L.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))))) +
      (consTailCLM n).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))))
    (fun v ↦ by
      change consFirstCLM n (c⁻¹ * ((headCoord v * c + L (tailCoords v)) - L (tailCoords v))) +
        consTailCLM n (tailCoords v) = v
      have hsc : c⁻¹ * ((headCoord v * c + L (tailCoords v)) - L (tailCoords v)) = headCoord v := by
        field_simp [hc]; ring
      rw [hsc, ← consCoords_eq_clm, consCoords_headCoord_tailCoords])
    (fun ⟨r, v'⟩ ↦ by
      let u := consFirstCLM n (c⁻¹ * (r - L v')) + consTailCLM n v'
      have hu : u = consCoords (c⁻¹ * (r - L v')) v' := (consCoords_eq_clm _ _).symm
      refine Prod.ext ?_ ?_
      · change headCoord u * c + L (tailCoords u) = r
        rw [hu, headCoord_consCoords hn, tailCoords_consCoords]
        field_simp [hc]; ring
      · change tailCoords u = v'
        rw [hu, tailCoords_consCoords])

/-- Local $C^1$ implicit-function chart for `rotatedGraphResidual O ψ` around `z ∈ S` when
`rotatedGraphVerticalDeriv O ψ ≠ 0` (`\label{BBB7500}`, `\label{DDD3100}`). -/
theorem local_implicit_rotatedGraph {n : ℕ} (hn : 0 < n) {R : ℝ}
    {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : ContDiffOn ℝ 1 ψ (ball 0 (8 * R)))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ graphSurfaceInBall ψ (8 * R))
    (hderiv : ∀ x' ∈ ball 0 (8 * R), rotatedGraphVerticalDeriv O ψ x' ≠ 0) :
    ∃ ρ_z > 0, ∃ φ_z : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      let U_z := ball (tailCoords (rowMulMat z O)) ρ_z
      ContDiffOn ℝ 1 φ_z U_z ∧
      headCoord (rowMulMat z O) = φ_z (tailCoords (rowMulMat z O)) ∧
      (∀ y' ∈ U_z, rotatedGraphResidual O ψ (consCoords (φ_z y') y') = 0) ∧
      (∀ y' ∈ U_z, consCoords (φ_z y') y' ∈ ball 0 (8 * R)) := by
  rw [mem_graphSurfaceInBall_iff] at hz
  let Ω : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | tailCoords (rowMulMat y Oᵀ) ∈ ball 0 (8 * R)} ∩ ball 0 (8 * R)
  have hΩ_open : IsOpen Ω :=
    (isOpen_ball.preimage ((continuous_tailCoords n).comp (rowMulCLM Oᵀ).continuous)).inter
      isOpen_ball
  let F : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin (n - 1)) :=
    fun y ↦ (rotatedGraphResidual O ψ y, tailCoords y)
  have hF_cd : ContDiffOn ℝ 1 F Ω :=
    ((contDiffOn_rotatedGraphResidual hψ).mono inter_subset_left).prodMk
      (((tailCLM n).contDiff (n := 1)).contDiffOn)
  have hF_equiv : ∀ y ∈ Ω, ∃ e' : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin (n - 1)), HasFDerivAt F (e' : _ →L[ℝ] _) y := by
    rintro y ⟨hy1, _⟩
    have hψ_at : DifferentiableAt ℝ ψ (tailCoords (rowMulMat y Oᵀ)) :=
      (hψ.contDiffAt (isOpen_ball.mem_nhds hy1)).differentiableAt one_ne_zero
    let dg := (headCLM n).comp (rowMulCLM Oᵀ) -
      (fderiv ℝ ψ (tailCoords (rowMulMat y Oᵀ))).comp ((tailCLM n).comp (rowMulCLM Oᵀ))
    have hdg : HasFDerivAt (rotatedGraphResidual O ψ) dg y :=
      hasFDerivAt_rotatedGraphResidual hψ_at
    let c := rotatedGraphVerticalDeriv O ψ (tailCoords (rowMulMat y Oᵀ))
    refine ⟨upperTriEquiv hn (hderiv _ hy1) (dg.comp (consTailCLM n)),
      (hdg.prodMk (tailCLM n).hasFDerivAt).congr_fderiv ?_⟩
    ext v
    · have hv_split : v = headCoord v • firstBasisVec n + consTailCLM n (tailCoords v) := by
        rw [← consFirstCLM_apply_eq_smul hn, ← consCoords_eq_clm, consCoords_headCoord_tailCoords]
      have hdg_e1 : dg (firstBasisVec n) = c := by
        change headCoord (rowMulMat (firstBasisVec n) Oᵀ) -
          fderiv ℝ ψ (tailCoords (rowMulMat y Oᵀ))
            (tailCoords (rowMulMat (firstBasisVec n) Oᵀ)) = c
        rw [rowMulMat_firstBasisVec_transpose hn, ← inner_tangentialGrad, real_inner_comm]
        rfl
      change dg v = headCoord v * c + dg (consTailCLM n (tailCoords v))
      conv_lhs => rw [hv_split]
      rw [map_add, map_smul, smul_eq_mul, hdg_e1]
    · rfl
  let y₀ := rowMulMat z O
  have hy₀_cancel : rowMulMat y₀ Oᵀ = z :=
    rowMulMat_transpose_cancel_of_mem_orthogonalGroup hO z
  have hy₀_Ω : y₀ ∈ Ω := by
    refine ⟨?_, ?_⟩
    · change tailCoords (rowMulMat y₀ Oᵀ) ∈ ball 0 (8 * R)
      rw [hy₀_cancel]; exact hz.1.1
    · rw [mem_ball_zero_iff, norm_rowMulMat_of_mem_orthogonalGroup hO]
      exact mem_ball_zero_iff.mp hz.2
  have hF_y₀ : F y₀ = (0, tailCoords y₀) := by
    refine Prod.ext ?_ rfl
    change rotatedGraphResidual O ψ y₀ = 0
    rw [rotatedGraphResidual_def, hy₀_cancel, hz.1.2, sub_self]
  have hcd₀ : ContDiffAt ℝ 1 F y₀ := hF_cd.contDiffAt (hΩ_open.mem_nhds hy₀_Ω)
  obtain ⟨e₀', he₀'⟩ := hF_equiv y₀ hy₀_Ω
  let oph := hcd₀.toOpenPartialHomeomorph F he₀' one_ne_zero
  have hy₀_src : y₀ ∈ oph.source := hcd₀.mem_toOpenPartialHomeomorph_source he₀' one_ne_zero
  have hpt_tgt : (0, tailCoords y₀) ∈ oph.target := by
    rw [← hF_y₀]; exact hcd₀.image_mem_toOpenPartialHomeomorph_target he₀' one_ne_zero
  have hsymm_y₀ : oph.symm (0, tailCoords y₀) = y₀ := by
    rw [← hF_y₀]; exact oph.left_inv hy₀_src
  let W_set : Set (EuclideanSpace ℝ (Fin (n - 1))) :=
    (fun y' ↦ ((0 : ℝ), y')) ⁻¹' (oph.target ∩ oph.symm ⁻¹' Ω)
  have hW_open : IsOpen W_set :=
    (oph.continuousOn_invFun.isOpen_inter_preimage oph.open_target hΩ_open).preimage
      (continuous_const.prodMk continuous_id)
  have hy₀'_W : tailCoords y₀ ∈ W_set := ⟨hpt_tgt, by rw [mem_preimage, hsymm_y₀]; exact hy₀_Ω⟩
  obtain ⟨ρ_z, hρ_z_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open (tailCoords y₀) hy₀'_W
  let φ_z : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun y' ↦ headCoord (oph.symm (0, y'))
  have hcons_symm : ∀ y' ∈ ball (tailCoords y₀) ρ_z,
      consCoords (φ_z y') y' = oph.symm (0, y') := by
    intro y' hy'
    have hright : F (oph.symm (0, y')) = (0, y') := oph.right_inv (hball_W hy').1
    have htail_eq : tailCoords (oph.symm (0, y')) = y' := congrArg Prod.snd hright
    calc
      consCoords (φ_z y') y'
          = consCoords (headCoord (oph.symm (0, y'))) (tailCoords (oph.symm (0, y'))) := by
            dsimp [φ_z]; rw [htail_eq]
      _ = oph.symm (0, y') := consCoords_headCoord_tailCoords _
  refine ⟨ρ_z, hρ_z_pos, φ_z, ?_, ?_, ?_, ?_⟩
  · intro y' hy'
    rcases hball_W hy' with ⟨htgt, hsymm_Ω⟩
    obtain ⟨ey', hey'⟩ := hF_equiv (oph.symm (0, y')) hsymm_Ω
    have hcd_at : ContDiffAt ℝ 1 F (oph.symm (0, y')) :=
      hF_cd.contDiffAt (hΩ_open.mem_nhds hsymm_Ω)
    have hsymm_cd : ContDiffAt ℝ 1 oph.symm (0, y') :=
      oph.contDiffAt_symm htgt (by simpa [oph] using hey') (by simpa [oph] using hcd_at)
    have hslice_cd : ContDiffAt ℝ 1 (fun w' : EuclideanSpace ℝ (Fin (n - 1)) ↦ ((0 : ℝ), w')) y' :=
      (contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id
    exact (((headCLM n).contDiff.contDiffAt).comp y' (hsymm_cd.comp y' hslice_cd)).contDiffWithinAt
  · change headCoord y₀ = headCoord (oph.symm (0, tailCoords y₀))
    rw [hsymm_y₀]
  · intro y' hy'
    rw [hcons_symm y' hy']
    exact congrArg Prod.fst (oph.right_inv (hball_W hy').1)
  · intro y' hy'
    rw [hcons_symm y' hy']
    exact ((hball_W hy').2).2

end LocalImplicitChart

/-! ### 4. Tangent-Frame Construction and Flattening (`\label{BBB6000}`) -/

section TangentFrameFlattening

/-- Any unit vector `v ∈ ℝⁿ` (`2 ≤ n`) extends to the first row `frameFirstVec V = v` of a matrix
`V ∈ SO(n)`. -/
theorem exists_specialOrthogonal_frameFirstVec_eq {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ∃ V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, frameFirstVec V = v := by
  have hn0 : 0 < n := by omega
  let e₁ := firstBasisVec n
  have he₁_norm : ‖e₁‖ = 1 := by dsimp [e₁]; rw [firstBasisVec_of_pos hn0]; simp
  have hex_O : ∃ M ∈ Matrix.orthogonalGroup (Fin n) ℝ, frameFirstVec M = v := by
    by_cases hve : v = e₁
    · refine ⟨1, one_mem _, ?_⟩
      rw [frameFirstVec_one hn0, hve]; dsimp [e₁]; rw [firstBasisVec_of_pos hn0]
    · let u := v - e₁
      have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hve))
      let c : ℝ := 2 / ‖u‖ ^ 2
      let M : Matrix (Fin n) (Fin n) ℝ := 1 - c • Matrix.of fun i j ↦ u i * u j
      have hsum_u : ∑ k : Fin n, u k * u k = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [sq]
      have hM_symm : Mᵀ = M := by ext i j; simp [M, Matrix.one_apply, mul_comm, eq_comm]
      have hM_orth : M ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff, hM_symm]
        ext i j; rw [Matrix.mul_apply]
        simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have hexpand : ∀ k : Fin n,
            ((1 : Matrix (Fin n) (Fin n) ℝ) i k - c * (u i * u k)) *
              ((1 : Matrix (Fin n) (Fin n) ℝ) k j - c * (u k * u j)) =
            (1 : Matrix (Fin n) (Fin n) ℝ) i k * (1 : Matrix (Fin n) (Fin n) ℝ) k j -
              c * ((1 : Matrix (Fin n) (Fin n) ℝ) i k * (u k * u j)) -
              c * (u i * u k * (1 : Matrix (Fin n) (Fin n) ℝ) k j) +
              c ^ 2 * u i * u j * (u k * u k) := fun k ↦ by ring
        simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_u]
        have hs1 : ∑ k : Fin n,
            (1 : Matrix (Fin n) (Fin n) ℝ) i k * (1 : Matrix (Fin n) (Fin n) ℝ) k j =
              (1 : Matrix (Fin n) (Fin n) ℝ) i j := by rw [← Matrix.mul_apply, one_mul]
        have hs2 : ∑ k : Fin n,
            (1 : Matrix (Fin n) (Fin n) ℝ) i k * (u k * u j) = u i * u j := by
          simp [Matrix.one_apply]
        have hs3 : ∑ k : Fin n,
            u i * u k * (1 : Matrix (Fin n) (Fin n) ℝ) k j = u i * u j := by
          simp [Matrix.one_apply]
        rw [hs1, hs2, hs3]
        have hc_id : -c * (u i * u j) - c * (u i * u j) + c ^ 2 * u i * u j * ‖u‖ ^ 2 = 0 := by
          dsimp [c]; field_simp [hu_pos.ne']; ring
        linarith
      have hu_sq_eq : ‖u‖ ^ 2 = -(2 * u ⟨0, hn0⟩) := by
        have hinner_ve : ⟪v, e₁⟫_ℝ = v ⟨0, hn0⟩ := by
          rw [PiLp.inner_apply, show e₁ = EuclideanSpace.single ⟨0, hn0⟩ 1 from
            firstBasisVec_of_pos hn0]
          simp [PiLp.single_apply]
        have hu0 : u ⟨0, hn0⟩ = v ⟨0, hn0⟩ - 1 := by simp [u, e₁, firstBasisVec_of_pos hn0]
        calc
          ‖u‖ ^ 2 = ⟪v - e₁, v - e₁⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
          _ = ‖v‖ ^ 2 - 2 * ⟪v, e₁⟫_ℝ + ‖e₁‖ ^ 2 := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm e₁ v,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
          _ = -(2 * u ⟨0, hn0⟩) := by rw [hv, he₁_norm, hinner_ve, hu0]; ring
      have hu0_ne : u ⟨0, hn0⟩ ≠ 0 := fun h0 ↦
        hu_pos.ne' (by rw [h0, mul_zero, neg_zero] at hu_sq_eq; exact hu_sq_eq)
      refine ⟨M, hM_orth, ?_⟩
      ext j
      rw [frameFirstVec_of_pos hn0, frameVec_apply]
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have hcu0 : c * u ⟨0, hn0⟩ = -1 := by dsimp [c]; rw [hu_sq_eq]; field_simp [hu0_ne]
      have h1j : (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn0⟩ j = e₁ j := by
        rw [show e₁ = EuclideanSpace.single ⟨0, hn0⟩ 1 from firstBasisVec_of_pos hn0]
        simp [Matrix.one_apply, PiLp.single_apply, eq_comm]
      have huj : u j = v j - e₁ j := rfl
      calc
        (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn0⟩ j - c * (u ⟨0, hn0⟩ * u j)
            = e₁ j - (c * u ⟨0, hn0⟩) * (v j - e₁ j) := by rw [h1j, ← huj]; ring
        _ = v j := by rw [hcu0]; ring
  obtain ⟨M, hMO, hMv⟩ := hex_O
  have hdet_sq : M.det ^ 2 = 1 := by
    have h1 : M * Mᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hMO
    simpa [Matrix.det_mul, Matrix.det_transpose, sq] using congrArg Matrix.det h1
  rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdet_neg1
  · exact ⟨M, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hMO, hdet1⟩, hMv⟩
  · let D : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal fun i : Fin n ↦ if i.1 = 1 then -1 else 1
    have hDO : D ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]; ext i j
      simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; split_ifs <;> norm_num
      · simp [hij]
    have hD_det : D.det = -1 := by
      rw [Matrix.det_diagonal]
      let i1 : Fin n := ⟨1, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1)]
      have hrest : ∀ i ∈ Finset.univ.erase i1,
          (if i.1 = 1 then (-1 : ℝ) else 1) = 1 := fun i hi ↦ by
        have h1 : i.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [h1]
      rw [Finset.prod_eq_one hrest]; simp [i1]
    refine ⟨D * M, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨Submonoid.mul_mem _ hDO hMO, by rw [Matrix.det_mul, hD_det, hdet_neg1]; norm_num⟩, ?_⟩
    rw [frameFirstVec_of_pos hn0] at hMv ⊢
    rw [← hMv]; ext j; simp [frameVec_apply, D, Matrix.diagonal_mul]

/-- Vector-quotient perturbation bound: if `0 < m`, `m ≤ |b|`, `m ≤ |d|`, and `‖b⁻¹ • a‖ ≤ K`,
then `‖b⁻¹ • a - d⁻¹ • c‖ ≤ (K * |d - b| + ‖a - c‖) / m`. -/
private lemma norm_inv_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a c : E} {b d m K : ℝ} (hm : 0 < m) (hb : m ≤ |b|) (hd : m ≤ |d|)
    (hK : ‖b⁻¹ • a‖ ≤ K) :
    ‖b⁻¹ • a - d⁻¹ • c‖ ≤ (K * |d - b| + ‖a - c‖) / m := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb; linarith
  have hd0 : d ≠ 0 := fun h ↦ by simp [h] at hd; linarith
  have hid : b⁻¹ • a - d⁻¹ • c = ((d - b) / d) • (b⁻¹ • a) + d⁻¹ • (a - c) := by
    have hsc : (d - b) / d * b⁻¹ = b⁻¹ - d⁻¹ := by field_simp [hb0, hd0]
    rw [smul_smul, hsc, sub_smul, smul_sub]; abel
  have hd_inv : |d|⁻¹ ≤ m⁻¹ := inv_anti₀ hm hd
  have hn1 : ‖((d - b) / d) • (b⁻¹ • a)‖ = |d - b| * |d|⁻¹ * ‖b⁻¹ • a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, div_eq_mul_inv]
  have hn2 : ‖d⁻¹ • (a - c)‖ = |d|⁻¹ * ‖a - c‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
  rw [hid]
  calc
    ‖((d - b) / d) • (b⁻¹ • a) + d⁻¹ • (a - c)‖
        ≤ ‖((d - b) / d) • (b⁻¹ • a)‖ + ‖d⁻¹ • (a - c)‖ := norm_add_le _ _
    _ = |d - b| * |d|⁻¹ * ‖b⁻¹ • a‖ + |d|⁻¹ * ‖a - c‖ := by rw [hn1, hn2]
    _ ≤ |d - b| * m⁻¹ * K + m⁻¹ * ‖a - c‖ := by
        have h1 : |d - b| * |d|⁻¹ * ‖b⁻¹ • a‖ ≤ |d - b| * m⁻¹ * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_inv (abs_nonneg _)) hK (norm_nonneg _)
            (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hm.le))
        have h2 : |d|⁻¹ * ‖a - c‖ ≤ m⁻¹ * ‖a - c‖ :=
          mul_le_mul_of_nonneg_right hd_inv (norm_nonneg _)
        linarith
    _ = (K * |d - b| + ‖a - c‖) / m := by ring

/-- Minimum-norm graph point `x̄ = (ψ(x̄'), x̄') ∈ S ∩ B_R` and its first-order optimality identity
`x̄' = -(ψ x̄') • tangentialGrad ψ x̄'` (`\label{BBB6500}`, `\label{BBB9000}`). -/
private lemma exists_min_norm_graph_point {n : ℕ} (hn0 : 0 < n) {R : ℝ}
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ_cd : ContDiffOn ℝ 1 ψ (ball 0 (8 * R)))
    (hS_ne : (graphSurfaceInBall ψ (8 * R) ∩ ball 0 R).Nonempty) :
    0 < R ∧ ∃ x_bar' ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ‖consCoords (ψ x_bar') x_bar'‖ < R ∧
      consCoords (ψ x_bar') x_bar' ∈ graphSurfaceInBall ψ (8 * R) ∧
      x_bar' = -(ψ x_bar') • tangentialGrad ψ x_bar' ∧
      (∀ x' ∈ ball 0 R, ‖consCoords (ψ x_bar') x_bar'‖ ≤ ‖consCoords (ψ x') x'‖) ∧
      (ψ 0 = 0 → consCoords (ψ x_bar') x_bar' = 0) := by
  rcases hS_ne with ⟨z_init, hz_init_S, hz_init_B⟩
  rw [mem_graphSurfaceInBall_iff] at hz_init_S
  have hR : 0 < R := (norm_nonneg z_init).trans_lt (mem_ball_zero_iff.mp hz_init_B)
  let r₁ := ‖z_init‖
  have hr₁_nonneg : 0 ≤ r₁ := norm_nonneg z_init
  have hr₁_lt : r₁ < R := mem_ball_zero_iff.mp hz_init_B
  let f_sq : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun x' ↦ ψ x' ^ 2 + ‖x'‖ ^ 2
  have hf_sq_eq : ∀ x', f_sq x' = ‖consCoords (ψ x') x'‖ ^ 2 := fun x' ↦ by
    rw [norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq, headCoord_consCoords hn0,
      tailCoords_consCoords]
  have hcb_sub_8R : closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) r₁ ⊆ ball 0 (8 * R) :=
    (closedBall_subset_ball hr₁_lt).trans (ball_subset_ball (by linarith))
  have hf_sq_cont : ContinuousOn f_sq (closedBall 0 r₁) :=
    ((hψ_cd.continuousOn.mono hcb_sub_8R).pow 2).add (continuousOn_id.norm.pow 2)
  have hz_init'_cb : tailCoords z_init ∈ closedBall 0 r₁ := by
    rw [mem_closedBall_zero_iff]; exact norm_tailCoords_le z_init
  obtain ⟨x_bar', hx_bar'_cb, hx_bar'_min_cb⟩ :=
    (isCompact_closedBall 0 r₁).exists_isMinOn ⟨tailCoords z_init, hz_init'_cb⟩ hf_sq_cont
  have hx_bar'_B : x_bar' ∈ ball 0 R := closedBall_subset_ball hr₁_lt hx_bar'_cb
  have hx_bar'_8R : x_bar' ∈ ball 0 (8 * R) := ball_subset_ball (by linarith) hx_bar'_B
  have hf_sq_bar_le : f_sq x_bar' ≤ r₁ ^ 2 := by
    have hz_eq : consCoords (ψ (tailCoords z_init)) (tailCoords z_init) = z_init := by
      rw [← hz_init_S.1.2, consCoords_headCoord_tailCoords]
    exact (hx_bar'_min_cb hz_init'_cb).trans_eq (by rw [hf_sq_eq, hz_eq])
  have hx_bar'_min_R : ∀ x' ∈ ball 0 R, f_sq x_bar' ≤ f_sq x' := by
    intro x' hx'
    by_cases hcb : x' ∈ closedBall 0 r₁
    · exact hx_bar'_min_cb hcb
    · rw [mem_closedBall_zero_iff, not_le] at hcb
      have hsq : r₁ ^ 2 < ‖x'‖ ^ 2 := sq_lt_sq₀ hr₁_nonneg (norm_nonneg _) |>.mpr hcb
      linarith [hf_sq_bar_le, sq_nonneg (ψ x'), show f_sq x' = ψ x' ^ 2 + ‖x'‖ ^ 2 from rfl]
  let x_bar := consCoords (ψ x_bar') x_bar'
  have hx_bar_norm_lt : ‖x_bar‖ < R :=
    ((sq_le_sq₀ (norm_nonneg _) hr₁_nonneg).mp (by rw [← hf_sq_eq]; exact hf_sq_bar_le)).trans_lt
      hr₁_lt
  have hx_bar_S : x_bar ∈ graphSurfaceInBall ψ (8 * R) := by
    rw [mem_graphSurfaceInBall_iff]
    exact ⟨⟨by simpa [x_bar] using hx_bar'_8R, by simp [x_bar, hn0]⟩,
      mem_ball_zero_iff.mpr (hx_bar_norm_lt.trans (by linarith))⟩
  have hx_bar'_crit : x_bar' = -(ψ x_bar') • tangentialGrad ψ x_bar' := by
    have hψ_diff : DifferentiableAt ℝ ψ x_bar' :=
      (hψ_cd.contDiffAt (isOpen_ball.mem_nhds hx_bar'_8R)).differentiableAt one_ne_zero
    ext i
    have hdir_min : IsLocalMin (fun t : ℝ ↦ f_sq (x_bar' + t • EuclideanSpace.single i 1)) 0 := by
      have hcont : Continuous fun t : ℝ ↦ x_bar' + t • EuclideanSpace.single i (1 : ℝ) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hopen :
          IsOpen ((fun t : ℝ ↦ x_bar' + t • EuclideanSpace.single i (1 : ℝ)) ⁻¹' ball 0 R) :=
        isOpen_ball.preimage hcont
      filter_upwards [hopen.mem_nhds (by simpa using hx_bar'_B)] with t ht
      simpa using hx_bar'_min_R _ ht
    have hline_hd : HasDerivAt (fun t : ℝ ↦ x_bar' + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
        |>.const_add x_bar'
    have hψ_sq_hd : HasDerivAt (fun t : ℝ ↦ ψ (x_bar' + t • EuclideanSpace.single i 1) ^ 2)
        (2 * ψ x_bar' * tangentialGrad ψ x_bar' i) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ψ (x_bar' + t • EuclideanSpace.single i 1))
          (tangentialGrad ψ x_bar' i) 0 := by
        rw [tangentialGrad_apply]
        have hf0 : HasFDerivAt ψ (fderiv ℝ ψ x_bar')
            (x_bar' + (0 : ℝ) • EuclideanSpace.single i 1) := by
          simpa using hψ_diff.hasFDerivAt
        exact hf0.comp_hasDerivAt 0 hline_hd
      simp only [sq]
      exact (h1.mul h1).congr_deriv (by simp; ring)
    have hnorm_eq : ∀ t : ℝ, ‖x_bar' + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 =
        ‖x_bar'‖ ^ 2 + 2 * x_bar' i * t + t ^ 2 := fun t ↦ by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (EuclideanSpace.single i 1) x_bar', real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      have h1' : ⟪EuclideanSpace.single i (1 : ℝ), x_bar'⟫_ℝ = x_bar' i := by
        simp [PiLp.inner_apply, PiLp.single_apply]
      have h2 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [h1', h2]; ring
    have hnorm_hd : HasDerivAt (fun t : ℝ ↦ ‖x_bar' + t • EuclideanSpace.single i 1‖ ^ 2)
        (2 * x_bar' i) 0 := by
      simp_rw [hnorm_eq]
      have h1 : HasDerivAt (fun t : ℝ ↦ ‖x_bar'‖ ^ 2 + 2 * x_bar' i * t) (2 * x_bar' i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x_bar' i)).const_add (‖x_bar'‖ ^ 2)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
        simp only [sq]
        exact ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).congr_deriv (by simp)
      exact (h1.add h2).congr_deriv (add_zero _)
    have hsum_hd : HasDerivAt (fun t : ℝ ↦ f_sq (x_bar' + t • EuclideanSpace.single i 1))
        (2 * ψ x_bar' * tangentialGrad ψ x_bar' i + 2 * x_bar' i) 0 :=
      hψ_sq_hd.add hnorm_hd
    have hzero := hdir_min.hasDerivAt_eq_zero hsum_hd
    simp only [PiLp.smul_apply, smul_eq_mul]; linarith
  refine ⟨hR, x_bar', hx_bar'_B, hx_bar_norm_lt, hx_bar_S, hx_bar'_crit, fun x' hx' ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [← hf_sq_eq, ← hf_sq_eq]; exact hx_bar'_min_R x' hx'), fun hψ0 ↦ ?_⟩
  have hle0 : f_sq x_bar' ≤ 0 :=
    (hx_bar'_min_R 0 (mem_ball_self hR)).trans_eq (by simp [f_sq, hψ0])
  have hsq_bar : ‖x_bar‖ ^ 2 ≤ 0 := by rw [← hf_sq_eq]; exact hle0
  exact norm_le_zero_iff.mp ((sq_le_sq₀ (norm_nonneg _) le_rfl).mp (by linarith))

/-- **Lemma 2.2 (`\label{BBB6000}`)**: if the graph `S = graphSurfaceInBall ψ (8 * R)` of a
$C^{1,\gamma}(B'_{8R})$ function `ψ` intersects `ball 0 R` and satisfies
`n * [Dψ]_{C^γ(B'_{8R})} * (16 R)^γ ≤ 1 / 4`, then there exist `O ∈ SO(n)` and a
$C^{1,\gamma}(B'_R)$ graph `φ` flattening `S` at the origin with `|φ 0| < R`, `Dφ(0') = 0'`,
`‖Dφ‖_{L^∞(B'_R)} ≤ 2 √n`, and `[Dφ]_{C^γ(B'_R)} ≤ 18 n [Dψ]_{C^γ(B'_{8R})} / ‖(-1, Dψ)‖_{L^∞}`. -/
theorem exists_tangentFrame_graph_of_small_holder {n : ℕ} (hn : 2 ≤ n) {γ R : ℝ}
    (hγ : γ ∈ Ioc 0 1) {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hψ : IsC1GammaOn γ ψ (ball 0 (8 * R)))
    (hS_ne : (graphSurfaceInBall ψ (8 * R) ∩ ball 0 R).Nonempty)
    (hsmall : (n : ℝ) * gradHolderSeminormOn γ ψ (ball 0 (8 * R)) * (16 * R) ^ γ ≤ 1 / 4) :
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        IsC1GammaOn γ φ (ball 0 R) ∧
        (∀ y' ∈ ball 0 R, rotatedGraphResidual O ψ (consCoords (φ y') y') = 0) ∧
        (∀ z ∈ graphSurfaceInBall ψ (8 * R) ∩ ball 0 R,
          headCoord (rowMulMat z O) = φ (tailCoords (rowMulMat z O))) ∧
        0 < ⟪frameFirstVec O, firstBasisVec n⟫_ℝ ∧
        (∀ y' ∈ ball 0 R, consCoords (φ y') y' ∈ ball 0 (8 * R)) ∧
        |φ 0| < R ∧
        tangentialGrad φ 0 = 0 ∧
        gradSupNormOn φ (ball 0 R) ≤ 2 * Real.sqrt n ∧
        gradHolderSeminormOn γ φ (ball 0 R) ≤
          18 * (n : ℝ) * gradHolderSeminormOn γ ψ (ball 0 (8 * R)) /
            normalGraphFactorNormOn ψ (ball 0 (8 * R)) ∧
        (ψ 0 = 0 → φ 0 = 0) ∧
        (∀ z ∈ graphSurfaceInBall ψ (8 * R) ∩ ball 0 R, |φ 0| ≤ ‖z‖) := by
  have hn0 : 0 < n := by omega
  rcases (isC1GammaOn_def _ _ _).mp hψ with ⟨hψ_cd, _, hψ_b1, hψ_bh⟩
  obtain ⟨hR, x_bar', hx_bar'_B, hx_bar_norm_lt, hx_bar_S, hx_bar'_crit, hx_bar_le,
      hx_bar_zero_of_ψ0⟩ :=
    exists_min_norm_graph_point hn0 hψ_cd hS_ne
  let x_bar := consCoords (ψ x_bar') x_bar'
  have hx_bar'_8R : x_bar' ∈ ball 0 (8 * R) := ball_subset_ball (by linarith) hx_bar'_B
  -- Step 1 & Step 2 (`\label{BBB6530}`, `\label{BBB6600}`): unit normal `v₁` and `O = Vᵀ ∈ SO(n)`.
  let s_bar : ℝ := Real.sqrt (1 + ‖tangentialGrad ψ x_bar'‖ ^ 2)
  have hs_bar_ge1 : 1 ≤ s_bar :=
    Real.sqrt_one.symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖tangentialGrad ψ x_bar'‖]))
  have hs_bar_pos : 0 < s_bar := zero_lt_one.trans_le hs_bar_ge1
  let nu_bar := consCoords 1 (-tangentialGrad ψ x_bar')
  have hnu_bar_norm : ‖nu_bar‖ = s_bar := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hs_bar_pos.le,
      norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq, headCoord_consCoords hn0,
      tailCoords_consCoords, norm_neg, Real.sq_sqrt (by positivity), one_pow]
  let v₁ := s_bar⁻¹ • nu_bar
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_bar_pos), hnu_bar_norm,
      inv_mul_cancel₀ hs_bar_pos.ne']
  obtain ⟨V, hV_SO, hV_first⟩ := exists_specialOrthogonal_frameFirstVec_eq hn hv₁_norm
  have hVO : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := hV_SO.1
  let O : Matrix (Fin n) (Fin n) ℝ := Vᵀ
  have hO_SO : O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hVO,
        by rw [Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.mp hV_SO).2]⟩
  have hOO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ := hO_SO.1
  have hO_e1_pos : 0 < ⟪frameFirstVec O, firstBasisVec n⟫_ℝ := by
    rw [PiLp.inner_apply, firstBasisVec_of_pos hn0]
    have hsum : (∑ x : Fin n,
        ⟪frameFirstVec O x,
          (EuclideanSpace.single ⟨0, hn0⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) x⟫_ℝ) =
          frameFirstVec O ⟨0, hn0⟩ := by
      simp [PiLp.single_apply]
    rw [hsum]
    have h00 : frameFirstVec O ⟨0, hn0⟩ = v₁ ⟨0, hn0⟩ := by
      rw [frameFirstVec_of_pos hn0, frameVec_apply]
      change V ⟨0, hn0⟩ ⟨0, hn0⟩ = v₁ ⟨0, hn0⟩
      rw [← frameVec_apply V ⟨0, hn0⟩ ⟨0, hn0⟩, ← frameFirstVec_of_pos hn0, hV_first]
    rw [h00]
    change 0 < s_bar⁻¹ * nu_bar ⟨0, hn0⟩
    rw [show nu_bar ⟨0, hn0⟩ = 1 by simp [nu_bar, consCoords_apply], mul_one]
    exact inv_pos.mpr hs_bar_pos
  -- Step 3 (`\label{BBB7300}`–`\label{BBB8400}`): lower bound on vertical derivative & slope.
  let H := gradHolderSeminormOn γ ψ (ball 0 (8 * R))
  let M_fac := normalGraphFactorNormOn ψ (ball 0 (8 * R))
  have hM_fac_pos : 0 < M_fac :=
    zero_lt_one.trans_le (one_le_normalGraphFactorNormOn ⟨0, mem_ball_self (by positivity)⟩ hψ_b1)
  have hosc_bar : ∀ x' ∈ ball 0 (8 * R),
      ‖tangentialGrad ψ x' - tangentialGrad ψ x_bar'‖ ≤ 1 / 4 := by
    intro x' hx'
    have hd_lt : dist x' x_bar' ≤ 16 * R := by
      calc
        dist x' x_bar' ≤ dist x' 0 + dist 0 x_bar' := dist_triangle _ _ _
        _ ≤ 8 * R + R := add_le_add (mem_ball.mp hx').le
            (by rw [dist_comm]; exact (mem_ball.mp hx_bar'_B).le)
        _ ≤ 16 * R := by linarith
    have hhld := norm_tangentialGrad_sub_le_gradHolderSeminormOn hψ_bh hx' hx_bar'_8R
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hH0 : 0 ≤ H := gradHolderSeminormOn_nonneg γ ψ (ball 0 (8 * R))
    have hprod : H * (16 * R) ^ γ ≤ 1 / 4 := by
      have : 1 * (H * (16 * R) ^ γ) ≤ (n : ℝ) * (H * (16 * R) ^ γ) :=
        mul_le_mul_of_nonneg_right hn_ge1 (mul_nonneg hH0 (Real.rpow_nonneg (by positivity) _))
      linarith [hsmall]
    exact hhld.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hd_lt hγ.1.le) hH0).trans hprod)
  have hM_fac_le_bar : M_fac ≤ Real.sqrt 2 * s_bar := by
    dsimp only [M_fac]
    rw [normalGraphFactorNormOn_def]
    refine csSup_le ((nonempty_ball.mpr (by positivity : 0 < 8 * R)).image _) ?_
    rintro _ ⟨x', hx', rfl⟩
    have htri : ‖tangentialGrad ψ x'‖ ≤ ‖tangentialGrad ψ x_bar'‖ + 1 / 4 := by
      linarith [norm_sub_norm_le (tangentialGrad ψ x') (tangentialGrad ψ x_bar'), hosc_bar x' hx']
    have hsq2 : 1 + ‖tangentialGrad ψ x'‖ ^ 2 ≤ 2 * (1 + ‖tangentialGrad ψ x_bar'‖ ^ 2) := by
      have h_le : ‖tangentialGrad ψ x'‖ ^ 2 ≤ (‖tangentialGrad ψ x_bar'‖ + 1 / 4) ^ 2 :=
        sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr htri
      nlinarith [sq_nonneg (‖tangentialGrad ψ x_bar'‖ - 1 / 4), h_le]
    rw [← Real.sqrt_sq (Real.sqrt_nonneg 2), ← Real.sqrt_mul (by positivity),
      Real.sq_sqrt (by norm_num)]
    exact Real.sqrt_le_sqrt hsq2
  have hvert_inner : ∀ x' : EuclideanSpace ℝ (Fin (n - 1)),
      rotatedGraphVerticalDeriv O ψ x' = ⟪v₁, consCoords 1 (-tangentialGrad ψ x')⟫_ℝ := by
    intro x'
    rw [inner_consCoords_right hn0, mul_one, inner_neg_right, rotatedGraphVerticalDeriv_def]
    have hOT : Oᵀ = V := Matrix.transpose_transpose V
    rw [hOT, hV_first]; ring
  have hvert_ge : ∀ x' ∈ ball 0 (8 * R),
      3 / 4 * s_bar ≤ rotatedGraphVerticalDeriv O ψ x' := by
    intro x' hx'
    rw [hvert_inner]
    have hdecomp : consCoords 1 (-tangentialGrad ψ x') =
        nu_bar + consCoords 0 (tangentialGrad ψ x_bar' - tangentialGrad ψ x') := by
      rw [← consCoords_add]; congr 1 <;> simp [sub_eq_add_neg]
    rw [hdecomp, inner_add_right]
    have h1 : ⟪v₁, nu_bar⟫_ℝ = s_bar := by
      have hnu_eq : nu_bar = s_bar • v₁ := by
        dsimp [v₁]; rw [smul_smul, mul_inv_cancel₀ hs_bar_pos.ne', one_smul]
      rw [hnu_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, hv₁_norm]; ring
    have h2 : |⟪v₁, consCoords 0 (tangentialGrad ψ x_bar' - tangentialGrad ψ x')⟫_ℝ| ≤ 1 / 4 := by
      calc
        |⟪v₁, consCoords 0 (tangentialGrad ψ x_bar' - tangentialGrad ψ x')⟫_ℝ|
            ≤ ‖v₁‖ * ‖consCoords 0 (tangentialGrad ψ x_bar' - tangentialGrad ψ x')‖ :=
              abs_real_inner_le_norm _ _
        _ = ‖tangentialGrad ψ x' - tangentialGrad ψ x_bar'‖ := by
              rw [hv₁_norm, one_mul, norm_consCoords_zero hn0, norm_sub_rev]
        _ ≤ 1 / 4 := hosc_bar x' hx'
    linarith [h1, (abs_le.mp h2).1, hs_bar_ge1]
  have hvert_ge_M : ∀ x' ∈ ball 0 (8 * R),
      M_fac / 2 ≤ rotatedGraphVerticalDeriv O ψ x' := by
    intro x' hx'
    have hle3 : Real.sqrt 2 * 2 ≤ 3 :=
      (sq_le_sq₀ (by positivity) (by norm_num)).mp
        (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    exact (by nlinarith [hM_fac_le_bar, hs_bar_pos, Real.sqrt_nonneg 2] :
      M_fac / 2 ≤ 3 / 4 * s_bar).trans (hvert_ge x' hx')
  have hvert_ne : ∀ x' ∈ ball 0 (8 * R), rotatedGraphVerticalDeriv O ψ x' ≠ 0 := fun x' hx' ↦
    (by linarith [hvert_ge x' hx', hs_bar_ge1] : 0 < rotatedGraphVerticalDeriv O ψ x').ne'
  let numVec : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) :=
    fun x' ↦ WithLp.toLp 2 fun k : Fin (n - 1) ↦
      -(O ⟨0, hn0⟩ ⟨k.1 + 1, by omega⟩ -
        ∑ i : Fin (n - 1), O ⟨i.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ * tangentialGrad ψ x' i)
  have hnumVec_inner : ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (k : Fin (n - 1)),
      numVec x' k = -⟪frameVec V ⟨k.1 + 1, by omega⟩, consCoords 1 (-tangentialGrad ψ x')⟫_ℝ := by
    intro x' k
    rw [inner_consCoords_right hn0, mul_one, inner_neg_right, headCoord_apply_of_pos hn0,
      frameVec_apply, PiLp.inner_apply]
    simp only [numVec, RCLike.inner_apply, conj_trivial]
    have htail_eq : ∑ i : Fin (n - 1),
        tangentialGrad ψ x' i * tailCoords (frameVec V ⟨k.1 + 1, by omega⟩) i =
          ∑ i : Fin (n - 1),
            O ⟨i.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ * tangentialGrad ψ x' i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tailCoords_apply, frameVec_apply]; dsimp [O]; ring
    rw [htail_eq]; dsimp [O]; ring
  have hbessel_V : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 (fun k : Fin (n - 1) ↦ ⟪frameVec V ⟨k.1 + 1, by omega⟩, u⟫_ℝ)‖ ≤ ‖u‖ := by
    intro u
    have hnorm_u : ‖u‖ = ‖toFrameCoords V 0 u‖ := by
      simpa using (norm_toFrameCoords_of_mem_orthogonalGroup hVO 0 u).symm
    rw [hnorm_u, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq, EuclideanSpace.real_norm_sq_eq]
    have hsum_eq : ∑ i : Fin (n - 1), ⟪frameVec V ⟨i.1 + 1, by omega⟩, u⟫_ℝ ^ 2 =
        ∑ i : Fin (n - 1), (tailCoords (toFrameCoords V 0 u) i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [tailCoords_toFrameCoords_apply, sub_zero, real_inner_comm]
    change ∑ i : Fin (n - 1), ⟪frameVec V ⟨i.1 + 1, by omega⟩, u⟫_ℝ ^ 2 ≤ _
    rw [hsum_eq]; linarith [sq_nonneg (headCoord (toFrameCoords V 0 u))]
  have horth_bar : ∀ k : Fin (n - 1), ⟪frameVec V ⟨k.1 + 1, by omega⟩, nu_bar⟫_ℝ = 0 := by
    intro k
    have hnu_eq : nu_bar = s_bar • frameVec V ⟨0, hn0⟩ := by
      rw [← frameFirstVec_of_pos hn0, hV_first]
      dsimp [v₁]; rw [smul_smul, mul_inv_cancel₀ hs_bar_pos.ne', one_smul]
    rw [hnu_eq, real_inner_smul_right,
      inner_frameVec_eq_zero_of_ne hVO (by intro h; injection h; omega), mul_zero]
  have hnumVec_norm_small : ∀ x' ∈ ball 0 (8 * R), ‖numVec x'‖ ≤ 1 / 4 := by
    intro x' hx'
    have hnum_diff : numVec x' = WithLp.toLp 2 fun k : Fin (n - 1) ↦
        ⟪frameVec V ⟨k.1 + 1, by omega⟩,
          consCoords 0 (tangentialGrad ψ x' - tangentialGrad ψ x_bar')⟫_ℝ := by
      ext k; rw [hnumVec_inner]
      change -⟪frameVec V ⟨k.1 + 1, by omega⟩, consCoords 1 (-tangentialGrad ψ x')⟫_ℝ = _
      have hsub : consCoords 1 (-tangentialGrad ψ x') =
          nu_bar - consCoords 0 (tangentialGrad ψ x' - tangentialGrad ψ x_bar') := by
        rw [← consCoords_sub]; congr 1 <;> simp [sub_eq_add_neg, add_comm]
      rw [hsub, inner_sub_right, horth_bar k, zero_sub, neg_neg]
    rw [hnum_diff]
    exact (hbessel_V _).trans ((norm_consCoords_zero hn0 _).trans_le (hosc_bar x' hx'))
  -- Step 4 (`\label{BBB8500}`): apply `exists_rotated_graph_of_implicit` with `τ = 1/3`.
  have hlocal_charts : ∀ z ∈ graphSurfaceInBall ψ (8 * R),
      ∃ U_z : Set (EuclideanSpace ℝ (Fin (n - 1))),
        ∃ φ_z : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
          IsOpen U_z ∧ tailCoords (rowMulMat z O) ∈ U_z ∧
          headCoord (rowMulMat z O) = φ_z (tailCoords (rowMulMat z O)) ∧
          IsC1BoundedOn φ_z U_z ∧ gradSupNormOn φ_z U_z ≤ 1 / 3 ∧
          (∀ y' ∈ U_z, rotatedGraphResidual O ψ (consCoords (φ_z y') y') = 0) ∧
          (∀ y' ∈ U_z, consCoords (φ_z y') y' ∈ ball 0 (8 * R)) := by
    intro z hz
    obtain ⟨ρ_z, hρ_z, φ_z, hφz_cd, hφz_pt, hφz_res, hφz_ball⟩ :=
      local_implicit_rotatedGraph hn0 hOO hψ_cd hz hvert_ne
    let U_z := ball (tailCoords (rowMulMat z O)) ρ_z
    have hgrad_le : ∀ w' ∈ U_z, ‖tangentialGrad φ_z w'‖ ≤ 1 / 3 := by
      intro w' hw'
      let x' := tailCoords (rowMulMat (consCoords (φ_z w') w') Oᵀ)
      have hx'_mem : x' ∈ ball 0 (8 * R) := tailCoords_rowMulMat_mem_ball hOO (hφz_ball w' hw')
      have hgrad_eq : tangentialGrad φ_z w' =
          (rotatedGraphVerticalDeriv O ψ x')⁻¹ • numVec x' := by
        ext k
        rw [tangentialGrad_of_rotatedGraphResidual_eq_zero hn0 hψ_cd isOpen_ball
          (hφz_cd.differentiableOn one_ne_zero) hφz_res hw' hx'_mem (hvert_ne x' hx'_mem) k]
        simp [numVec, x', div_eq_inv_mul]
      have hd_ge : 3 / 4 ≤ rotatedGraphVerticalDeriv O ψ x' :=
        by linarith [hvert_ge x' hx'_mem, hs_bar_ge1]
      rw [hgrad_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
      exact (mul_le_mul (inv_anti₀ (by norm_num) hd_ge) (hnumVec_norm_small x' hx'_mem)
        (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact ⟨U_z, φ_z, isOpen_ball, mem_ball_self hρ_z, hφz_pt,
      (isC1BoundedOn_def _ _).mpr ⟨hφz_cd, ⟨1 / 3, by norm_num, hgrad_le⟩⟩,
      gradSupNormOn_le_of_forall (by norm_num) hgrad_le, hφz_res, hφz_ball⟩
  obtain ⟨φ, hφ_c1b, hφ_res, hφ_pt, hφ_sup_third, hφ_ball⟩ :=
    exists_rotated_graph_of_implicit hn (τ := 1 / 3) ⟨by norm_num, by norm_num⟩ hO_SO hψ_cd
      ⟨x_bar, hx_bar_S, mem_ball_zero_iff.mpr hx_bar_norm_lt⟩ hvert_ne hlocal_charts
  rcases (isC1BoundedOn_def _ _).mp hφ_c1b with ⟨hφ_cd, hφ_b1⟩
  -- Step 5 (`\label{BBB9000}`–`\label{BBB9800}`): origin properties & Hölder seminorm bound.
  have hx_bar_col : x_bar = (ψ x_bar' * s_bar) • v₁ := by
    change consCoords (ψ x_bar') x_bar' = (ψ x_bar' * s_bar) • (s_bar⁻¹ • nu_bar)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hs_bar_pos.ne', mul_one]
    dsimp [nu_bar]
    rw [← consCoords_smul, mul_one, smul_neg, ← neg_smul, ← hx_bar'_crit]
  have hx_bar_O_tail : tailCoords (rowMulMat x_bar O) = 0 := by
    ext i
    rw [rowMulMat_transpose_eq_toFrameCoords x_bar V, tailCoords_toFrameCoords_apply, sub_zero,
      hx_bar_col, real_inner_smul_left, ← hV_first, frameFirstVec_of_pos hn0,
      inner_frameVec_eq_zero_of_ne hVO (by intro h; injection h; omega), mul_zero]
    rfl
  have hφ0_eq : φ 0 = headCoord (rowMulMat x_bar O) := by
    have h := (hφ_pt x_bar ⟨hx_bar_S, mem_ball_zero_iff.mpr hx_bar_norm_lt⟩).symm
    rwa [hx_bar_O_tail] at h
  have hφ0_lt : |φ 0| < R := by
    rw [hφ0_eq]
    exact (abs_headCoord_le_norm _).trans_lt
      ((norm_rowMulMat_of_mem_orthogonalGroup hOO x_bar).trans_lt hx_bar_norm_lt)
  have hφ0_zero_of_ψ0 : ψ 0 = 0 → φ 0 = 0 := fun hψ0 ↦ by
    rw [hφ0_eq]
    dsimp [x_bar]
    rw [hx_bar_zero_of_ψ0 hψ0, rowMulMat_zero, headCoord_zero]
  have hgrad_φ_formula : ∀ w' ∈ ball 0 R,
      let x' := tailCoords (rowMulMat (consCoords (φ w') w') Oᵀ)
      tangentialGrad φ w' = (rotatedGraphVerticalDeriv O ψ x')⁻¹ • numVec x' := by
    intro w' hw'
    have hx'_mem := tailCoords_rowMulMat_mem_ball hOO (hφ_ball w' hw')
    ext k
    rw [tangentialGrad_of_rotatedGraphResidual_eq_zero hn0 hψ_cd isOpen_ball
      (hφ_cd.differentiableOn one_ne_zero) hφ_res hw' hx'_mem (hvert_ne _ hx'_mem) k]
    simp [numVec, div_eq_inv_mul]
  have hgrad_φ0 : tangentialGrad φ 0 = 0 := by
    have hcons0 : consCoords (φ 0) 0 = rowMulMat x_bar O := by
      rw [hφ0_eq, ← hx_bar_O_tail, consCoords_headCoord_tailCoords]
    have hx'0 : tailCoords (rowMulMat (consCoords (φ 0) 0) Oᵀ) = x_bar' := by
      rw [hcons0, rowMulMat_transpose_cancel_of_mem_orthogonalGroup hOO]; simp [x_bar]
    rw [hgrad_φ_formula 0 (mem_ball_self hR), hx'0]
    have hnum_bar : numVec x_bar' = 0 := by
      ext k; rw [hnumVec_inner]; simpa using neg_eq_zero.mpr (horth_bar k)
    rw [hnum_bar, smul_zero]
  have hsup_2sqrtn : gradSupNormOn φ (ball 0 R) ≤ 2 * Real.sqrt n := by
    have hn_ge1 : (1 : ℝ) ≤ Real.sqrt n :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n)))
    linarith [hφ_sup_third]
  have hhld_bound : ∀ w' ∈ ball 0 R, ∀ z' ∈ ball 0 R,
      ‖tangentialGrad φ w' - tangentialGrad φ z'‖ ≤
        (18 * (n : ℝ) * H / M_fac) * dist w' z' ^ γ := by
    intro w' hw' z' hz'
    let xw := tailCoords (rowMulMat (consCoords (φ w') w') Oᵀ)
    let xz := tailCoords (rowMulMat (consCoords (φ z') z') Oᵀ)
    have hxw_8R : xw ∈ ball 0 (8 * R) := tailCoords_rowMulMat_mem_ball hOO (hφ_ball w' hw')
    have hxz_8R : xz ∈ ball 0 (8 * R) := tailCoords_rowMulMat_mem_ball hOO (hφ_ball z' hz')
    have hφ_lip : |φ w' - φ z'| ≤ (1 / 3) * ‖w' - z'‖ := by
      have hdiff_B : ∀ u' ∈ ball 0 R, DifferentiableAt ℝ φ u' := fun u' hu' ↦
        (hφ_cd.contDiffAt (isOpen_ball.mem_nhds hu')).differentiableAt one_ne_zero
      have hbd_B : ∀ u' ∈ ball 0 R, ‖fderiv ℝ φ u'‖ ≤ 1 / 3 := fun u' hu' ↦ by
        rw [← norm_tangentialGrad]
        exact (norm_tangentialGrad_le_gradSupNormOn hφ_b1 hu').trans hφ_sup_third
      simpa [Real.norm_eq_abs] using
        (convex_ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R).norm_image_sub_le_of_norm_fderiv_le
          hdiff_B hbd_B hz' hw'
    have hdist_xz : dist xw xz ≤ 2 * dist w' z' := by
      have hOt : Oᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
        rwa [Matrix.transpose_mem_unitaryGroup_iff]
      rw [dist_eq_norm, dist_eq_norm]
      have h1 : xw - xz = tailCoords (rowMulMat (consCoords (φ w' - φ z') (w' - z')) Oᵀ) := by
        dsimp [xw, xz]; rw [← tailCoords_sub, ← rowMulMat_sub, ← consCoords_sub]
      rw [h1]
      refine ((norm_tailCoords_le _).trans_eq
        (norm_rowMulMat_of_mem_orthogonalGroup hOt _)).trans ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),
        norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq, headCoord_consCoords hn0,
        tailCoords_consCoords]
      have hsq_φ : (φ w' - φ z') ^ 2 ≤ ((1 / 3) * ‖w' - z'‖) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hφ_lip
      nlinarith [hsq_φ, sq_nonneg ‖w' - z'‖]
    have hrpow_xz : dist xw xz ^ γ ≤ 2 * dist w' z' ^ γ := by
      calc
        dist xw xz ^ γ ≤ (2 * dist w' z') ^ γ := Real.rpow_le_rpow dist_nonneg hdist_xz hγ.1.le
        _ = 2 ^ γ * dist w' z' ^ γ := Real.mul_rpow (by norm_num) dist_nonneg
        _ ≤ 2 * dist w' z' ^ γ := by
          have h2 : (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ.2
          rw [Real.rpow_one] at h2
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg dist_nonneg _)
    have hgrad_diff_ψ : ‖tangentialGrad ψ xw - tangentialGrad ψ xz‖ ≤ 2 * H * dist w' z' ^ γ :=
      (norm_tangentialGrad_sub_le_gradHolderSeminormOn hψ_bh hxw_8R hxz_8R).trans
        ((mul_le_mul_of_nonneg_left hrpow_xz (gradHolderSeminormOn_nonneg _ _ _)).trans_eq
          (by ring))
    let bw := rotatedGraphVerticalDeriv O ψ xw
    let bz := rotatedGraphVerticalDeriv O ψ xz
    have hbw_ge : M_fac / 2 ≤ |bw| := (hvert_ge_M xw hxw_8R).trans (le_abs_self _)
    have hbz_ge : M_fac / 2 ≤ |bz| := (hvert_ge_M xz hxz_8R).trans (le_abs_self _)
    have hK_bd : ‖bw⁻¹ • numVec xw‖ ≤ 2 := by
      rw [← hgrad_φ_formula w' hw']
      exact (norm_tangentialGrad_le_gradSupNormOn hφ_b1 hw').trans
        (hφ_sup_third.trans (by norm_num))
    have hdb_le : |bz - bw| ≤ 2 * H * dist w' z' ^ γ := by
      have heq_db : bz - bw = ⟪v₁, consCoords 0 (tangentialGrad ψ xw - tangentialGrad ψ xz)⟫_ℝ := by
        dsimp [bw, bz]; rw [hvert_inner, hvert_inner, ← inner_sub_right, ← consCoords_sub]
        simp [sub_eq_add_neg, add_comm]
      have hn_eq : ‖v₁‖ * ‖consCoords 0 (tangentialGrad ψ xw - tangentialGrad ψ xz)‖ =
          ‖tangentialGrad ψ xw - tangentialGrad ψ xz‖ := by
        rw [hv₁_norm, one_mul, norm_consCoords_zero hn0]
      rw [heq_db]
      exact (abs_real_inner_le_norm _ _).trans (hn_eq.le.trans hgrad_diff_ψ)
    have hda_le : ‖numVec xw - numVec xz‖ ≤ 2 * H * dist w' z' ^ γ := by
      have heq_da : numVec xw - numVec xz = WithLp.toLp 2 fun k : Fin (n - 1) ↦
          ⟪frameVec V ⟨k.1 + 1, by omega⟩,
            consCoords 0 (tangentialGrad ψ xw - tangentialGrad ψ xz)⟫_ℝ := by
        ext k; change numVec xw k - numVec xz k = _
        rw [hnumVec_inner, hnumVec_inner]
        have hsub : -⟪frameVec V ⟨k.1 + 1, by omega⟩, consCoords 1 (-tangentialGrad ψ xw)⟫_ℝ -
            -⟪frameVec V ⟨k.1 + 1, by omega⟩, consCoords 1 (-tangentialGrad ψ xz)⟫_ℝ =
          ⟪frameVec V ⟨k.1 + 1, by omega⟩,
            consCoords 1 (-tangentialGrad ψ xz) - consCoords 1 (-tangentialGrad ψ xw)⟫_ℝ := by
          rw [inner_sub_right]; ring
        rw [hsub, ← consCoords_sub]; simp [sub_eq_add_neg, add_comm]
      rw [heq_da]
      exact (hbessel_V _).trans ((norm_consCoords_zero hn0 _).trans_le hgrad_diff_ψ)
    rw [hgrad_φ_formula w' hw', hgrad_φ_formula z' hz']
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hH0 : 0 ≤ H := gradHolderSeminormOn_nonneg _ _ _
    have hrp0 : 0 ≤ dist w' z' ^ γ := Real.rpow_nonneg dist_nonneg _
    calc
      ‖bw⁻¹ • numVec xw - bz⁻¹ • numVec xz‖
          ≤ (2 * |bz - bw| + ‖numVec xw - numVec xz‖) / (M_fac / 2) :=
            norm_inv_smul_sub_le (half_pos hM_fac_pos) hbw_ge hbz_ge hK_bd
      _ ≤ (2 * (2 * H * dist w' z' ^ γ) + 2 * H * dist w' z' ^ γ) / (M_fac / 2) :=
            div_le_div_of_nonneg_right (by linarith [hdb_le, hda_le]) (half_pos hM_fac_pos).le
      _ = (12 * H / M_fac) * dist w' z' ^ γ := by field_simp [hM_fac_pos.ne']; ring
      _ ≤ (18 * (n : ℝ) * H / M_fac) * dist w' z' ^ γ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by nlinarith) hM_fac_pos.le) hrp0
  have hH_out_nonneg : 0 ≤ 18 * (n : ℝ) * H / M_fac :=
    div_nonneg (mul_nonneg (by positivity) (gradHolderSeminormOn_nonneg _ _ _)) hM_fac_pos.le
  have hφ_b0 : ∃ M₀ ≥ 0, ∀ y' ∈ ball 0 R, |φ y'| ≤ M₀ :=
    ⟨8 * R, by positivity, fun y' hy' ↦ by
      have hb := mem_ball_zero_iff.mp (hφ_ball y' hy')
      have h1 := abs_headCoord_le_norm (consCoords (φ y') y')
      rw [headCoord_consCoords hn0] at h1; exact h1.trans hb.le⟩
  exact ⟨O, hO_SO, φ, (isC1GammaOn_def _ _ _).mpr ⟨hφ_cd, hφ_b0, hφ_b1,
    ⟨18 * (n : ℝ) * H / M_fac, hH_out_nonneg, hhld_bound⟩⟩, hφ_res, hφ_pt, hO_e1_pos, hφ_ball,
    hφ0_lt, hgrad_φ0, hsup_2sqrtn, gradHolderSeminormOn_le_of_forall hH_out_nonneg hhld_bound,
    hφ0_zero_of_ψ0, fun z ⟨hzS, hzB⟩ ↦ by
      rw [mem_graphSurfaceInBall_iff] at hzS
      have hzt : tailCoords z ∈ ball 0 R :=
        mem_ball_zero_iff.mpr ((norm_tailCoords_le z).trans_lt (mem_ball_zero_iff.mp hzB))
      have hzeq : consCoords (ψ (tailCoords z)) (tailCoords z) = z := by
        rw [← hzS.1.2, consCoords_headCoord_tailCoords]
      rw [hφ0_eq]
      exact (abs_headCoord_le_norm _).trans
        ((norm_rowMulMat_of_mem_orthogonalGroup hOO x_bar).le.trans
          (by simpa [hzeq] using hx_bar_le (tailCoords z) hzt))⟩

end TangentFrameFlattening

end Papers.arxiv_2206_08291
