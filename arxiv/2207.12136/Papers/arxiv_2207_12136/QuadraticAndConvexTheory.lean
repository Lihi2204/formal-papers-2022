module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa Donat, Sergio López Ureña, "A
   Multiresolution approach to solve large-scale optimization problems", arXiv:2207.12136,
   https://arxiv.org/abs/2207.12136. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12136.MROptAlgorithm
public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Calculus.Morse.Index

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Quadratic and Convex Theory for MR/OPT

Section 3.1 of Donat and López-Ureña, `arXiv:2207.12136`:
* Quadratic SPD: `quadObj`,
  `auxQuadMatrix`, `auxQuadRHS`, `auxQuadConst`, `mrOptAuxObj_quadObj`, `auxQuadMatrix_posDef`,
  `existsUnique_isMinOn_quadObj`.
* Preservation under `F_k`: `mrOptAuxObj_convexOn`,
  `mrOptAuxObj_contDiff`, `mrOptAuxObj_hessianPosDef`, `mrOptAuxObj_coercive`, `hessianMatrix`.
* Strict convexity & unique iterates:
  `strictConvexOn_of_hessianPosDef`, `existsUnique_isMinOn_of_strictConvexOn_coercive`,
  `mrOptUniqueStep`, `mrOptUniqueIter`.
* Hessian comparison:
  `exists_eq_half_hessianQuadraticForm_of_fderiv_eq_zero`, `hessian_bound_lemma_explicit`,
  `hessian_rayleigh_bounds`, `hessian_bound_lemma`.
-/

public section

namespace Papers.arxiv_2207_12136

open Bornology Filter Matrix Metric Set Topology
open scoped ContDiff

private noncomputable def matBilin {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap (Matrix.toLinearMap₂' ℝ A x)
      map_add' := fun x y ↦ by ext v; simp [Matrix.toLinearMap₂'_apply']
      map_smul' := fun r x ↦ by ext v; simp [Matrix.toLinearMap₂'_apply'] }

private lemma matBilin_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N → ℝ) :
    matBilin A x y = x ⬝ᵥ (A *ᵥ y) := by simp [matBilin, Matrix.toLinearMap₂'_apply']

private noncomputable def dotLinear {N : ℕ} (b : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ b ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add b x y
      map_smul' := fun r x ↦ dotProduct_smul r b x }

private lemma dotLinear_apply {N : ℕ} (b x : Fin N → ℝ) : dotLinear b x = b ⬝ᵥ x := by rfl

private lemma dotProduct_mulVec_symm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (x y : Fin N → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, hA.eq, dotProduct_comm]

private lemma predIterMatrix_mulVec (M : LinearMultiresolution) {L k : ℕ} (hkL : k ≤ L)
    (ε : Fin (M.dim k) → ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin (M.dim k))) (Pi.basisFun ℝ (Fin (M.dim L)))
      (M.predIter k L hkL).toLinearMap *ᵥ ε = M.predIter k L hkL ε := by
  rw [show LinearMap.toMatrix (Pi.basisFun ℝ (Fin (M.dim k))) (Pi.basisFun ℝ (Fin (M.dim L)))
      (M.predIter k L hkL).toLinearMap = LinearMap.toMatrix' (M.predIter k L hkL).toLinearMap by
      ext i j; simp [LinearMap.toMatrix'_apply],
    LinearMap.toMatrix'_mulVec]; rfl

private lemma sphere_rayleigh_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {A : Set E} (hA : IsCompact A) (hAne : A.Nonempty)
    {Q : E → E → ℝ} (hQ_cont : Continuous fun p : E × E ↦ Q p.1 p.2)
    (hQ_pos : ∀ ξ ∈ A, ∀ u : E, u ≠ 0 → 0 < Q ξ u)
    (hQ_smul : ∀ ξ ∈ A, ∀ (t : ℝ) (u : E), Q ξ (t • u) = t ^ 2 * Q ξ u) :
    ∃ ρ_min ρ_max : ℝ, 0 < ρ_min ∧ ρ_min ≤ ρ_max ∧
      ∀ ξ ∈ A, ∀ v : E, ρ_min * ‖v‖ ^ 2 ≤ Q ξ v ∧ Q ξ v ≤ ρ_max * ‖v‖ ^ 2 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hS_ne : (A ×ˢ sphere (0 : E) 1).Nonempty :=
    hAne.prod ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩
  obtain ⟨⟨ξ₁, u₁⟩, h₁, hmin⟩ :=
    (hA.prod (isCompact_sphere 0 1)).exists_isMinOn hS_ne hQ_cont.continuousOn
  obtain ⟨⟨ξ₂, u₂⟩, h₂, hmax⟩ :=
    (hA.prod (isCompact_sphere 0 1)).exists_isMaxOn hS_ne hQ_cont.continuousOn
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [h] using h₁.2)
  refine ⟨Q ξ₁ u₁, Q ξ₂ u₂, hQ_pos ξ₁ h₁.1 u₁ hu₁_ne, hmin h₂, fun ξ hξ v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [show Q ξ 0 = 0 by simpa using hQ_smul ξ hξ 0 0]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : E := ‖v‖⁻¹ • v
    have hQv : Q ξ v = ‖v‖ ^ 2 * Q ξ u := by
      conv_lhs => rw [show v = ‖v‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne'],
        hQ_smul ξ hξ]
    have hξu : (ξ, u) ∈ A ×ˢ sphere (0 : E) 1 :=
      ⟨hξ, by simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']⟩
    rw [hQv, mul_comm (‖v‖ ^ 2)]
    exact ⟨mul_le_mul_of_nonneg_right (hmin hξu) (sq_nonneg _),
      mul_le_mul_of_nonneg_right (hmax hξu) (sq_nonneg _)⟩

/-! ### Quadratic SPD Optimization -/

/-- Quadratic objective function `F(z) = (1/2) zᵀ A z - bᵀ z + c`. -/
noncomputable def quadObj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    (z : Fin N → ℝ) : ℝ := (1 / 2 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) - b ⬝ᵥ z + c

/-- Definitional unfolding of `quadObj`. -/
theorem quadObj_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ) :
    quadObj A b c = fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) - b ⬝ᵥ z + c := by rfl

/-- Pointwise evaluation of `quadObj`. -/
@[simp, grind =]
theorem quadObj_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    (z : Fin N → ℝ) : quadObj A b c z = (1 / 2 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) - b ⬝ᵥ z + c := by rfl

/-- Auxiliary `k`-th level Hessian matrix `A_k = (P_k^L)ᵀ A P_k^L`. -/
noncomputable def auxQuadMatrix (M : LinearMultiresolution) (L : ℕ)
    (A : Matrix (Fin (M.dim L)) (Fin (M.dim L)) ℝ) (k : ℕ) (hkL : k ≤ L) :
    Matrix (Fin (M.dim k)) (Fin (M.dim k)) ℝ :=
  let P := LinearMap.toMatrix (Pi.basisFun ℝ (Fin (M.dim k)))
    (Pi.basisFun ℝ (Fin (M.dim L))) (M.predIter k L hkL).toLinearMap
  Pᵀ * A * P

/-- Definitional unfolding of `auxQuadMatrix`. -/
theorem auxQuadMatrix_def (M : LinearMultiresolution) (L : ℕ)
    (A : Matrix (Fin (M.dim L)) (Fin (M.dim L)) ℝ) (k : ℕ) (hkL : k ≤ L) :
    auxQuadMatrix M L A k hkL =
      let P := LinearMap.toMatrix (Pi.basisFun ℝ (Fin (M.dim k)))
        (Pi.basisFun ℝ (Fin (M.dim L))) (M.predIter k L hkL).toLinearMap
      Pᵀ * A * P := by rfl

/-- Auxiliary `k`-th level linear vector `b_k = (P_k^L)ᵀ (b - A z)`. -/
noncomputable def auxQuadRHS (M : LinearMultiresolution) (L : ℕ)
    (A : Matrix (Fin (M.dim L)) (Fin (M.dim L)) ℝ) (b : Fin (M.dim L) → ℝ)
    (z : Fin (M.dim L) → ℝ) (k : ℕ) (hkL : k ≤ L) : Fin (M.dim k) → ℝ :=
  let P := LinearMap.toMatrix (Pi.basisFun ℝ (Fin (M.dim k)))
    (Pi.basisFun ℝ (Fin (M.dim L))) (M.predIter k L hkL).toLinearMap
  Pᵀ *ᵥ (b - A *ᵥ z)

/-- Definitional unfolding of `auxQuadRHS`. -/
theorem auxQuadRHS_def (M : LinearMultiresolution) (L : ℕ)
    (A : Matrix (Fin (M.dim L)) (Fin (M.dim L)) ℝ) (b : Fin (M.dim L) → ℝ)
    (z : Fin (M.dim L) → ℝ) (k : ℕ) (hkL : k ≤ L) :
    auxQuadRHS M L A b z k hkL =
      let P := LinearMap.toMatrix (Pi.basisFun ℝ (Fin (M.dim k)))
        (Pi.basisFun ℝ (Fin (M.dim L))) (M.predIter k L hkL).toLinearMap
      Pᵀ *ᵥ (b - A *ᵥ z) := by rfl

/-- Auxiliary constant term `c_k = F(z)`. -/
noncomputable def auxQuadConst {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    (z : Fin N → ℝ) : ℝ := quadObj A b c z

/-- Definitional unfolding of `auxQuadConst`. -/
theorem auxQuadConst_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    (z : Fin N → ℝ) : auxQuadConst A b c z = quadObj A b c z := by rfl

/-- Simplification of `auxQuadConst`. -/
@[simp, grind =]
theorem auxQuadConst_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    (z : Fin N → ℝ) : auxQuadConst A b c z = quadObj A b c z := by rfl

/-- **Proposition**: for symmetric `A`, the
MR/OPT auxiliary objective of `quadObj A b c` is `quadObj (auxQuadMatrix ...)`. -/
theorem mrOptAuxObj_quadObj (M : LinearMultiresolution) (L : ℕ)
    {A : Matrix (Fin (M.dim L)) (Fin (M.dim L)) ℝ} (hA : A.IsSymm)
    (b : Fin (M.dim L) → ℝ) (c : ℝ) (z : Fin (M.dim L) → ℝ) (k : ℕ) (hkL : k ≤ L) :
    mrOptAuxObj M L (quadObj A b c) z k hkL =
      quadObj (auxQuadMatrix M L A k hkL) (auxQuadRHS M L A b z k hkL)
        (auxQuadConst A b c z) := by
  funext ε
  let P := LinearMap.toMatrix (Pi.basisFun ℝ (Fin (M.dim k)))
    (Pi.basisFun ℝ (Fin (M.dim L))) (M.predIter k L hkL).toLinearMap
  have hlin (w : Fin (M.dim L) → ℝ) : (P *ᵥ ε) ⬝ᵥ w = ε ⬝ᵥ (Pᵀ *ᵥ w) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  simp only [mrOptAuxObj_apply, quadObj_apply, auxQuadMatrix_def, auxQuadRHS_def,
    auxQuadConst_eq, (predIterMatrix_mulVec M hkL ε).symm]
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_add,
    dotProduct_mulVec_symm hA z (P *ᵥ ε),
    show (P *ᵥ ε) ⬝ᵥ (A *ᵥ (P *ᵥ ε)) = ε ⬝ᵥ ((Pᵀ * A * P) *ᵥ ε) by
      rw [hlin, ← mulVec_mulVec, ← mulVec_mulVec],
    hlin (A *ᵥ z), (dotProduct_comm b _).trans (hlin b),
    show Pᵀ *ᵥ (b - A *ᵥ z) ⬝ᵥ ε = ε ⬝ᵥ (Pᵀ *ᵥ b) - ε ⬝ᵥ (Pᵀ *ᵥ (A *ᵥ z)) by
      rw [mulVec_sub, sub_dotProduct, dotProduct_comm _ ε, dotProduct_comm _ ε]]
  dsimp only [P]; ring

/-- Symmetry of the auxiliary quadratic matrix `A_k = Pᵀ A P`. -/
theorem auxQuadMatrix_isSymm (M : LinearMultiresolution) (L : ℕ)
    {A : Matrix (Fin (M.dim L)) (Fin (M.dim L)) ℝ} (hA : A.IsSymm) (k : ℕ) (hkL : k ≤ L) :
    (auxQuadMatrix M L A k hkL).IsSymm := by
  change (auxQuadMatrix M L A k hkL)ᵀ = auxQuadMatrix M L A k hkL
  simp only [auxQuadMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
    Matrix.mul_assoc]

/-- Positive definiteness of `A_k` when `A.PosDef` and `P_k^L` is injective. -/
theorem auxQuadMatrix_posDef_of_injective (M : LinearMultiresolution) (L : ℕ)
    {A : Matrix (Fin (M.dim L)) (Fin (M.dim L)) ℝ} (hA : A.PosDef) {k : ℕ} (hkL : k ≤ L)
    (hinj : Function.Injective (M.predIter k L hkL)) :
    (auxQuadMatrix M L A k hkL).PosDef := by
  let P := LinearMap.toMatrix (Pi.basisFun ℝ (Fin (M.dim k)))
    (Pi.basisFun ℝ (Fin (M.dim L))) (M.predIter k L hkL).toLinearMap
  have hPinj : Function.Injective P.mulVec := fun x y hxy ↦ by
    apply hinj; rwa [← predIterMatrix_mulVec M hkL x, ← predIterMatrix_mulVec M hkL y]
  simpa only [auxQuadMatrix_def, P, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.conjTranspose_mul_mul_same hPinj

/-- **Proposition**: positive definiteness of `A_k` under Property S. -/
theorem auxQuadMatrix_posDef (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ}
    (hS : M.HasPropertySUpTo L d₁ d₂) {A : Matrix (Fin (M.dim L)) (Fin (M.dim L)) ℝ}
    (hA : A.PosDef) {k : ℕ} (hkL : k ≤ L) : (auxQuadMatrix M L A k hkL).PosDef :=
  auxQuadMatrix_posDef_of_injective M L hA hkL (hS.injective_predIter hkL le_rfl)

/-- Completing the square around any solution `x₀` of `A *ᵥ x₀ = b` for symmetric `A`. -/
theorem quadObj_sub_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {b x₀ : Fin N → ℝ} (hx₀ : A *ᵥ x₀ = b) (c : ℝ) (z : Fin N → ℝ) :
    quadObj A b c z - quadObj A b c x₀ = (1 / 2 : ℝ) * ((z - x₀) ⬝ᵥ (A *ᵥ (z - x₀))) := by
  simp only [quadObj_apply, mulVec_sub, sub_dotProduct, dotProduct_sub,
    dotProduct_mulVec_symm hA x₀ z, hx₀, dotProduct_comm b]; ring

/-- Quadratic objectives `quadObj A b c` are `C^m` smooth for every order `m`. -/
theorem quadObj_contDiff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    (m : WithTop ℕ∞) : ContDiff ℝ m (quadObj A b c) := by
  rw [show quadObj A b c = fun z ↦ (1 / 2 : ℝ) • (matBilin A z z) - dotLinear b z + c from
    funext fun z ↦ by simp [quadObj_apply, matBilin_apply, dotLinear_apply]]
  exact (((matBilin A).contDiff_apply_self.const_smul (1 / 2 : ℝ)).sub
    (dotLinear b).contDiff).add contDiff_const

private lemma quadObj_hasFDerivAt {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (b : Fin N → ℝ) (c : ℝ) (z : Fin N → ℝ) :
    HasFDerivAt (quadObj A b c) (matBilin A z - dotLinear b) z := by
  have h2 := (((matBilin A).hasFDerivAt_apply_self z).const_smul (1 / 2 : ℝ)
    |>.sub (dotLinear b).hasFDerivAt).add_const c
  rwa [show (fun x ↦ (((1 / 2 : ℝ) • fun w ↦ matBilin A w w) - dotLinear b) x + c) =
      quadObj A b c from by ext w; simp [quadObj_apply, matBilin_apply, dotLinear_apply],
    show (1 / 2 : ℝ) • ((matBilin A).flip z + matBilin A z) - dotLinear b =
      matBilin A z - dotLinear b from by
      ext v; simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.flip_apply,
        matBilin_apply, dotProduct_mulVec_symm hA v z, smul_eq_mul]; ring] at h2

/-- Fréchet derivative of `quadObj A b c` for symmetric `A`: `Df(z)(v) = (A z - b) ⬝ᵥ v`. -/
theorem quadObj_fderiv_apply {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (b : Fin N → ℝ) (c : ℝ) (z v : Fin N → ℝ) :
    fderiv ℝ (quadObj A b c) z v = (A *ᵥ z - b) ⬝ᵥ v := by
  rw [(quadObj_hasFDerivAt hA b c z).fderiv, sub_apply, matBilin_apply, dotLinear_apply,
    dotProduct_mulVec_symm hA z v, dotProduct_comm v (A *ᵥ z), sub_dotProduct]

/-- Characterization of `fderiv ℝ (quadObj A b c) z = 0` for symmetric `A`: `A *ᵥ z = b`. -/
theorem quadObj_fderiv_eq_zero_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (b : Fin N → ℝ) (c : ℝ) (z : Fin N → ℝ) : fderiv ℝ (quadObj A b c) z = 0 ↔ A *ᵥ z = b := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by ext v; simp [quadObj_fderiv_apply hA b c z v, h]⟩
  have hi := congrArg (fun L : (Fin N → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) h
  rwa [quadObj_fderiv_apply hA b c z (Pi.single i 1), zero_apply, dotProduct_single, mul_one,
    Pi.sub_apply, sub_eq_zero] at hi

/-- Hessian quadratic form of `quadObj A b c` for symmetric `A`. -/
theorem quadObj_hessianQuadraticForm_apply {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (b : Fin N → ℝ) (c : ℝ) (z v : Fin N → ℝ) :
    TauCeti.hessianQuadraticForm (quadObj A b c) z v = v ⬝ᵥ (A *ᵥ v) := by
  rw [TauCeti.hessianQuadraticForm_apply,
    show fderiv ℝ (quadObj A b c) = fun w ↦ matBilin A w - dotLinear b from
      funext fun w ↦ (quadObj_hasFDerivAt hA b c w).fderiv,
    ((matBilin A).hasFDerivAt.sub_const (dotLinear b) :
      HasFDerivAt (fun w ↦ matBilin A w - dotLinear b) (matBilin A) z).fderiv, matBilin_apply]

/-- Positive definiteness of `A` gives a positive-definite Hessian quadratic form on
`quadObj A b c`. -/
theorem quadObj_hessianQuadraticForm_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (b : Fin N → ℝ) (c : ℝ) (z : Fin N → ℝ) :
    (TauCeti.hessianQuadraticForm (quadObj A b c) z).PosDef := fun v hv ↦ by
  rw [quadObj_hessianQuadraticForm_apply (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)]
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv

private lemma quadObj_convex_combo {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (b : Fin N → ℝ) (c : ℝ) (x y : Fin N → ℝ) {s t : ℝ} (hst : s + t = 1) :
    s * quadObj A b c x + t * quadObj A b c y - quadObj A b c (s • x + t • y) =
      (1 / 2 : ℝ) * (s * t) * ((x - y) ⬝ᵥ (A *ᵥ (x - y))) := by
  have hs1 : s = 1 - t := by linarith
  simp only [quadObj_apply, smul_eq_mul, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, mulVec_sub, sub_dotProduct, dotProduct_sub,
    dotProduct_mulVec_symm hA x y]
  subst hs1; ring

/-- Positive semidefiniteness of `A` implies convexity of `quadObj A b c` on `Set.univ`. -/
theorem quadObj_convexOn {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosSemidef)
    (b : Fin N → ℝ) (c : ℝ) : ConvexOn ℝ Set.univ (quadObj A b c) :=
  ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ by
    have hpos : 0 ≤ (x - y) ⬝ᵥ (A *ᵥ (x - y)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (x - y)
    have hdiff := quadObj_convex_combo
      (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) b c x y hst
    simp only [smul_eq_mul]; nlinarith [mul_nonneg hs ht]⟩

/-- Positive definiteness of `A` implies strict convexity of `quadObj A b c` on `Set.univ`. -/
theorem quadObj_strictConvexOn {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (b : Fin N → ℝ) (c : ℝ) : StrictConvexOn ℝ Set.univ (quadObj A b c) :=
  ⟨convex_univ, fun x _ y _ hxy s t hs ht hst ↦ by
    have hpos : 0 < (x - y) ⬝ᵥ (A *ᵥ (x - y)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hxy)
    have hdiff := quadObj_convex_combo
      (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) b c x y hst
    simp only [smul_eq_mul]; nlinarith [mul_pos hs ht]⟩

/-- Positive definiteness of `A` implies coercivity of `quadObj A b c` along `cobounded`. -/
theorem quadObj_tendsto_cobounded {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (b : Fin N → ℝ) (c : ℝ) :
    Filter.Tendsto (quadObj A b c) (Bornology.cobounded (Fin N → ℝ)) Filter.atTop := by
  by_cases hN : Nontrivial (Fin N → ℝ)
  · have hQ_cont : Continuous fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ p.2 ⬝ᵥ (A *ᵥ p.2) := by
      convert ((matBilin A).contDiff_apply_self.continuous (n := 0)).comp continuous_snd using 1
      ext p; simp [matBilin_apply]
    obtain ⟨ρ_min, _, hρ_pos, -, hρ_bound⟩ := sphere_rayleigh_bounds
      (isCompact_singleton (x := (0 : Fin N → ℝ))) (singleton_nonempty 0) hQ_cont
      (fun _ _ u hu ↦ by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hu)
      (fun _ _ t u ↦ by simp [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring)
    have hnorm : Tendsto (fun z : Fin N → ℝ ↦ ‖z‖) (cobounded _) atTop := by
      simpa only [dist_zero_right] using tendsto_dist_right_cobounded_atTop (0 : Fin N → ℝ)
    refine tendsto_atTop.mpr fun R ↦ ?_
    filter_upwards [hnorm.eventually (eventually_ge_atTop
      (max 1 ((2 / ρ_min) * (‖dotLinear b‖ + max (R - c) 0))))] with z hz
    have h1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have h3 : ‖dotLinear b‖ + max (R - c) 0 ≤ (ρ_min / 2) * ‖z‖ := by
      have hm := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hz) (half_pos hρ_pos).le
      rwa [show (ρ_min / 2) * ((2 / ρ_min) * (‖dotLinear b‖ + max (R - c) 0)) =
        ‖dotLinear b‖ + max (R - c) 0 by field_simp [hρ_pos.ne']] at hm
    have hlin : b ⬝ᵥ z ≤ ‖dotLinear b‖ * ‖z‖ := (le_abs_self _).trans ((dotLinear b).le_opNorm z)
    have h4 : R - c ≤ ‖z‖ * ((ρ_min / 2) * ‖z‖ - ‖dotLinear b‖) :=
      (le_max_left (R - c) 0).trans (by nlinarith [le_max_right (R - c) 0])
    rw [quadObj_apply]; nlinarith [(hρ_bound 0 rfl z).1]
  · rw [not_nontrivial_iff_subsingleton] at hN
    rw [cobounded_eq_bot_iff.mpr ⟨isBounded_of_compactSpace⟩]; exact tendsto_bot

/-- Characterization of global minimizers of `quadObj A b c`: `IsMinOn ... x ↔ x = A⁻¹ *ᵥ b`. -/
theorem quadObj_isMinOn_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (b : Fin N → ℝ) (c : ℝ) (x : Fin N → ℝ) :
    IsMinOn (quadObj A b c) Set.univ x ↔ x = A⁻¹ *ᵥ b := by
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hsol : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, one_mulVec]
  have hmin_sol : IsMinOn (quadObj A b c) Set.univ (A⁻¹ *ᵥ b) := fun z _ ↦ by
    change quadObj A b c (A⁻¹ *ᵥ b) ≤ quadObj A b c z
    linarith [quadObj_sub_eq (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) hsol c z,
      show 0 ≤ (z - A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (z - A⁻¹ *ᵥ b)) by
        simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (z - A⁻¹ *ᵥ b)]
  exact ⟨fun hx ↦ (quadObj_strictConvexOn hA b c).eq_of_isMinOn hx hmin_sol (mem_univ _)
    (mem_univ _), fun hx ↦ hx ▸ hmin_sol⟩

/-- First-order characterization of global minimizers of `quadObj A b c` when `A.PosDef`. -/
theorem quadObj_isMinOn_iff_fderiv_eq_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (b : Fin N → ℝ) (c : ℝ) (x : Fin N → ℝ) :
    IsMinOn (quadObj A b c) Set.univ x ↔ fderiv ℝ (quadObj A b c) x = 0 := by
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  rw [quadObj_isMinOn_iff hA b c x,
    quadObj_fderiv_eq_zero_iff (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) b c x]
  exact ⟨fun h ↦ by subst h; rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, one_mulVec],
    fun h ↦ by rw [← one_mulVec x, ← Matrix.nonsing_inv_mul A hunit, ← mulVec_mulVec, h]⟩

/-- Existence and uniqueness of the global minimizer `A⁻¹ *ᵥ b` of `quadObj A b c`. -/
theorem existsUnique_isMinOn_quadObj {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (b : Fin N → ℝ) (c : ℝ) : ∃! x : Fin N → ℝ, IsMinOn (quadObj A b c) Set.univ x :=
  ⟨A⁻¹ *ᵥ b, (quadObj_isMinOn_iff hA b c _).mpr rfl,
    fun y hy ↦ (quadObj_isMinOn_iff hA b c y).mp hy⟩

/-! ### Preservation under Auxiliary Objectives -/

/-- **Proposition (, item 1, )**: convexity on
`Set.univ` is preserved by `mrOptAuxObj`. -/
theorem mrOptAuxObj_convexOn (M : LinearMultiresolution) (L : ℕ)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ConvexOn ℝ Set.univ F) (z : Fin (M.dim L) → ℝ)
    (k : ℕ) (hkL : k ≤ L) : ConvexOn ℝ Set.univ (mrOptAuxObj M L F z k hkL) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hpt : z + M.predIter k L hkL (a • x + b • y) =
      a • (z + M.predIter k L hkL x) + b • (z + M.predIter k L hkL y) := by
    have hz : z = a • z + b • z := by rw [← add_smul, hab, one_smul]
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    conv_lhs => lhs; rw [hz]
    abel
  simp only [mrOptAuxObj_apply, hpt]; exact hF.2 (mem_univ _) (mem_univ _) ha hb hab

/-- **Proposition (, item 1, )**: `C^m`
smoothness is preserved by `mrOptAuxObj`. -/
theorem mrOptAuxObj_contDiff (M : LinearMultiresolution) (L : ℕ)
    {F : (Fin (M.dim L) → ℝ) → ℝ} {m : WithTop ℕ∞} (hF : ContDiff ℝ m F)
    (z : Fin (M.dim L) → ℝ) (k : ℕ) (hkL : k ≤ L) :
    ContDiff ℝ m (mrOptAuxObj M L F z k hkL) := by
  rw [mrOptAuxObj_def]; exact hF.comp (contDiff_const.add (M.predIter k L hkL).contDiff)

/-- First Fréchet derivative of the MR/OPT auxiliary objective `F_k`. -/
theorem mrOptAuxObj_fderiv (M : LinearMultiresolution) (L : ℕ)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (z : Fin (M.dim L) → ℝ) (k : ℕ) (hkL : k ≤ L)
    (ξk : Fin (M.dim k) → ℝ) (hF : DifferentiableAt ℝ F (z + M.predIter k L hkL ξk)) :
    fderiv ℝ (mrOptAuxObj M L F z k hkL) ξk =
      (fderiv ℝ F (z + M.predIter k L hkL ξk)).comp (M.predIter k L hkL) := by
  rw [mrOptAuxObj_def]
  exact (hF.hasFDerivAt.comp ξk ((M.predIter k L hkL).hasFDerivAt.const_add z)).fderiv

/-- Exact pullback identity for the Hessian quadratic form of `F_k`. -/
theorem mrOptAuxObj_hessianQuadraticForm (M : LinearMultiresolution) (L : ℕ)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (z : Fin (M.dim L) → ℝ) (k : ℕ) (hkL : k ≤ L)
    (ξk : Fin (M.dim k) → ℝ) (hF : ContDiffAt ℝ 2 F (z + M.predIter k L hkL ξk)) :
    TauCeti.hessianQuadraticForm (mrOptAuxObj M L F z k hkL) ξk =
      (TauCeti.hessianQuadraticForm F (z + M.predIter k L hkL ξk)).comp
        (M.predIter k L hkL).toLinearMap := by
  let g : (Fin (M.dim L) → ℝ) → ℝ := fun w ↦ F (z + w)
  have hg_cont : ContDiffAt ℝ 2 g (M.predIter k L hkL ξk) :=
    hF.comp (M.predIter k L hkL ξk) (contDiffAt_const.add contDiffAt_id)
  have hg_hess : TauCeti.hessianQuadraticForm g (M.predIter k L hkL ξk) =
      TauCeti.hessianQuadraticForm F (z + M.predIter k L hkL ξk) := by
    ext v
    rw [TauCeti.hessianQuadraticForm_apply, TauCeti.hessianQuadraticForm_apply,
      show fderiv ℝ g = fun w ↦ fderiv ℝ F (z + w) from funext fun _ ↦ fderiv_comp_add_left z,
      fderiv_comp_add_left]
  rw [show mrOptAuxObj M L F z k hkL = g ∘ M.predIter k L hkL by
      ext ε; simp [mrOptAuxObj_apply, g],
    (M.predIter k L hkL).hessianQuadraticForm_comp hg_cont, hg_hess]

/-- Positive definiteness of `hessianQuadraticForm (mrOptAuxObj ...)` under injectivity of
`P_k^L`. -/
theorem mrOptAuxObj_hessianPosDef_of_injective (M : LinearMultiresolution) (L : ℕ)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef) (z : Fin (M.dim L) → ℝ)
    {k : ℕ} (hkL : k ≤ L) (hinj : Function.Injective (M.predIter k L hkL))
    (ξk : Fin (M.dim k) → ℝ) :
    (TauCeti.hessianQuadraticForm (mrOptAuxObj M L F z k hkL) ξk).PosDef := fun ε hε ↦ by
  rw [mrOptAuxObj_hessianQuadraticForm M L z k hkL ξk hF.contDiffAt, QuadraticMap.comp_apply]
  exact hpos (z + M.predIter k L hkL ξk) (M.predIter k L hkL ε)
    fun h ↦ hε (hinj (by simpa only [map_zero] using h))

/-- **Proposition (, item 2, )**: if the Hessian
of `F` is everywhere positive definite and `M` satisfies Property S up to `L`, then the Hessian
of `F_k` is everywhere positive definite. -/
theorem mrOptAuxObj_hessianPosDef (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ}
    (hS : M.HasPropertySUpTo L d₁ d₂) {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef) (z : Fin (M.dim L) → ℝ)
    {k : ℕ} (hkL : k ≤ L) (ξk : Fin (M.dim k) → ℝ) :
    (TauCeti.hessianQuadraticForm (mrOptAuxObj M L F z k hkL) ξk).PosDef :=
  mrOptAuxObj_hessianPosDef_of_injective M L hF hpos z hkL (hS.injective_predIter hkL le_rfl) ξk

/-- Coordinate Hessian matrix `(∇² F(x))_{i,j} = D²F(x)(e_i, e_j)` on `n → ℝ`. -/
noncomputable def hessianMatrix {n : Type*} [DecidableEq n]
    (F : (n → ℝ) → ℝ) (x : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1)

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {n : Type*} [DecidableEq n] (F : (n → ℝ) → ℝ) (x : n → ℝ) :
    hessianMatrix F x =
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp, grind =]
theorem hessianMatrix_apply {n : Type*} [DecidableEq n]
    (F : (n → ℝ) → ℝ) (x : n → ℝ) (i j : n) :
    hessianMatrix F x i j = fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) := by
  rw [hessianMatrix_def, Matrix.of_apply]

/-- Symmetry of `hessianMatrix F x` when `F` is `C²` at `x`. -/
theorem hessianMatrix_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {F : (n → ℝ) → ℝ} {x : n → ℝ} (hF : ContDiffAt ℝ 2 F x) : (hessianMatrix F x).IsSymm := by
  ext i j; exact (hF.isSymmSndFDerivAt (by norm_num)).eq (Pi.single j 1) (Pi.single i 1)

/-- `TauCeti.hessianQuadraticForm F x v = v ⬝ᵥ (hessianMatrix F x *ᵥ v)`. -/
theorem hessianQuadraticForm_apply_eq_dotProduct_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (F : (n → ℝ) → ℝ) (x v : n → ℝ) :
    TauCeti.hessianQuadraticForm F x v = v ⬝ᵥ (hessianMatrix F x *ᵥ v) := by
  have hv : v = ∑ i : n, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [TauCeti.hessianQuadraticForm_apply]
  conv_lhs => arg 1; arg 2; rw [hv]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, dotProduct, mulVec, hessianMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => arg 2; arg 2; rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Equivalence between positive definiteness of `TauCeti.hessianQuadraticForm F x` and
positive definiteness of `hessianMatrix F x` for `C²` functions on `n → ℝ`. -/
theorem hessianQuadraticForm_posDef_iff_hessianMatrix_posDef {n : Type*} [Fintype n]
    [DecidableEq n] {F : (n → ℝ) → ℝ} {x : n → ℝ} (hF : ContDiffAt ℝ 2 F x) :
    (TauCeti.hessianQuadraticForm F x).PosDef ↔ (hessianMatrix F x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨Matrix.isHermitian_iff_isSymm.mpr (hessianMatrix_isSymm hF), fun v hv ↦ ?_⟩,
    fun ⟨_, h⟩ v hv ↦ ?_⟩
  · simpa only [star_trivial, ← hessianQuadraticForm_apply_eq_dotProduct_mulVec] using h v hv
  · rw [hessianQuadraticForm_apply_eq_dotProduct_mulVec]; simpa only [star_trivial] using h hv

/-- Equivalence between cobounded coercivity `Tendsto F (cobounded E) atTop` and
`TauCeti.IsNormCoercive (fun x ↦ (F x : EReal))`. -/
theorem tendsto_cobounded_atTop_iff_isNormCoercive {E : Type*} [SeminormedAddCommGroup E]
    (F : E → ℝ) :
    Filter.Tendsto F (Bornology.cobounded E) Filter.atTop ↔
      TauCeti.IsNormCoercive (fun x ↦ (F x : EReal)) := by
  rw [TauCeti.isNormCoercive_iff_tendsto_cobounded, tendsto_def, tendsto_def]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨t, ht⟩ := EReal.mem_nhds_top_iff.mp hs
    filter_upwards [h (Ioi t) (Ioi_mem_atTop t)] with x hx; exact ht (EReal.coe_lt_coe_iff.mpr hx)
  · obtain ⟨t, ht⟩ := mem_atTop_sets.mp hs
    filter_upwards [h (Ioi (t : EReal)) (Ioi_mem_nhds (EReal.coe_lt_top t))] with x hx
    exact ht (F x) (EReal.coe_lt_coe_iff.mp hx).le

/-- **Proposition (, item 3, )**: coercivity along
`cobounded` is preserved by `mrOptAuxObj` under Property S. -/
theorem mrOptAuxObj_coercive (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ}
    (hS : M.HasPropertySUpTo L d₁ d₂) {F : (Fin (M.dim L) → ℝ) → ℝ}
    (hF : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (z : Fin (M.dim L) → ℝ) {k : ℕ} (hkL : k ≤ L) :
    Filter.Tendsto (mrOptAuxObj M L F z k hkL) (Bornology.cobounded (Fin (M.dim k) → ℝ))
      Filter.atTop := by
  rw [mrOptAuxObj_def]; refine hF.comp ?_
  rw [← tendsto_dist_right_atTop_iff (0 : Fin (M.dim L) → ℝ)]
  have hc_pos : 0 < min d₁ 1 := lt_min (M.hasPropertySUpTo_iff L d₁ d₂ |>.mp hS).1 zero_lt_one
  have hnorm : Tendsto (fun ε : Fin (M.dim k) → ℝ ↦ ‖ε‖) (cobounded _) atTop := by
    simpa only [dist_zero_right] using tendsto_dist_right_cobounded_atTop (0 : Fin (M.dim k) → ℝ)
  refine tendsto_atTop.mpr fun R ↦ ?_
  filter_upwards [hnorm.eventually (eventually_ge_atTop ((R + ‖z‖) / min d₁ 1))] with ε hε
  have h1 := hS.norm_le_predIter hkL le_rfl ε
  have htri := norm_le_norm_add_norm_sub' (M.predIter k L hkL ε) (z + M.predIter k L hkL ε)
  rw [show M.predIter k L hkL ε - (z + M.predIter k L hkL ε) = -z by abel, norm_neg] at htri
  have hm := mul_le_mul_of_nonneg_left hε hc_pos.le
  rw [mul_div_cancel₀ _ hc_pos.ne'] at hm; rw [dist_zero_right]; linarith

/-- Norm coercivity (`TauCeti.IsNormCoercive`) is preserved by `mrOptAuxObj` under Property S. -/
theorem mrOptAuxObj_isNormCoercive (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ}
    (hS : M.HasPropertySUpTo L d₁ d₂) {F : (Fin (M.dim L) → ℝ) → ℝ}
    (hF : TauCeti.IsNormCoercive (fun x ↦ (F x : EReal))) (z : Fin (M.dim L) → ℝ)
    {k : ℕ} (hkL : k ≤ L) :
    TauCeti.IsNormCoercive (fun ε ↦ (mrOptAuxObj M L F z k hkL ε : EReal)) :=
  (tendsto_cobounded_atTop_iff_isNormCoercive _).mp
    (mrOptAuxObj_coercive M L hS ((tendsto_cobounded_atTop_iff_isNormCoercive F).mpr hF) z hkL)

/-! ### Strict Convexity, First-Order Optimality, and Unique MR/OPT Iterates -/

/-- Any `C²` function on a real normed space whose Hessian quadratic form is everywhere positive
definite is strictly convex on `Set.univ`. -/
theorem strictConvexOn_of_hessianPosDef {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ ξ : E, (TauCeti.hessianQuadraticForm F ξ).PosDef) :
    StrictConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ F (x + t • (y - x))
  have hφ_cont : Continuous φ :=
    (hF.continuous (n := 2)).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hφ_d2 : ∀ t : ℝ, 0 < (deriv^[2] φ) t := fun t ↦ by
    change 0 < deriv (deriv φ) t
    rw [ContDiffAt.deriv_deriv_comp_add_smul hF.contDiffAt, ← TauCeti.hessianQuadraticForm_apply]
    exact hpos (x + t • (y - x)) (y - x) (sub_ne_zero.mpr hxy.symm)
  have hpt : a • x + b • y = x + b • (y - x) := by
    rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
  have hlt := (strictConvexOn_univ_of_deriv2_pos hφ_cont hφ_d2).2
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  simpa only [φ, show a • (0 : ℝ) + b • (1 : ℝ) = b by simp, hpt, zero_smul, add_zero, one_smul,
    add_sub_cancel] using hlt

/-- On a proper real normed space, a continuous, coercive, strictly convex function on `Set.univ`
admits a unique global minimizer. -/
theorem existsUnique_isMinOn_of_strictConvexOn_coercive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {F : E → ℝ} (hF_cont : Continuous F)
    (hF_strict : StrictConvexOn ℝ Set.univ F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded E) Filter.atTop) :
    ∃! x : E, IsMinOn F Set.univ x := by
  obtain ⟨r, hr⟩ := (Metric.isCobounded_iff_closedBall_compl_subset (0 : E)).mp
    (hF_coerc.eventually (eventually_ge_atTop (F 0)))
  obtain ⟨x₀, hx₀⟩ := hF_cont.exists_forall_le' (0 : E)
    (Metric.mem_cocompact_of_closedBall_compl_subset (0 : E) ⟨r, hr⟩)
  exact ⟨x₀, fun _ _ ↦ hx₀ _, fun _ hy ↦
    hF_strict.eq_of_isMinOn hy (fun _ _ ↦ hx₀ _) (mem_univ _) (mem_univ _)⟩

/-- On a proper real normed space, a continuous, coercive, strictly convex function restricted to
a nonempty closed convex set `B` admits a unique minimizer on `B`. -/
theorem existsUnique_isMinOn_of_strictConvexOn_coercive_on {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {B : Set E} (hB_ne : B.Nonempty) (hB_closed : IsClosed B)
    (hB_conv : Convex ℝ B) {F : E → ℝ} (hF_cont : ContinuousOn F B)
    (hF_strict : StrictConvexOn ℝ Set.univ F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded E) Filter.atTop) :
    ∃! x : E, x ∈ B ∧ IsMinOn F B x := by
  obtain ⟨x₁, hx₁⟩ := hB_ne
  obtain ⟨r, hr⟩ := (Metric.isCobounded_iff_closedBall_compl_subset x₁).mp
    (hF_coerc.eventually (eventually_ge_atTop (F x₁)))
  have hev : ∀ᶠ x in cocompact E, F x₁ ≤ F x :=
    Metric.mem_cocompact_of_closedBall_compl_subset x₁ ⟨r, hr⟩
  obtain ⟨x₀, hx₀B, hx₀min⟩ := hF_cont.exists_isMinOn' hB_closed hx₁ (hev.filter_mono inf_le_left)
  exact ⟨x₀, ⟨hx₀B, hx₀min⟩, fun _ ⟨hyB, hymin⟩ ↦
    (hF_strict.subset (subset_univ B) hB_conv).eq_of_isMinOn hymin hx₀min hyB hx₀B⟩

/-- On a proper real normed space, a `C²`, coercive function with everywhere positive-definite
Hessian admits a unique global minimizer. -/
theorem existsUnique_isMinOn_of_hessianPosDef_coercive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded E) Filter.atTop)
    (hpos : ∀ ξ : E, (TauCeti.hessianQuadraticForm F ξ).PosDef) :
    ∃! x : E, IsMinOn F Set.univ x :=
  existsUnique_isMinOn_of_strictConvexOn_coercive hF.continuous
    (strictConvexOn_of_hessianPosDef hF hpos) hF_coerc

/-- Fermat's necessary condition at a global minimizer: `fderiv ℝ F x₀ = 0`. -/
theorem fderiv_eq_zero_of_isMinOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x₀ : E} (hmin : IsMinOn F Set.univ x₀) : fderiv ℝ F x₀ = 0 :=
  (isLocalMinOn_univ_iff.mp hmin.isLocalMinOn).fderiv_eq_zero

/-- First-order optimality equivalence for convex differentiable functions on `Set.univ`. -/
theorem isMinOn_iff_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) (x₀ : E) :
    IsMinOn F Set.univ x₀ ↔ fderiv ℝ F x₀ = 0 := by
  refine ⟨fderiv_eq_zero_of_isMinOn, fun hzero y _ ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ F (x₀ + t • (y - x₀))
  have hφ_conv : ConvexOn ℝ Set.univ φ := ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ by
    have hpt : x₀ + (a • s + b • t) • (y - x₀) =
        a • (x₀ + s • (y - x₀)) + b • (x₀ + t • (y - x₀)) := by
      have hx₀ : x₀ = a • x₀ + b • x₀ := by rw [← add_smul, hab, one_smul]
      rw [smul_eq_mul, add_smul, smul_add, smul_add, smul_smul, smul_smul]
      conv_lhs => lhs; rw [hx₀]
      abel
    simpa only [φ, hpt] using hF_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hslope := hφ_conv.deriv_le_slope (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_lt_one
    ((hF_diff _).comp 0 ((differentiableAt_id.smul_const (y - x₀)).const_add x₀))
  have hd0 : deriv φ 0 = 0 := by
    rw [(hF_diff (x₀ + (0 : ℝ) • (y - x₀))).deriv_comp_add_smul]; simp [hzero]
  rw [hd0, slope_def_field, sub_zero, div_one] at hslope
  change F x₀ ≤ F y
  simpa only [φ, zero_smul, add_zero, one_smul, add_sub_cancel, sub_nonneg] using hslope

section UniqueIter

variable (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
  {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
  (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
  (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)

include hS hF hF_coerc hpos

private lemma mrOptAuxObj_exists_isMinOn (z : Fin (M.dim L) → ℝ) (k : ℕ) (hkL : k ≤ L) :
    ∃ x, IsMinOn (mrOptAuxObj M L F z k hkL) Set.univ x :=
  (existsUnique_isMinOn_of_hessianPosDef_coercive (mrOptAuxObj_contDiff M L hF z k hkL)
    (mrOptAuxObj_coercive M L hS hF_coerc z hkL)
    (mrOptAuxObj_hessianPosDef M L hS hF hpos z hkL)).exists

private noncomputable def mrOptUniqueAuxMin (z : Fin (M.dim L) → ℝ) (k : ℕ) (hkL : k ≤ L) :
    Fin (M.dim k) → ℝ :=
  Classical.choose (mrOptAuxObj_exists_isMinOn M L hS hF hF_coerc hpos z k hkL)

private lemma mrOptUniqueAuxMin_isMinOn (z : Fin (M.dim L) → ℝ) (k : ℕ) (hkL : k ≤ L) :
    IsMinOn (mrOptAuxObj M L F z k hkL) Set.univ
      (mrOptUniqueAuxMin M L hS hF hF_coerc hpos z k hkL) :=
  Classical.choose_spec (mrOptAuxObj_exists_isMinOn M L hS hF hF_coerc hpos z k hkL)

private noncomputable def mrOptUniqueIterAux (zBar : Fin (M.dim L) → ℝ) : ℕ → Fin (M.dim L) → ℝ
  | 0 => zBar
  | k + 1 => if hkL : k ≤ L then mrOptUniqueIterAux zBar k + M.predIter k L hkL
      (mrOptUniqueAuxMin M L hS hF hF_coerc hpos (mrOptUniqueIterAux zBar k) k hkL)
    else mrOptUniqueIterAux zBar k

variable (zBar : Fin (M.dim L) → ℝ)

/-- The unique MR/OPT step `ε_*^k` minimizing `F_k` at level `k ≤ L` (first sentence of
). -/
noncomputable def mrOptUniqueStep (k : ℕ) (hkL : k ≤ L) : Fin (M.dim k) → ℝ :=
  mrOptUniqueAuxMin M L hS hF hF_coerc hpos
    (mrOptUniqueIterAux M L hS hF hF_coerc hpos zBar k) k hkL

/-- The unique MR/OPT iterate sequence `z^{L,k}` (first sentence of ). -/
noncomputable def mrOptUniqueIter : ℕ → Fin (M.dim L) → ℝ :=
  mrOptIter M L zBar (mrOptUniqueStep M L hS hF hF_coerc hpos zBar)

/-- Definitional unfolding of `mrOptUniqueIter`. -/
theorem mrOptUniqueIter_def : mrOptUniqueIter M L hS hF hF_coerc hpos zBar =
    mrOptIter M L zBar (mrOptUniqueStep M L hS hF hF_coerc hpos zBar) := by rfl

private lemma mrOptUniqueIter_eq_aux {k : ℕ} (hkL : k ≤ L + 1) :
    mrOptUniqueIter M L hS hF hF_coerc hpos zBar k =
      mrOptUniqueIterAux M L hS hF hF_coerc hpos zBar k := by
  induction k with
  | zero => rw [mrOptUniqueIter_def, mrOptIter_zero]; rfl
  | succ k ih =>
    have hk : k ≤ L := Nat.le_of_lt_succ hkL
    rw [mrOptUniqueIter_def, mrOptIter_succ _ _ _ _ hk, ← mrOptUniqueIter_def,
      ih (hk.trans L.le_succ)]
    simp only [mrOptUniqueIterAux, hk, ↓reduceDIte, mrOptUniqueStep]

/-- Base case `mrOptUniqueIter ... 0 = zBar`. -/
@[simp, grind =]
theorem mrOptUniqueIter_zero : mrOptUniqueIter M L hS hF hF_coerc hpos zBar 0 = zBar :=
  (mrOptUniqueIter_def M L hS hF hF_coerc hpos zBar) ▸ mrOptIter_zero M L zBar _

/-- Recurrence `z^{L,k+1} = z^{L,k} + P_k^L (mrOptUniqueStep ... k hkL)` for `k ≤ L`. -/
@[simp]
theorem mrOptUniqueIter_succ {k : ℕ} (hkL : k ≤ L) :
    mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1) =
      mrOptUniqueIter M L hS hF hF_coerc hpos zBar k +
        M.predIter k L hkL (mrOptUniqueStep M L hS hF hF_coerc hpos zBar k hkL) := by
  rw [mrOptUniqueIter_def, mrOptIter_succ _ _ _ _ hkL]

/-- Every `mrOptUniqueStep` minimizes the corresponding auxiliary objective `F_k`. -/
theorem mrOptUniqueStep_isMinOn (k : ℕ) (hkL : k ≤ L) :
    IsMinOn (mrOptAuxObj M L F (mrOptUniqueIter M L hS hF hF_coerc hpos zBar k) k hkL)
      Set.univ (mrOptUniqueStep M L hS hF hF_coerc hpos zBar k hkL) :=
  (mrOptUniqueIter_eq_aux M L hS hF hF_coerc hpos zBar (hkL.trans L.le_succ)).symm ▸
    mrOptUniqueAuxMin_isMinOn M L hS hF hF_coerc hpos _ k hkL

/-- First-order criticality `fderiv ℝ F_k (ε_*^k) = 0` at every `mrOptUniqueStep`. -/
theorem mrOptUniqueStep_fderiv_eq_zero (k : ℕ) (hkL : k ≤ L) :
    fderiv ℝ (mrOptAuxObj M L F (mrOptUniqueIter M L hS hF hF_coerc hpos zBar k) k hkL)
      (mrOptUniqueStep M L hS hF hF_coerc hpos zBar k hkL) = 0 :=
  fderiv_eq_zero_of_isMinOn (mrOptUniqueStep_isMinOn M L hS hF hF_coerc hpos zBar k hkL)

/-- `mrOptUniqueStep` satisfies `IsMROptMinimizerSeq`. -/
theorem mrOptUniqueIter_isMROptMinimizerSeq :
    IsMROptMinimizerSeq M L F zBar (mrOptUniqueStep M L hS hF hF_coerc hpos zBar) :=
  (isMROptMinimizerSeq_iff M L F zBar _).mpr fun k hkL ↦
    mrOptUniqueStep_isMinOn M L hS hF hF_coerc hpos zBar k hkL

/-- Each unique MR/OPT iterate `z^{L,k+1}` minimizes `F` over `Ξ_k`. -/
theorem mrOptUniqueIter_isMinOn_approxSpace {k : ℕ} (hkL : k ≤ L) :
    IsMinOn F (mrOptApproxSpace M L (mrOptUniqueIter M L hS hF hF_coerc hpos zBar k) k hkL)
      (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1)) :=
  mrOptUniqueIter_def M L hS hF hF_coerc hpos zBar ▸ mrOptIter_isMinOn_approxSpace M L
    (mrOptUniqueIter_isMROptMinimizerSeq M L hS hF hF_coerc hpos zBar) hkL

/-- Global optimality of the final unique MR/OPT iterate `z^{L,L+1}`. -/
theorem mrOptUniqueIter_last_isMin :
    IsMinOn F Set.univ (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (L + 1)) :=
  mrOptUniqueIter_def M L hS hF hF_coerc hpos zBar ▸ mrOptIter_last_isMin M L
    (mrOptUniqueIter_isMROptMinimizerSeq M L hS hF hF_coerc hpos zBar)

private lemma mrOptUniqueStep_eq_of_iter {step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ}
    (hmin : IsMROptMinimizerSeq M L F zBar step) {k : ℕ} (hkL : k ≤ L)
    (hzk : mrOptIter M L zBar step k = mrOptUniqueIter M L hS hF hF_coerc hpos zBar k) :
    step k hkL = mrOptUniqueStep M L hS hF hF_coerc hpos zBar k hkL :=
  (strictConvexOn_of_hessianPosDef (mrOptAuxObj_contDiff M L hF _ k hkL)
    (mrOptAuxObj_hessianPosDef M L hS hF hpos _ hkL)).eq_of_isMinOn
    (by simpa only [← hzk] using (isMROptMinimizerSeq_iff M L F zBar step).mp hmin k hkL)
    (mrOptUniqueStep_isMinOn M L hS hF hF_coerc hpos zBar k hkL) (mem_univ _) (mem_univ _)

/-- Uniqueness of every iterate `z^{L,k}` (first sentence of ). -/
theorem mrOptUniqueIter_eq_of_isMROptMinimizerSeq
    {step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ} (hmin : IsMROptMinimizerSeq M L F zBar step)
    {k : ℕ} (hkL : k ≤ L + 1) :
    mrOptIter M L zBar step k = mrOptUniqueIter M L hS hF hF_coerc hpos zBar k := by
  induction k with
  | zero => rw [mrOptIter_zero, mrOptUniqueIter_zero]
  | succ k ih =>
    have hkL' : k ≤ L := Nat.le_of_lt_succ hkL
    rw [mrOptIter_succ M L zBar step hkL', mrOptUniqueIter_succ, ih (hkL'.trans L.le_succ),
      mrOptUniqueStep_eq_of_iter M L hS hF hF_coerc hpos zBar hmin hkL'
        (ih (hkL'.trans L.le_succ))]

/-- Uniqueness of every step `ε_*^k` (`k ≤ L`, first sentence of ). -/
theorem mrOptUniqueStep_eq_of_isMROptMinimizerSeq
    {step : (k : ℕ) → k ≤ L → Fin (M.dim k) → ℝ} (hmin : IsMROptMinimizerSeq M L F zBar step)
    {k : ℕ} (hkL : k ≤ L) : step k hkL = mrOptUniqueStep M L hS hF hF_coerc hpos zBar k hkL :=
  mrOptUniqueStep_eq_of_iter M L hS hF hF_coerc hpos zBar hmin hkL
    (mrOptUniqueIter_eq_of_isMROptMinimizerSeq M L hS hF hF_coerc hpos zBar hmin
      (hkL.trans L.le_succ))

end UniqueIter

/-! ### Technical Hessian Comparison Lemma -/

/-- Second-order Taylor expansion around a critical point `xA`:
`F x - F xA = (1 / 2) * TauCeti.hessianQuadraticForm F ξ (x - xA)` for some `ξ ∈ A`. -/
theorem exists_eq_half_hessianQuadraticForm_of_fderiv_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    {A : Set E} (hA_conv : Convex ℝ A) {xA x : E} (hxA : xA ∈ A) (hx : x ∈ A)
    (hcrit : fderiv ℝ F xA = 0) :
    ∃ ξ ∈ A, F x - F xA = (1 / 2 : ℝ) * TauCeti.hessianQuadraticForm F ξ (x - xA) := by
  rcases eq_or_ne x xA with rfl | hne
  · exact ⟨x, hx, by simp⟩
  let φ : ℝ → ℝ := fun t ↦ F (xA + t • (x - xA))
  have hφ_cd : ContDiff ℝ (1 + 1 : ℕ) φ :=
    hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨t, ht, htaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := φ) (x₀ := (0 : ℝ))
    (x := (1 : ℝ)) zero_ne_one hφ_cd.contDiffOn
  have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 := by simpa only [uIoo_of_le zero_le_one] using ht
  have hd0 : iteratedDerivWithin 1 φ (uIcc (0 : ℝ) 1) 0 = 0 := by
    have hdiff : DifferentiableAt ℝ φ 0 := (hF.differentiable (by norm_num) _).comp 0
      ((differentiableAt_id.smul_const (x - xA)).const_add xA)
    rw [iteratedDerivWithin_one, uIcc_of_le zero_le_one, hdiff.hasDerivAt.hasDerivWithinAt
        |>.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)),
      hdiff.hasDerivAt.deriv, (hF.differentiable (by norm_num) _).deriv_comp_add_smul]
    simp [hcrit]
  have hd2 : iteratedDeriv (1 + 1) φ t =
      TauCeti.hessianQuadraticForm F (xA + t • (x - xA)) (x - xA) := by
    rw [show (1 + 1 : ℕ) = 2 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      ContDiffAt.deriv_deriv_comp_add_smul hF.contDiffAt, TauCeti.hessianQuadraticForm_apply]
  refine ⟨xA + t • (x - xA), ?_, ?_⟩
  · rw [show xA + t • (x - xA) = (1 - t) • xA + t • x by rw [sub_smul, one_smul, smul_sub]; abel]
    exact hA_conv hxA hx (sub_nonneg.mpr ht_Ioo.2.le) ht_Ioo.1.le (by ring)
  · rw [show φ 1 = F x by simp [φ], show taylorWithinEval φ 1 (uIcc (0 : ℝ) 1) 0 1 = F xA by
        rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one, hd0]; simp [φ],
      hd2] at htaylor
    rw [htaylor]; norm_num [Nat.factorial]; ring

/-- Explicit Rayleigh-quotient form of Lemma :
`‖xA - xB‖ ≤ Real.sqrt (ρ_max / ρ_min) * Metric.infDist xA B`. -/
theorem hessian_bound_lemma_explicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) {A B : Set E} (hA_conv : Convex ℝ A) {xA xB : E}
    (hxA : xA ∈ A) (hcrit : fderiv ℝ F xA = 0) (hBA : B ⊆ A) (hB_ne : B.Nonempty) (hxB : xB ∈ B)
    (hminB : IsMinOn F B xB) {ρ_min ρ_max : ℝ} (hmin_pos : 0 < ρ_min) (hmax_pos : 0 < ρ_max)
    (hray : ∀ ξ ∈ A, ∀ v : E, ρ_min * ‖v‖ ^ 2 ≤ TauCeti.hessianQuadraticForm F ξ v ∧
      TauCeti.hessianQuadraticForm F ξ v ≤ ρ_max * ‖v‖ ^ 2) :
    ‖xA - xB‖ ≤ Real.sqrt (ρ_max / ρ_min) * Metric.infDist xA B := by
  set c : ℝ := Real.sqrt (ρ_max / ρ_min)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hmax_pos hmin_pos)
  obtain ⟨ξB, hξB, hTB⟩ :=
    exists_eq_half_hessianQuadraticForm_of_fderiv_eq_zero hF hA_conv hxA (hBA hxB) hcrit
  have h_all : ∀ w ∈ B, ‖xA - xB‖ ≤ c * dist xA w := fun w hw ↦ by
    obtain ⟨ξw, hξw, hTw⟩ :=
      exists_eq_half_hessianQuadraticForm_of_fderiv_eq_zero hF hA_conv hxA (hBA hw) hcrit
    have h13 : (ρ_min / 2) * ‖xB - xA‖ ^ 2 ≤ (ρ_max / 2) * ‖w - xA‖ ^ 2 := by
      linarith [(hray ξB hξB (xB - xA)).1, sub_le_sub_right (hminB hw) (F xA),
        (hray ξw hξw (w - xA)).2]
    have hsq : ‖xA - xB‖ ^ 2 ≤ (ρ_max / ρ_min) * ‖xA - w‖ ^ 2 := by
      rw [norm_sub_rev xA xB, norm_sub_rev xA w, div_mul_eq_mul_div, le_div_iff₀ hmin_pos]
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_nonneg hmax_pos.le hmin_pos.le),
      Real.sqrt_sq (norm_nonneg _), ← dist_eq_norm xA w] at hsqrt
  exact ((div_le_iff₀ hc_pos).mp ((Metric.le_infDist hB_ne).mpr fun w hw ↦
    (div_le_iff₀ hc_pos).mpr (by simpa only [mul_comm c] using h_all w hw))).trans_eq
    (mul_comm _ _)

/-- Existence of uniform positive Rayleigh bounds `0 < ρ_min ≤ ρ_max` on any nonempty compact set
`A` in a nontrivial finite-dimensional real normed space. -/
theorem hessian_rayleigh_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ ξ : E, (TauCeti.hessianQuadraticForm F ξ).PosDef) {A : Set E}
    (hA_compact : IsCompact A) (hA_ne : A.Nonempty) :
    ∃ ρ_min ρ_max : ℝ, 0 < ρ_min ∧ ρ_min ≤ ρ_max ∧ ∀ ξ ∈ A, ∀ v : E,
      ρ_min * ‖v‖ ^ 2 ≤ TauCeti.hessianQuadraticForm F ξ v ∧
        TauCeti.hessianQuadraticForm F ξ v ≤ ρ_max * ‖v‖ ^ 2 := by
  have hH_cont : Continuous fun p : E × E ↦ TauCeti.hessianQuadraticForm F p.1 p.2 := by
    simp_rw [TauCeti.hessianQuadraticForm_apply]
    exact isBoundedBilinearMap_apply.continuous.comp
      (((contDiff_succ_iff_fderiv.mp hF).2.2.continuous_fderiv_apply one_ne_zero).prodMk
        continuous_snd)
  exact sphere_rayleigh_bounds hA_compact hA_ne hH_cont (fun ξ _ u hu ↦ hpos ξ u hu)
    fun ξ _ t u ↦ by rw [(TauCeti.hessianQuadraticForm F ξ).map_smul, smul_eq_mul, sq]

/-- **Lemma**: for any norm on a finite-dimensional real normed space
`E`, if `F ∈ C²(E, ℝ)` has everywhere positive-definite Hessian and `A` is a compact convex set
containing a critical point `xA`, then there exists a uniform constant `c = c(A, F, ‖·‖) ≥ 1`
such that for every nonempty subset `B ⊆ A` and every minimizer `xB ∈ B` of `F` on `B`,
`‖xA - xB‖ ≤ c * Metric.infDist xA B`. -/
theorem hessian_bound_lemma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ ξ : E, (TauCeti.hessianQuadraticForm F ξ).PosDef) {A : Set E}
    (hA_compact : IsCompact A) (hA_conv : Convex ℝ A) {xA : E} (hxA : xA ∈ A)
    (hcrit : fderiv ℝ F xA = 0) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {B : Set E} {xB : E}, B ⊆ A → B.Nonempty → xB ∈ B →
      IsMinOn F B xB → ‖xA - xB‖ ≤ c * Metric.infDist xA B := by
  by_cases hE : Nontrivial E
  · obtain ⟨ρ_min, ρ_max, hmin_pos, hle, hray⟩ :=
      hessian_rayleigh_bounds hF hpos hA_compact ⟨xA, hxA⟩
    exact ⟨Real.sqrt (ρ_max / ρ_min),
      by rw [Real.one_le_sqrt, one_le_div hmin_pos]; exact hle,
      fun hBA hB_ne hxB hminB ↦ hessian_bound_lemma_explicit hF hA_conv hxA hcrit hBA hB_ne hxB
        hminB hmin_pos (hmin_pos.trans_le hle) hray⟩
  · rw [not_nontrivial_iff_subsingleton] at hE
    refine ⟨1, le_rfl, fun {B xB} _ _ _ _ ↦ ?_⟩
    rw [Subsingleton.elim xA xB, sub_self, norm_zero, one_mul]
    exact Metric.infDist_nonneg

/-- Existence/uniqueness + uniform comparison version of Lemma : there exists
a uniform constant `c = c(A, F, ‖·‖) ≥ 1` such that for every nonempty, compact, convex subset
`B ⊆ A`, `F` has a unique minimizer `xB ∈ B` on `B`, and `‖xA - xB‖ ≤ c * Metric.infDist xA B`. -/
theorem hessian_bound_lemma_argmin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ ξ : E, (TauCeti.hessianQuadraticForm F ξ).PosDef) {A : Set E}
    (hA_compact : IsCompact A) (hA_conv : Convex ℝ A) {xA : E} (hxA : xA ∈ A)
    (hcrit : fderiv ℝ F xA = 0) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {B : Set E}, B ⊆ A → B.Nonempty → IsCompact B → Convex ℝ B →
      ∃! xB : E, xB ∈ B ∧ IsMinOn F B xB ∧ ‖xA - xB‖ ≤ c * Metric.infDist xA B := by
  obtain ⟨c, hc, hbound⟩ := hessian_bound_lemma hF hpos hA_compact hA_conv hxA hcrit
  refine ⟨c, hc, fun {B} hBA hB_ne hB_compact hB_conv ↦ ?_⟩
  obtain ⟨xB, hxB, hminB⟩ := hB_compact.exists_isMinOn hB_ne hF.continuous.continuousOn
  have hstrict : StrictConvexOn ℝ B F :=
    (strictConvexOn_of_hessianPosDef hF hpos).subset (subset_univ B) hB_conv
  exact ⟨xB, ⟨hxB, hminB, hbound hBA hB_ne hxB hminB⟩,
    fun y ⟨hyB, hymin, _⟩ ↦ hstrict.eq_of_isMinOn hymin hminB hyB hxB⟩

end Papers.arxiv_2207_12136
