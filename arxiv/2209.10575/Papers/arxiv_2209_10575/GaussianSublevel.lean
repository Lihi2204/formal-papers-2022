module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v1), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Coercivity and Level Compactness of the Gaussian Log-Likelihood Kernel

This module formalizes Appendix A of Aravkin, Burke, Sholokhov, and Zheng (`arXiv:2209.10575v1`),
establishing spectral coercivity lower bounds and sublevel-set compactness for the Gaussian
quadratic-plus-log-determinant objective
$$f(r, M) = \frac{1}{2}\left(r^T M^{-1} r + \ln \det M\right)$$
on $\mathbb{R}^\iota \times \mathbb{S}_{++}^\iota$, endowed with the $\ell^2$ operator norm on
matrices (`Matrix.Norms.L2Operator`).

## Main declarations

* `Papers.arxiv_2209_10575.gaussianQuadLogDet`: the Gaussian quadratic-plus-log-det kernel
  `gaussianQuadLogDet r M = (1 / 2) * (r ⬝ᵥ M⁻¹ *ᵥ r + Real.log M.det)`.
* `Papers.arxiv_2209_10575.gaussianSublevel`: the lower-bounded sublevel set
  `{(r, M) | M.PosDef ∧ gaussianQuadLogDet r M ≤ ρ ∧ ∀ x, α * ‖x‖ ^ 2 ≤ x ⬝ᵥ M *ᵥ x}`.
* `Papers.arxiv_2209_10575.gaussianQuadLogDet_ge_half_card_mul_log`: uniform lower bound
  `(card ι / 2) * Real.log α ≤ gaussianQuadLogDet r M`.
* `Papers.arxiv_2209_10575.gaussianQuadLogDet_ge_half_log_norm_add`: spectral norm coercivity
  bound `(1 / 2) * Real.log ‖M‖ + ((card ι - 1) / 2) * Real.log α ≤ gaussianQuadLogDet r M`.
* `Papers.arxiv_2209_10575.gaussianQuadLogDet_ge_half_log_norm_sq_div_add`: residual norm
  coercivity bound
  `(1 / 2) * (1 + Real.log (‖r‖ ^ 2 / card ι)) + ((card ι - 1) / 2) * Real.log α ≤
  gaussianQuadLogDet r M` for `r ≠ 0`.
* `Papers.arxiv_2209_10575.continuousOn_gaussianQuadLogDet`: continuity of `gaussianQuadLogDet`
  on pairs with positive-definite matrix component.
* `Papers.arxiv_2209_10575.isClosed_gaussianSublevel`,
  `Papers.arxiv_2209_10575.isBounded_gaussianSublevel`, and
  `Papers.arxiv_2209_10575.isCompact_gaussianSublevel`: closedness, boundedness, and compactness
  of `gaussianSublevel ρ α` for `0 < α`.

## Source correspondence

* Appendix A (`\label{adx:basic existence}`), equations `\eqref{eq:key1}`, `\eqref{eq:key2}`,
  and `\eqref{eq:eigbd}`: `gaussianQuadLogDet` and the three `gaussianQuadLogDet_ge_*` bounds.
* Lemma 16 (`\label{lem:levelcompact1}`): `continuousOn_gaussianQuadLogDet`,
  `isClosed_gaussianSublevel`, `isBounded_gaussianSublevel`, and `isCompact_gaussianSublevel`.
-/

@[expose] public section

namespace Papers.arxiv_2209_10575

open Matrix
open scoped Matrix.Norms.L2Operator

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gaussian quadratic-plus-log-determinant kernel
`f(r, M) = (1 / 2) * (rᵀ M⁻¹ r + log (det M))`. -/
noncomputable def gaussianQuadLogDet (r : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * (dotProduct r.ofLp (M⁻¹ *ᵥ r.ofLp) + Real.log M.det)

/-- Unfolding identity for `gaussianQuadLogDet`. -/
theorem gaussianQuadLogDet_def (r : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) :
    gaussianQuadLogDet r M =
      (1 / 2 : ℝ) * (dotProduct r.ofLp (M⁻¹ *ᵥ r.ofLp) + Real.log M.det) :=
  rfl

/-- Sublevel set of `gaussianQuadLogDet` intersected with the uniform positive-definiteness cone
`M ≽ α I` on `EuclideanSpace ℝ ι × Matrix ι ι ℝ`. -/
noncomputable def gaussianSublevel (ρ α : ℝ) :
    Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {p | p.2.PosDef ∧ gaussianQuadLogDet p.1 p.2 ≤ ρ ∧
    ∀ x : EuclideanSpace ℝ ι, α * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (p.2 *ᵥ x.ofLp)}

/-- Unfolding identity for `gaussianSublevel`. -/
theorem gaussianSublevel_def (ρ α : ℝ) :
    gaussianSublevel (ι := ι) ρ α =
      {p : EuclideanSpace ℝ ι × Matrix ι ι ℝ | p.2.PosDef ∧ gaussianQuadLogDet p.1 p.2 ≤ ρ ∧
        ∀ x : EuclideanSpace ℝ ι, α * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (p.2 *ᵥ x.ofLp)} :=
  rfl

/-- Membership characterization for `gaussianSublevel`. -/
@[simp]
theorem mem_gaussianSublevel_iff (ρ α : ℝ) (p : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    p ∈ gaussianSublevel ρ α ↔
      p.2.PosDef ∧ gaussianQuadLogDet p.1 p.2 ≤ ρ ∧
        ∀ x : EuclideanSpace ℝ ι, α * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (p.2 *ᵥ x.ofLp) :=
  Iff.rfl

end Definitions

section SpectralBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eigenvectorUnitary_mul_transpose {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (hM.1.eigenvectorUnitary : Matrix ι ι ℝ) *
      (hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Unitary.mul_star_self_of_mem hM.1.eigenvectorUnitary.2

private lemma eigenvectorUnitary_transpose_mul {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *
      (hM.1.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Unitary.star_mul_self_of_mem hM.1.eigenvectorUnitary.2

private lemma spectral_inv_eq {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    M⁻¹ = (hM.1.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹) *
      (hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  let U : Matrix ι ι ℝ := hM.1.eigenvectorUnitary
  let μ : ι → ℝ := hM.1.eigenvalues
  have hU_mul : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hM
  have hT_mul : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hM
  have hspec : M = U * diagonal μ * Uᵀ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM.1.spectral_theorem
  refine Matrix.inv_eq_right_inv ?_
  calc M * (U * diagonal (fun i ↦ (μ i)⁻¹) * Uᵀ)
      = U * (diagonal μ * ((Uᵀ * U) * diagonal (fun i ↦ (μ i)⁻¹))) * Uᵀ := by
        rw [hspec]
        simp only [Matrix.mul_assoc]
    _ = U * (diagonal μ * diagonal (fun i ↦ (μ i)⁻¹)) * Uᵀ := by
        rw [hT_mul, Matrix.one_mul]
    _ = U * Uᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
        have hdiag : diagonal (fun i ↦ μ i * (μ i)⁻¹) = (1 : Matrix ι ι ℝ) := by
          rw [← Matrix.diagonal_one]
          congr 1
          funext i
          exact mul_inv_cancel₀ (hM.eigenvalues_pos i).ne'
        rw [hdiag, Matrix.mul_one]
    _ = 1 := hU_mul

private lemma gaussianQuadLogDet_eq_sum_eigenvalues (r : EuclideanSpace ℝ ι)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    gaussianQuadLogDet r M =
      (1 / 2 : ℝ) * ∑ i,
        (((hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ r.ofLp) i ^ 2 / hM.1.eigenvalues i +
          Real.log (hM.1.eigenvalues i)) := by
  let U : Matrix ι ι ℝ := hM.1.eigenvectorUnitary
  let μ : ι → ℝ := hM.1.eigenvalues
  let rTilde : ι → ℝ := Uᵀ *ᵥ r.ofLp
  have hquad : dotProduct r.ofLp (M⁻¹ *ᵥ r.ofLp) = ∑ i, rTilde i ^ 2 / μ i := by
    rw [spectral_inv_eq hM]
    calc dotProduct r.ofLp ((U * diagonal (fun i ↦ (μ i)⁻¹) * Uᵀ) *ᵥ r.ofLp)
        = dotProduct r.ofLp (U *ᵥ (diagonal (fun i ↦ (μ i)⁻¹) *ᵥ rTilde)) := by
          simp only [rTilde, ← Matrix.mulVec_mulVec]
      _ = dotProduct (r.ofLp ᵥ* U) (diagonal (fun i ↦ (μ i)⁻¹) *ᵥ rTilde) := by
          rw [Matrix.dotProduct_mulVec]
      _ = dotProduct rTilde (diagonal (fun i ↦ (μ i)⁻¹) *ᵥ rTilde) := by
          rw [← Matrix.mulVec_transpose]
      _ = ∑ i, rTilde i * ((μ i)⁻¹ * rTilde i) := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
      _ = ∑ i, rTilde i ^ 2 / μ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  have hlogdet : Real.log M.det = ∑ i, Real.log (μ i) := by
    rw [hM.1.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne'
  rw [gaussianQuadLogDet_def, hquad, hlogdet, ← Finset.sum_add_distrib]

private lemma sum_sq_eigenvectorUnitary_mulVec (r : EuclideanSpace ℝ ι)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∑ i, ((hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ r.ofLp) i ^ 2 = ‖r‖ ^ 2 := by
  let U : Matrix ι ι ℝ := hM.1.eigenvectorUnitary
  let rTilde : ι → ℝ := Uᵀ *ᵥ r.ofLp
  have hU_mul : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hM
  calc ∑ i, rTilde i ^ 2
      = dotProduct rTilde rTilde := by simp only [dotProduct, sq]
    _ = dotProduct (r.ofLp ᵥ* U) (Uᵀ *ᵥ r.ofLp) := by
        rw [← Matrix.mulVec_transpose]
    _ = dotProduct r.ofLp (U *ᵥ (Uᵀ *ᵥ r.ofLp)) := by
        rw [Matrix.dotProduct_mulVec r.ofLp U (Uᵀ *ᵥ r.ofLp)]
    _ = dotProduct r.ofLp ((U * Uᵀ) *ᵥ r.ofLp) := by
        rw [Matrix.mulVec_mulVec]
    _ = dotProduct r.ofLp r.ofLp := by
        rw [hU_mul, Matrix.one_mulVec]
    _ = ∑ i, ‖r i‖ ^ 2 := by
        simp [dotProduct, sq]
    _ = ‖r‖ ^ 2 := (EuclideanSpace.norm_sq_eq r).symm

private lemma le_eigenvalues_of_forall_quad {M : Matrix ι ι ℝ} (hM : M.PosDef) {α : ℝ}
    (hquad : ∀ x : EuclideanSpace ℝ ι, α * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (M *ᵥ x.ofLp)) (i : ι) :
    α ≤ hM.1.eigenvalues i := by
  let x := hM.1.eigenvectorBasis i
  have hx_norm : ‖x‖ = 1 := hM.1.eigenvectorBasis.norm_eq_one i
  have hx_quad : dotProduct x.ofLp (M *ᵥ x.ofLp) = hM.1.eigenvalues i := by
    have hmul : M *ᵥ x.ofLp = hM.1.eigenvalues i • x.ofLp := by
      simpa [x] using hM.1.mulVec_eigenvectorBasis i
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct x.ofLp x.ofLp = 1 := by
      have hsq : dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
        simpa [dotProduct, sq] using (EuclideanSpace.norm_sq_eq x).symm
      rw [hsq, hx_norm, one_pow]
    rw [hdot, mul_one]
  have h := hquad x
  rw [hx_norm, one_pow, mul_one, hx_quad] at h
  exact h

private lemma log_le_eig_term (r : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {α : ℝ} (hα : 0 < α)
    (hquad : ∀ x : EuclideanSpace ℝ ι, α * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (M *ᵥ x.ofLp)) (i : ι) :
    Real.log α ≤
      ((hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ r.ofLp) i ^ 2 / hM.1.eigenvalues i +
        Real.log (hM.1.eigenvalues i) := by
  have h1 : 0 ≤ ((hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ r.ofLp) i ^ 2 /
      hM.1.eigenvalues i :=
    div_nonneg (sq_nonneg _) (hM.eigenvalues_pos i).le
  have h2 : Real.log α ≤ Real.log (hM.1.eigenvalues i) :=
    Real.log_le_log hα (le_eigenvalues_of_forall_quad hM hquad i)
  linarith

private lemma card_sub_one_mul_log_le_sum_erase [Nonempty ι] (r : EuclideanSpace ℝ ι)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {α : ℝ} (hα : 0 < α)
    (hquad : ∀ x : EuclideanSpace ℝ ι, α * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (M *ᵥ x.ofLp)) (i₀ : ι) :
    ((Fintype.card ι : ℝ) - 1) * Real.log α ≤
      ∑ i ∈ Finset.univ.erase i₀,
        (((hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ r.ofLp) i ^ 2 / hM.1.eigenvalues i +
          Real.log (hM.1.eigenvalues i)) := by
  have hcard : ((Finset.univ.erase i₀ : Finset ι).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  calc ((Fintype.card ι : ℝ) - 1) * Real.log α
      = ∑ _i ∈ Finset.univ.erase i₀, Real.log α := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ i ∈ Finset.univ.erase i₀,
        (((hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ r.ofLp) i ^ 2 / hM.1.eigenvalues i +
          Real.log (hM.1.eigenvalues i)) :=
      Finset.sum_le_sum fun i _ ↦ log_le_eig_term r hM hα hquad i

/-- Uniform spectral lower bound on `gaussianQuadLogDet` when `M ≽ α I` with `α > 0`. -/
theorem gaussianQuadLogDet_ge_half_card_mul_log {r : EuclideanSpace ℝ ι} {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {α : ℝ} (hα : 0 < α)
    (hquad : ∀ x : EuclideanSpace ℝ ι, α * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (M *ᵥ x.ofLp)) :
    (Fintype.card ι : ℝ) / 2 * Real.log α ≤ gaussianQuadLogDet r M := by
  rw [gaussianQuadLogDet_eq_sum_eigenvalues r hM]
  have hsum : (Fintype.card ι : ℝ) * Real.log α ≤
      ∑ i : ι, (((hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ r.ofLp) i ^ 2 /
        hM.1.eigenvalues i + Real.log (hM.1.eigenvalues i)) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ log_le_eig_term r hM hα hquad i
  calc (Fintype.card ι : ℝ) / 2 * Real.log α
      = (1 / 2 : ℝ) * ((Fintype.card ι : ℝ) * Real.log α) := by ring
    _ ≤ (1 / 2 : ℝ) * ∑ i : ι,
        (((hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ r.ofLp) i ^ 2 / hM.1.eigenvalues i +
          Real.log (hM.1.eigenvalues i)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)

/-- Coercivity lower bound on `gaussianQuadLogDet` in terms of the Euclidean operator norm `‖M‖`
when `ι` is nonempty and `M ≽ α I` with `α > 0`. -/
theorem gaussianQuadLogDet_ge_half_log_norm_add [Nonempty ι] {r : EuclideanSpace ℝ ι}
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {α : ℝ} (hα : 0 < α)
    (hquad : ∀ x : EuclideanSpace ℝ ι, α * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (M *ᵥ x.ofLp)) :
    (1 / 2 : ℝ) * Real.log ‖M‖ + ((Fintype.card ι : ℝ) - 1) / 2 * Real.log α ≤
      gaussianQuadLogDet r M := by
  rw [gaussianQuadLogDet_eq_sum_eigenvalues r hM]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let i₀ : ι := e ⟨0, Fintype.card_pos⟩
  have hnorm : ‖M‖ = hM.1.eigenvalues i₀ := by
    rw [hM.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
    simp [Matrix.IsHermitian.eigenvalues, i₀, e]
  have hi₀ : Real.log ‖M‖ ≤
      ((hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ r.ofLp) i₀ ^ 2 / hM.1.eigenvalues i₀ +
        Real.log (hM.1.eigenvalues i₀) := by
    rw [hnorm]
    have h1 : 0 ≤ ((hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ r.ofLp) i₀ ^ 2 /
        hM.1.eigenvalues i₀ :=
      div_nonneg (sq_nonneg _) (hM.eigenvalues_pos i₀).le
    linarith
  have herase := card_sub_one_mul_log_le_sum_erase r hM hα hquad i₀
  have hsum : Real.log ‖M‖ + ((Fintype.card ι : ℝ) - 1) * Real.log α ≤
      ∑ i : ι, (((hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ r.ofLp) i ^ 2 /
        hM.1.eigenvalues i + Real.log (hM.1.eigenvalues i)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    exact add_le_add hi₀ herase
  calc (1 / 2 : ℝ) * Real.log ‖M‖ + ((Fintype.card ι : ℝ) - 1) / 2 * Real.log α
      = (1 / 2 : ℝ) * (Real.log ‖M‖ + ((Fintype.card ι : ℝ) - 1) * Real.log α) := by ring
    _ ≤ (1 / 2 : ℝ) * ∑ i : ι,
        (((hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ r.ofLp) i ^ 2 / hM.1.eigenvalues i +
          Real.log (hM.1.eigenvalues i)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)

private lemma one_add_log_sq_le_div_add_log {a ω : ℝ} (ha : a ≠ 0) (hω : 0 < ω) :
    1 + Real.log (a ^ 2) ≤ a ^ 2 / ω + Real.log ω := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hx : 0 < a ^ 2 / ω := div_pos ha2 hω
  have hlog := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div ha2.ne' hω.ne'] at hlog
  linarith

/-- Coercivity lower bound on `gaussianQuadLogDet` in terms of `‖r‖ ^ 2 / card ι` when `ι` is
nonempty, `r ≠ 0`, and `M ≽ α I` with `α > 0`. -/
theorem gaussianQuadLogDet_ge_half_log_norm_sq_div_add [Nonempty ι] {r : EuclideanSpace ℝ ι}
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {α : ℝ} (hα : 0 < α)
    (hquad : ∀ x : EuclideanSpace ℝ ι, α * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (M *ᵥ x.ofLp))
    (hr : r ≠ 0) :
    (1 / 2 : ℝ) * (1 + Real.log (‖r‖ ^ 2 / Fintype.card ι)) +
        ((Fintype.card ι : ℝ) - 1) / 2 * Real.log α ≤
      gaussianQuadLogDet r M := by
  rw [gaussianQuadLogDet_eq_sum_eigenvalues r hM]
  let rTilde : ι → ℝ := (hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ r.ofLp
  have hsum_sq : ∑ i, rTilde i ^ 2 = ‖r‖ ^ 2 := sum_sq_eigenvectorUnitary_mulVec r hM
  have hex : ∃ i₁ : ι, ‖r‖ ^ 2 / (Fintype.card ι : ℝ) ≤ rTilde i₁ ^ 2 := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i (_ : i ∈ Finset.univ) ↦ hlt i)
    have hcard_pos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos]
      at hsum_lt
    linarith [hsum_sq]
  obtain ⟨i₁, hi₁_sq⟩ := hex
  have hr_pos : 0 < ‖r‖ ^ 2 / (Fintype.card ι : ℝ) := by
    have hr_norm : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hi₁_ne : rTilde i₁ ≠ 0 := by
    intro h0
    rw [h0] at hi₁_sq
    norm_num at hi₁_sq
    linarith
  have hi₁ : 1 + Real.log (‖r‖ ^ 2 / (Fintype.card ι : ℝ)) ≤
      rTilde i₁ ^ 2 / hM.1.eigenvalues i₁ + Real.log (hM.1.eigenvalues i₁) := by
    have hlog_le : Real.log (‖r‖ ^ 2 / (Fintype.card ι : ℝ)) ≤ Real.log (rTilde i₁ ^ 2) :=
      Real.log_le_log hr_pos hi₁_sq
    have hkey := one_add_log_sq_le_div_add_log hi₁_ne (hM.eigenvalues_pos i₁)
    linarith
  have herase := card_sub_one_mul_log_le_sum_erase r hM hα hquad i₁
  have hsum : 1 + Real.log (‖r‖ ^ 2 / (Fintype.card ι : ℝ)) +
      ((Fintype.card ι : ℝ) - 1) * Real.log α ≤
      ∑ i : ι, (rTilde i ^ 2 / hM.1.eigenvalues i + Real.log (hM.1.eigenvalues i)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
    exact add_le_add hi₁ herase
  calc (1 / 2 : ℝ) * (1 + Real.log (‖r‖ ^ 2 / (Fintype.card ι : ℝ))) +
        ((Fintype.card ι : ℝ) - 1) / 2 * Real.log α
      = (1 / 2 : ℝ) * (1 + Real.log (‖r‖ ^ 2 / (Fintype.card ι : ℝ)) +
          ((Fintype.card ι : ℝ) - 1) * Real.log α) := by ring
    _ ≤ (1 / 2 : ℝ) * ∑ i : ι,
        (rTilde i ^ 2 / hM.1.eigenvalues i + Real.log (hM.1.eigenvalues i)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)

end SpectralBounds

section TopologyAndCompactness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuity of `gaussianQuadLogDet` on the locus where the matrix argument is positive
definite. -/
theorem continuousOn_gaussianQuadLogDet :
    ContinuousOn
      (fun p : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ gaussianQuadLogDet p.1 p.2)
      {p | p.2.PosDef} := by
  intro p hp
  have hp_posDef : p.2.PosDef := hp
  have hdet_ne : p.2.det ≠ 0 := hp_posDef.det_pos.ne'
  have hofLp : ContinuousAt (fun q : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ q.1.ofLp) p :=
    ((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp continuous_fst).continuousAt
  have hinv : ContinuousAt (fun q : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ q.2⁻¹) p :=
    continuous_snd.continuousAt.matrix_inv hdet_ne
  have hlog : ContinuousAt (fun q : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ Real.log q.2.det) p :=
    Filter.Tendsto.comp (Real.continuousAt_log hdet_ne)
      ((Continuous.matrix_det continuous_snd).continuousAt (x := p))
  have hk : Continuous
      (fun z : (ι → ℝ) × Matrix ι ι ℝ × ℝ ↦
        (1 / 2 : ℝ) * (dotProduct z.1 (z.2.1 *ᵥ z.1) + z.2.2)) := by
    refine continuous_const.mul ((Continuous.dotProduct continuous_fst ?_).add
      (continuous_snd.comp continuous_snd))
    exact Continuous.matrix_mulVec (continuous_fst.comp continuous_snd) continuous_fst
  have hfull : ContinuousAt
      (fun q : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ gaussianQuadLogDet q.1 q.2) p := by
    simp only [gaussianQuadLogDet_def]
    exact Filter.Tendsto.comp
      (f := fun q : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ (q.1.ofLp, q.2⁻¹, Real.log q.2.det))
      (hk.continuousAt (x := (p.1.ofLp, p.2⁻¹, Real.log p.2.det)))
      (hofLp.prodMk (hinv.prodMk hlog))
  exact hfull.continuousWithinAt

/-- For `α > 0`, every sublevel set `gaussianSublevel ρ α` is closed in
`EuclideanSpace ℝ ι × Matrix ι ι ℝ`. -/
theorem isClosed_gaussianSublevel (ρ α : ℝ) (hα : 0 < α) :
    IsClosed (gaussianSublevel (ι := ι) ρ α) := by
  let S : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
    {p | p.2.IsHermitian ∧
      ∀ x : EuclideanSpace ℝ ι, α * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (p.2 *ᵥ x.ofLp)}
  have hS_closed : IsClosed S := by
    have hHerm : IsClosed {p : EuclideanSpace ℝ ι × Matrix ι ι ℝ | p.2.IsHermitian} := by
      have hconj : Continuous (fun p : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ p.2ᴴ) :=
        continuous_snd.matrix_conjTranspose
      exact isClosed_eq hconj continuous_snd
    have hQuad : IsClosed
        {p : EuclideanSpace ℝ ι × Matrix ι ι ℝ |
          ∀ x : EuclideanSpace ℝ ι, α * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (p.2 *ᵥ x.ofLp)} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
      exact Continuous.dotProduct continuous_const
        (Continuous.matrix_mulVec continuous_snd continuous_const)
    exact hHerm.inter hQuad
  have hS_posDef : S ⊆ {p : EuclideanSpace ℝ ι × Matrix ι ι ℝ | p.2.PosDef} := by
    intro p hp
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hp.1, fun y hy ↦ ?_⟩
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 y
    have hx_ne : x ≠ 0 := fun h ↦ hy (congrArg WithLp.ofLp h)
    have hx_pos : 0 < α * ‖x‖ ^ 2 := mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hx_ne))
    simpa [x] using lt_of_lt_of_le hx_pos (hp.2 x)
  have heq : gaussianSublevel (ι := ι) ρ α =
      S ∩ (fun p : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ gaussianQuadLogDet p.1 p.2) ⁻¹'
        Set.Iic ρ := by
    ext p
    simp only [mem_gaussianSublevel_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_preimage, Set.mem_Iic, S]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1.1, h3⟩, h2⟩,
      fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨hS_posDef ⟨h1, h3⟩, h2, h3⟩⟩
  rw [heq]
  exact (continuousOn_gaussianQuadLogDet.mono hS_posDef).preimage_isClosed_of_isClosed
    hS_closed isClosed_Iic

private lemma gaussianSublevel_norm_bounds (ρ α : ℝ) (hα : 0 < α) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ p ∈ gaussianSublevel (ι := ι) ρ α, ‖p.1‖ ≤ C₁ ∧ ‖p.2‖ ≤ C₂ := by
  by_cases hne : Nonempty ι
  · let : Nonempty ι := hne
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    let cα : ℝ := ((Fintype.card ι : ℝ) - 1) / 2 * Real.log α
    let C₁ : ℝ := Real.sqrt ((Fintype.card ι : ℝ) * Real.exp (2 * (ρ - cα) - 1))
    let C₂ : ℝ := Real.exp (2 * (ρ - cα))
    refine ⟨C₁, C₂, Real.sqrt_nonneg _, (Real.exp_pos _).le, fun p hp ↦ ?_⟩
    rw [mem_gaussianSublevel_iff] at hp
    rcases hp with ⟨hposDef, hle, hquad⟩
    refine ⟨?_, ?_⟩
    · by_cases hr0 : p.1 = 0
      · rw [hr0, norm_zero]
        exact Real.sqrt_nonneg _
      · have hbd := gaussianQuadLogDet_ge_half_log_norm_sq_div_add hposDef hα hquad hr0
        have hlog_le : Real.log (‖p.1‖ ^ 2 / (Fintype.card ι : ℝ)) ≤ 2 * (ρ - cα) - 1 := by
          dsimp only [cα]
          linarith
        have hdiv_pos : 0 < ‖p.1‖ ^ 2 / (Fintype.card ι : ℝ) := by
          have hr_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hr0
          positivity
        have hdiv_le : ‖p.1‖ ^ 2 / (Fintype.card ι : ℝ) ≤ Real.exp (2 * (ρ - cα) - 1) := by
          rw [← Real.exp_log hdiv_pos]
          exact Real.exp_le_exp.mpr hlog_le
        have hsq_le : ‖p.1‖ ^ 2 ≤ (Fintype.card ι : ℝ) * Real.exp (2 * (ρ - cα) - 1) :=
          (div_le_iff₀' hcard_pos).mp hdiv_le
        exact Real.le_sqrt_of_sq_le hsq_le
    · have hbd := gaussianQuadLogDet_ge_half_log_norm_add (r := p.1) hposDef hα hquad
      have hlog_le : Real.log ‖p.2‖ ≤ 2 * (ρ - cα) := by
        dsimp only [cα]
        linarith
      have hM_pos : 0 < ‖p.2‖ := by
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
        rw [hposDef.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
        simpa [Matrix.IsHermitian.eigenvalues, e] using
          hposDef.eigenvalues_pos (e ⟨0, Fintype.card_pos⟩)
      rw [← Real.exp_log hM_pos]
      exact Real.exp_le_exp.mpr hlog_le
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨0, 0, le_rfl, le_rfl, fun p _ ↦ ?_⟩
    have hp0 : p = 0 := Subsingleton.elim p 0
    simp [hp0]

/-- For `α > 0`, every sublevel set `gaussianSublevel ρ α` is bounded in
`EuclideanSpace ℝ ι × Matrix ι ι ℝ` (with the `ℓ²` operator norm on matrices). -/
theorem isBounded_gaussianSublevel (ρ α : ℝ) (hα : 0 < α) :
    Bornology.IsBounded (gaussianSublevel (ι := ι) ρ α) := by
  rw [isBounded_iff_forall_norm_le]
  obtain ⟨C₁, C₂, _, _, hbd⟩ := gaussianSublevel_norm_bounds (ι := ι) ρ α hα
  refine ⟨max C₁ C₂, fun p hp ↦ ?_⟩
  rw [Prod.norm_def]
  exact max_le ((hbd p hp).1.trans (le_max_left C₁ C₂)) ((hbd p hp).2.trans (le_max_right C₁ C₂))

/-- Level compactness: for every `ρ : ℝ` and `α > 0`, the sublevel set
`gaussianSublevel ρ α` is compact in `EuclideanSpace ℝ ι × Matrix ι ι ℝ`. -/
theorem isCompact_gaussianSublevel (ρ α : ℝ) (hα : 0 < α) :
    IsCompact (gaussianSublevel (ι := ι) ρ α) := by
  obtain ⟨C₁, C₂, _, _, hbd⟩ := gaussianSublevel_norm_bounds (ι := ι) ρ α hα
  have hsub : gaussianSublevel (ι := ι) ρ α ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ ι) C₁ ×ˢ
        (Metric.closedBall (0 : ℝ) C₂).matrix := by
    intro p hp
    refine ⟨mem_closedBall_zero_iff.mpr (hbd p hp).1, fun i j ↦ mem_closedBall_zero_iff.mpr ?_⟩
    exact (Matrix.norm_apply_le_l2_opNorm p.2 i j).trans (hbd p hp).2
  exact ((isCompact_closedBall (0 : EuclideanSpace ℝ ι) C₁).prod
    (isCompact_closedBall (0 : ℝ) C₂).matrix).of_isClosed_subset
    (isClosed_gaussianSublevel ρ α hα) hsub

end TopologyAndCompactness

section ErrataDisproof

/-- Counterexample refuting the unadjusted `\eqref{eq:eigbd}` lower bound (omitting the `1 / 2`
factor on `\ln ‖M‖`) at `n = 1, r = 0, M = [e^2], α = 1`. -/
theorem not_gaussianQuadLogDet_ge_log_norm_add :
    ¬ ∀ (n : ℕ) [NeZero n] (r : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ),
      M.PosDef → ∀ (α : ℝ), 0 < α →
      (∀ x : EuclideanSpace ℝ (Fin n), α * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (M *ᵥ x.ofLp)) →
      Real.log ‖M‖ + ((Fintype.card (Fin n) : ℝ) - 1) / 2 * Real.log α ≤
        gaussianQuadLogDet r M := by
  intro hall
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ Real.exp 2
  have hM : M.PosDef := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [M]
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
      have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) =
          Real.exp 2 * x 0 ^ 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp [Finsupp.sum_fintype, M]
        ring
      rw [hsum]
      exact mul_pos (Real.exp_pos 2) (sq_pos_iff.mpr hx0)
  have hM_smul : M = (Real.exp 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [M]
  have hquad : ∀ x : EuclideanSpace ℝ (Fin 1),
      1 * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (M *ᵥ x.ofLp) := fun x ↦ by
    have hnorm : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [sq_abs]
    have hdot : dotProduct x.ofLp (M *ᵥ x.ofLp) = Real.exp 2 * x.ofLp 0 ^ 2 := by
      simp [M, dotProduct, Matrix.mulVec_diagonal]; ring
    rw [hnorm, hdot, one_mul]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by norm_num))
  have hle := hall 1 (0 : EuclideanSpace ℝ (Fin 1)) M hM 1 one_pos hquad
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    refine le_antisymm Matrix.l2_opNorm_one_le ?_
    simp
  have hnormM : ‖M‖ = Real.exp 2 := by
    rw [hM_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos 2).le, hnorm1, mul_one]
  have hf : gaussianQuadLogDet (0 : EuclideanSpace ℝ (Fin 1)) M = 1 := by
    have hdet : M.det = Real.exp 2 := by simp [M]
    rw [gaussianQuadLogDet_def, hdet, Real.log_exp]
    simp [dotProduct]
  rw [hnormM, Real.log_exp, Fintype.card_fin, Nat.cast_one, sub_self, zero_div, zero_mul,
    add_zero, hf] at hle
  linarith

end ErrataDisproof

end Papers.arxiv_2209_10575
