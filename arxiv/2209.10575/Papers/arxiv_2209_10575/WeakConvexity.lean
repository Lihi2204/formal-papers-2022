module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v2), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2209_10575.LikelihoodDerivatives
public import Papers.arxiv_2209_10575.LogBarrier
public import Papers.arxiv_2209_10575.Model

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Weak Convexity of the LME Log-Likelihood and Strong Convexity of the Relaxed Inner Objective

Formalization under standard Lean axioms of the spectral weak-convexity threshold
$\bar\eta = m \nu$, Hadamard Schur-product bounds, positive semidefiniteness of the shifted
Hessian, lower semicontinuity, joint epigraph convexity, and $(\eta - \bar\eta)$-strong convexity
of the relaxed inner objective $\mathcal{L}_{\eta,\mu}$ for diagonal-covariance linear
mixed-effects (LME) models (Aravkin, Burke, Sholokhov, and Zheng, `arXiv:2209.10575v2`).

## Main declarations

- **Spectral weak-convexity constants**: `nuGroup`, `nuGroup_def`, `nuGroup_of_pos`,
  `nuGroup_of_zero`, `nuGroup_nonneg`, `weakConvexityNu`, `weakConvexityNu_def`,
  `weakConvexityNu_of_zero`, `weakConvexityNu_nonneg`, `nuGroup_le_weakConvexityNu`,
  `weakConvexityBarEta`, `weakConvexityBarEta_def`, `weakConvexityBarEta_nonneg`,
  `sum_nuGroup_le_weakConvexityBarEta`.
- **Hadamard and covariance quadratic bounds**: `posSemidef_hadamard_sq_le`,
  `quad_inv_le_inv_min_mul_quad`, `quad_transpose_mul_omegaDiag_inv_mul_le`.
- **Shifted Hessian positivity**: `posSemidef_hessLmeDiagNegLogLik_add_barEta`,
  `posSemidef_hessLmeDiagNegLogLik_add_barEta_one`,
  `mul_dotProduct_le_hessLmeDiagNegLogLik_add_eta`, `posDef_hessLmeDiagNegLogLik_add_eta`.
- **Relaxed inner objective and strong convexity**: `relaxedInnerObj`, `relaxedInnerObj_def`,
  `relaxedInnerObj_ne_bot`, `relaxedInnerObj_eq_coe_of_zero`, `relaxedInnerObj_eq_coe_of_pos`,
  `relaxedInnerObj_eq_top_of_zero`, `relaxedInnerObj_eq_top_of_pos`,
  `relaxedInnerObj_eq_top_of_neg`, `lowerSemicontinuous_relaxedInnerObj`,
  `strongConvexOn_lmeDiagNegLogLik`, `strongConvexOn_couplingQuad`,
  `strongConvexOn_lmeDiagNegLogLik_add_couplingQuad`,
  `convexOn_lmeDiagNegLogLik_add_couplingQuad`,
  `strictConvexOn_lmeDiagNegLogLik_add_couplingQuad`, `convex_epigraph_relaxedInnerObj`,
  `relaxedInnerObj_strongConvex_firstOrder`, `exists_weakConvexity_witness`.

## Source correspondence

Read against `FS-Theory.tex` (`arXiv:2209.10575v2`):

- Section 3 (`\label{sec:relax}`, `\eqref{eq:LLlam}`): `relaxedInnerObj`.
- Section 5.1 (`\label{lem:LL weak cvx}`, `\eqref{eq:psd for LL}`, `\eqref{eq:nu}`,
  `\eqref{eq:blam1}`): `nuGroup`, `weakConvexityNu`, `weakConvexityBarEta`,
  `posSemidef_hadamard_sq_le`, `quad_transpose_mul_omegaDiag_inv_mul_le`,
  `posSemidef_hessLmeDiagNegLogLik_add_barEta`, `posDef_hessLmeDiagNegLogLik_add_eta`,
  `strongConvexOn_lmeDiagNegLogLik_add_couplingQuad`,
  `convexOn_lmeDiagNegLogLik_add_couplingQuad`, `convex_epigraph_relaxedInnerObj`,
  `relaxedInnerObj_strongConvex_firstOrder`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped Topology ComplexOrder Matrix.Norms.L2Operator RealInnerProductSpace

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

/-! ### Spectral Weak-Convexity Constants -/

section WeakConvexityConstants

/-- Groupwise weak-convexity threshold
$\nu_i := \frac{1}{2} \mu_{\min}(\Lambda_i)^{-2} \|Z_i\|_{2\to 2}^4$, set to `0` when the
group observation count `n i` vanishes. -/
noncomputable def nuGroup {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) (i : Fin m) : ℝ :=
  if hn : 0 < n i then
    let _ : Nonempty (Fin (n i)) := ⟨⟨0, hn⟩⟩
    (1 / 2 : ℝ) * (minEigenvalue (Λ i) (hΛ i))⁻¹ ^ 2 * ‖Z i‖ ^ 4
  else 0

/-- Definitional unfolding of `nuGroup`. -/
theorem nuGroup_def {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) (i : Fin m) :
    nuGroup n Z Λ hΛ i =
      if hn : 0 < n i then
        let _ : Nonempty (Fin (n i)) := ⟨⟨0, hn⟩⟩
        (1 / 2 : ℝ) * (minEigenvalue (Λ i) (hΛ i))⁻¹ ^ 2 * ‖Z i‖ ^ 4
      else 0 := by rfl

/-- Evaluation of `nuGroup` when `0 < n i`. -/
theorem nuGroup_of_pos {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) {i : Fin m} (hn : 0 < n i) :
    nuGroup n Z Λ hΛ i =
      let _ : Nonempty (Fin (n i)) := ⟨⟨0, hn⟩⟩
      (1 / 2 : ℝ) * (minEigenvalue (Λ i) (hΛ i))⁻¹ ^ 2 * ‖Z i‖ ^ 4 := by
  rw [nuGroup_def]; split_ifs; rfl

/-- Evaluation of `nuGroup` when `n i = 0`. -/
@[simp, grind =]
theorem nuGroup_of_zero {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) {i : Fin m} (hn : n i = 0) :
    nuGroup n Z Λ hΛ i = 0 := by
  rw [nuGroup_def]; split_ifs <;> [omega; rfl]

/-- Nonnegativity of `nuGroup`. -/
theorem nuGroup_nonneg {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) (i : Fin m) :
    0 ≤ nuGroup n Z Λ hΛ i := by
  rw [nuGroup_def]; split_ifs <;> [positivity; exact le_rfl]

/-- Maximum groupwise weak-convexity constant $\nu := \max_{i=1,\dots,m} \nu_i$, equal to `0`
when `m = 0`. -/
noncomputable def weakConvexityNu {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) : ℝ :=
  if hm : 0 < m then
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (nuGroup n Z Λ hΛ)
  else 0

/-- Definitional unfolding of `weakConvexityNu`. -/
theorem weakConvexityNu_def {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) :
    weakConvexityNu n Z Λ hΛ =
      if hm : 0 < m then
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (nuGroup n Z Λ hΛ)
      else 0 := by rfl

/-- Evaluation of `weakConvexityNu` when `m = 0`. -/
@[simp, grind =]
theorem weakConvexityNu_of_zero {q : ℕ} (n : Fin 0 → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) :
    weakConvexityNu n Z Λ hΛ = 0 := by
  rw [weakConvexityNu_def]; split_ifs with h <;> [exact absurd h (Nat.lt_irrefl 0); rfl]

/-- Nonnegativity of `weakConvexityNu`. -/
theorem weakConvexityNu_nonneg {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) :
    0 ≤ weakConvexityNu n Z Λ hΛ := by
  rw [weakConvexityNu_def]; split_ifs with hm
  · exact Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hm⟩) (nuGroup_nonneg n Z Λ hΛ ⟨0, hm⟩)
  · exact le_rfl

/-- Every groupwise constant `nuGroup ... i` is bounded above by `weakConvexityNu`. -/
theorem nuGroup_le_weakConvexityNu {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) (i : Fin m) :
    nuGroup n Z Λ hΛ i ≤ weakConvexityNu n Z Λ hΛ := by
  rw [weakConvexityNu_def]; split_ifs with hm
  · exact Finset.le_sup' (nuGroup n Z Λ hΛ) (Finset.mem_univ i)
  · exact absurd i.pos hm

/-- Global weak-convexity threshold $\bar\eta := m \nu$ for the LME negative log-likelihood. -/
noncomputable def weakConvexityBarEta {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) : ℝ :=
  (m : ℝ) * weakConvexityNu n Z Λ hΛ

/-- Definitional unfolding of `weakConvexityBarEta`. -/
theorem weakConvexityBarEta_def {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) :
    weakConvexityBarEta n Z Λ hΛ = (m : ℝ) * weakConvexityNu n Z Λ hΛ := by rfl

/-- Nonnegativity of `weakConvexityBarEta`. -/
theorem weakConvexityBarEta_nonneg {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) :
    0 ≤ weakConvexityBarEta n Z Λ hΛ :=
  mul_nonneg (Nat.cast_nonneg m) (weakConvexityNu_nonneg n Z Λ hΛ)

/-- The sum of groupwise thresholds `nuGroup` is bounded above by `weakConvexityBarEta`. -/
theorem sum_nuGroup_le_weakConvexityBarEta {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).IsHermitian) :
    ∑ i : Fin m, nuGroup n Z Λ hΛ i ≤ weakConvexityBarEta n Z Λ hΛ := by
  refine (Finset.sum_le_sum fun i _ ↦ nuGroup_le_weakConvexityNu n Z Λ hΛ i).trans_eq ?_
  rw [weakConvexityBarEta_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end WeakConvexityConstants

/-! ### Hadamard Schur-Product and Covariance Quadratic Bounds -/

section HadamardAndCovarianceBounds

/-- Schur self-square bound: if `H` is positive semidefinite and `x^T H x ≤ c (x^T x)` for all
`x`, then `H ⊙ H` is positive semidefinite and satisfies `x^T (H ⊙ H) x ≤ c^2 (x^T x)`. -/
theorem posSemidef_hadamard_sq_le {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {c : ℝ}
    (hHc : ∀ x : ι → ℝ, dotProduct x (H *ᵥ x) ≤ c * dotProduct x x) :
    (Matrix.hadamard H H).PosSemidef ∧
      ∀ x : ι → ℝ, dotProduct x (Matrix.hadamard H H *ᵥ x) ≤ c ^ 2 * dotProduct x x := by
  classical
  refine ⟨hH.hadamard hH, fun x ↦ ?_⟩
  have hdiff_herm : (c • (1 : Matrix ι ι ℝ) - H).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, hH.isHermitian.isSymm.eq]
  have hdiff_psd : (c • (1 : Matrix ι ι ℝ) - H).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hdiff_herm fun y ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    exact sub_nonneg.mpr (hHc y)
  have hschur : ((c • (1 : Matrix ι ι ℝ) - H).hadamard H).PosSemidef := hdiff_psd.hadamard hH
  have hschur_eq : (c • (1 : Matrix ι ι ℝ) - H).hadamard H =
      c • Matrix.diagonal H.diag - Matrix.hadamard H H := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [sub_mul]
    · simp [hij]
  have hquad_nn : 0 ≤ dotProduct x ((c • Matrix.diagonal H.diag - Matrix.hadamard H H) *ᵥ x) := by
    simpa [hschur_eq, star_trivial] using hschur.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hquad_nn
  have hdiag_le : ∀ i : ι, H i i ≤ c := fun i ↦ by
    simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using hHc (Pi.single i 1)
  have hdiag_nn : ∀ i : ι, 0 ≤ H i i := fun i ↦ by simpa using hH.diag_nonneg (i := i)
  have hsum_le : c * dotProduct x (Matrix.diagonal H.diag *ᵥ x) ≤ c ^ 2 * dotProduct x x := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : c * H i i ≤ c ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hdiag_le i) ((hdiag_nn i).trans (hdiag_le i))
    have hmul : c * (x i * (H.diag i * x i)) = (c * H i i) * (x i * x i) := by
      dsimp [Matrix.diag]; ring
    rw [hmul]; exact mul_le_mul_of_nonneg_right h1 (mul_self_nonneg _)
  linarith

/-- Inverse quadratic bound from a uniform lower quadratic bound: if `M.PosDef`, `0 < α`, and
`α * (z ⬝ᵥ z) ≤ z ⬝ᵥ (M *ᵥ z)` for all `z`, then `y ⬝ᵥ (M⁻¹ *ᵥ y) ≤ α⁻¹ * (y ⬝ᵥ y)` for all
`y`. -/
theorem quad_inv_le_inv_min_mul_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {α : ℝ} (hα : 0 < α)
    (hlow : ∀ z : ι → ℝ, α * dotProduct z z ≤ dotProduct z (M *ᵥ z)) (y : ι → ℝ) :
    dotProduct y (M⁻¹ *ᵥ y) ≤ α⁻¹ * dotProduct y y := by
  let z : ι → ℝ := M⁻¹ *ᵥ y
  have hMz : M *ᵥ z = y := by
    simp only [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr
      hM.det_pos.ne'), Matrix.one_mulVec]
  have hdot_yz : dotProduct y z = dotProduct z (M *ᵥ z) := by rw [hMz, dotProduct_comm]
  have hz_nn : 0 ≤ dotProduct y z := by
    simpa [z, star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg y
  rcases eq_or_lt_of_le hz_nn with hz0 | hz_pos
  · change dotProduct y z ≤ α⁻¹ * dotProduct y y
    rw [← hz0]
    exact mul_nonneg (inv_nonneg.mpr hα.le) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  · have hzz : dotProduct z z ≤ α⁻¹ * dotProduct y z := by
      rw [hdot_yz]
      have := mul_le_mul_of_nonneg_left (hlow z) (inv_pos.mpr hα).le
      rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at this
    have hcs : (dotProduct y z) ^ 2 ≤ dotProduct y y * dotProduct z z := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y z
    have hmul : (dotProduct y z) ^ 2 ≤ dotProduct y y * (α⁻¹ * dotProduct y z) :=
      hcs.trans (mul_le_mul_of_nonneg_left hzz (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
    exact le_of_mul_le_mul_right (by nlinarith :
      dotProduct y z * dotProduct y z ≤ (α⁻¹ * dotProduct y y) * dotProduct y z) hz_pos

/-- Quadratic upper bound on $Z^T \Omega(\gamma)^{-1} Z$ when $\Lambda \succ 0$ and
$\gamma \ge 0$, yielding $0$ when the observation dimension `k = 0`. -/
theorem quad_transpose_mul_omegaDiag_inv_mul_le {k q : ℕ}
    (Z : Matrix (Fin k) (Fin q) ℝ) {Λ : Matrix (Fin k) (Fin k) ℝ} (hΛ : Λ.PosDef)
    {γ : Euc q} (hγ : ∀ j, 0 ≤ γ j) (x : Fin q → ℝ) :
    dotProduct x ((Zᵀ * (omegaDiag Z Λ γ)⁻¹ * Z) *ᵥ x) ≤
      (if hk : 0 < k then
        let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        (minEigenvalue Λ hΛ.isHermitian)⁻¹ * ‖Z‖ ^ 2 * dotProduct x x
      else 0) := by
  split_ifs with hk
  · let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hα : 0 < minEigenvalue Λ hΛ.isHermitian := minEigenvalue_pos hΛ
    have hΩ : (omegaDiag Z Λ γ).PosDef := posDef_omegaDiag Z Λ γ hΛ hγ
    have hlow : ∀ z : Fin k → ℝ, minEigenvalue Λ hΛ.isHermitian * dotProduct z z ≤
        dotProduct z (omegaDiag Z Λ γ *ᵥ z) := fun z ↦ by
      let z_euc : Euc k := WithLp.toLp 2 z
      have hz_norm : ‖z_euc‖ ^ 2 = dotProduct z z := by
        rw [EuclideanSpace.norm_sq_eq]; simp [z_euc, dotProduct, sq]
      have h1 : minEigenvalue Λ hΛ.isHermitian * dotProduct z z ≤ dotProduct z (Λ *ᵥ z) := by
        simpa [hz_norm, z_euc] using
          minEigenvalue_mul_norm_sq_le_dotProduct Λ hΛ.isHermitian z_euc
      have hdiff : dotProduct z (omegaDiag Z Λ γ *ᵥ z) - dotProduct z (Λ *ᵥ z) =
          dotProduct (Zᵀ *ᵥ z) (Matrix.diagonal γ.ofLp *ᵥ (Zᵀ *ᵥ z)) := by
        rw [omegaDiag_def, omegaMat_def, Matrix.add_mulVec, dotProduct_add, add_sub_cancel_right,
          Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose]
      have hpsd : 0 ≤ dotProduct (Zᵀ *ᵥ z) (Matrix.diagonal γ.ofLp *ᵥ (Zᵀ *ᵥ z)) := by
        simpa [star_trivial] using
          (Matrix.PosSemidef.diagonal fun j ↦ hγ j).dotProduct_mulVec_nonneg (Zᵀ *ᵥ z)
      linarith
    have hquad_inv := quad_inv_le_inv_min_mul_quad hΩ hα hlow (Z *ᵥ x)
    have hrewrite : dotProduct x ((Zᵀ * (omegaDiag Z Λ γ)⁻¹ * Z) *ᵥ x) =
        dotProduct (Z *ᵥ x) ((omegaDiag Z Λ γ)⁻¹ *ᵥ (Z *ᵥ x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
    have hZx : dotProduct (Z *ᵥ x) (Z *ᵥ x) ≤ ‖Z‖ ^ 2 * dotProduct x x := by
      let x_euc : Euc q := WithLp.toLp 2 x
      let Zx_euc : Euc k := (EuclideanSpace.equiv (Fin k) ℝ).symm (Z *ᵥ x_euc)
      have hZx_norm : dotProduct (Z *ᵥ x) (Z *ᵥ x) = ‖Zx_euc‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Zx_euc, x_euc, dotProduct, sq]
      have hx_norm : ‖x_euc‖ ^ 2 = dotProduct x x := by
        rw [EuclideanSpace.norm_sq_eq]; simp [x_euc, dotProduct, sq]
      have h_sq := pow_le_pow_left₀ (norm_nonneg Zx_euc) (Matrix.l2_opNorm_mulVec Z x_euc) 2
      rwa [← hZx_norm, mul_pow, hx_norm] at h_sq
    rw [hrewrite, mul_assoc]
    exact hquad_inv.trans (mul_le_mul_of_nonneg_left hZx (inv_pos.mpr hα).le)
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk; subst hk0
    have hZ : Zᵀ * (omegaDiag Z Λ γ)⁻¹ * Z = 0 := by ext i j; simp
    rw [hZ, Matrix.zero_mulVec, dotProduct_zero]

end HadamardAndCovarianceBounds

/-! ### Shifted Hessian Positive Semidefiniteness and Positive Definiteness -/

section ShiftedHessian

private lemma posSemidef_fromBlocks_zero_bottomRight {p q : ℕ} {D : Matrix (Fin q) (Fin q) ℝ}
    (hD : D.PosSemidef) :
    (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0 D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      hD.isHermitian.isSymm.eq]; simp only [Matrix.transpose_zero]
  · have hdot : dotProduct v (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0 D *ᵥ v) =
        dotProduct (v ∘ Sum.inr) (D *ᵥ (v ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.fromBlocks_mulVec, Fintype.sum_sum_type]
    rw [star_trivial, hdot]; simpa [star_trivial] using hD.dotProduct_mulVec_nonneg (v ∘ Sum.inr)

private lemma posSemidef_fromBlocks_topLeft_zero {p q : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) :
    (Matrix.fromBlocks A 0 0 (0 : Matrix (Fin q) (Fin q) ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      hA.isHermitian.isSymm.eq]; simp only [Matrix.transpose_zero]
  · have hdot : dotProduct v (Matrix.fromBlocks A 0 0 (0 : Matrix (Fin q) (Fin q) ℝ) *ᵥ v) =
        dotProduct (v ∘ Sum.inl) (A *ᵥ (v ∘ Sum.inl)) := by
      simp [dotProduct, Matrix.fromBlocks_mulVec, Fintype.sum_sum_type]
    rw [star_trivial, hdot]; simpa [star_trivial] using hA.dotProduct_mulVec_nonneg (v ∘ Sum.inl)

private lemma posSemidef_smul_one {ι : Type*} [Finite ι] [DecidableEq ι] {c : ℝ}
    (hc : 0 ≤ c) : (c • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  · rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

private lemma posSemidef_sum {ι α : Type*} (s : Finset ι) (M : ι → Matrix α α ℝ)
    (hM : ∀ i ∈ s, (M i).PosSemidef) : (∑ i ∈ s, M i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hM i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hM j (Finset.mem_insert_of_mem hj))

private lemma posSemidef_nuGroup_sub_half_hadamard {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {γ : Euc q} (hγ : ∀ j, 0 ≤ γ j) (i : Fin m) :
    let H := (Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i
    (nuGroup n Z Λ (fun k ↦ (hΛ k).isHermitian) i • (1 : Matrix (Fin q) (Fin q) ℝ) -
      (1 / 2 : ℝ) • Matrix.hadamard H H).PosSemidef := by
  intro H
  have hH_psd : H.PosSemidef := by
    have hΩinv : ((omegaDiag (Z i) (Λ i) γ)⁻¹).PosSemidef :=
      (posDef_omegaDiag (Z i) (Λ i) γ (hΛ i) hγ).inv.posSemidef
    simpa [H, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hΩinv.conjTranspose_mul_mul_same (Z i)
  have hquad := quad_transpose_mul_omegaDiag_inv_mul_le (Z i) (hΛ i) hγ
  by_cases hn : 0 < n i
  · let _ : Nonempty (Fin (n i)) := ⟨⟨0, hn⟩⟩
    set c : ℝ := (minEigenvalue (Λ i) (hΛ i).isHermitian)⁻¹ * ‖Z i‖ ^ 2
    have hhad := posSemidef_hadamard_sq_le hH_psd fun x ↦ by simpa [H, hn, c] using hquad x
    have hnu_eq : nuGroup n Z Λ (fun k ↦ (hΛ k).isHermitian) i = (1 / 2 : ℝ) * c ^ 2 := by
      rw [nuGroup_of_pos n Z Λ _ hn]; simp only [c]; ring
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_smul,
        hhad.1.isHermitian.isSymm.eq]
    · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, hnu_eq]
      linarith [hhad.2 x]
  · have hn0 : n i = 0 := Nat.eq_zero_of_not_pos hn
    have hH0 : H = 0 := by ext a b; simp [H, Matrix.mul_apply, hn0]
    rw [nuGroup_of_zero n Z Λ _ hn0, hH0]; simpa using Matrix.PosSemidef.zero

/-- Positive semidefiniteness of the shifted Hessian with bottom-right block
$\nabla_{\gamma\gamma}\mathcal{L}(\beta, \gamma) + \bar\eta I_q$ on `nonnegCone p q`. -/
theorem posSemidef_hessLmeDiagNegLogLik_add_barEta {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {β : Euc p} {γ : Euc q} (hγ : (β, γ) ∈ nonnegCone p q) :
    (hessLmeDiagNegLogLik n X Z Y Λ β γ +
      Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
        (weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) •
          (1 : Matrix (Fin q) (Fin q) ℝ))).PosSemidef := by
  have hΛ_herm : ∀ i, (Λ i).IsHermitian := fun i ↦ (hΛ i).isHermitian
  rw [hessLmeDiagNegLogLik_eq_sum_gram n X Z Y Λ β γ fun i ↦ (hΛ_herm i).isSymm]
  set barEta := weakConvexityBarEta n Z Λ hΛ_herm
  set nuSum := ∑ i : Fin m, nuGroup n Z Λ hΛ_herm i
  let G : ∀ i : Fin m, Matrix (Fin (n i)) (Fin p ⊕ Fin q) ℝ := fun i ↦
    Matrix.fromCols (X i) (-Z i) * lmeHessScale (X i) (Z i) (Y i) (Λ i) β γ
  let H : Fin m → Matrix (Fin q) (Fin q) ℝ := fun i ↦
    (Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i
  let A : Fin m → Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := fun i ↦
    (G i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * G i
  let B : Fin m → Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := fun i ↦
    Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
      (nuGroup n Z Λ hΛ_herm i • (1 : Matrix (Fin q) (Fin q) ℝ) -
        (1 / 2 : ℝ) • Matrix.hadamard (H i) (H i))
  let C : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
    Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
      ((barEta - nuSum) • (1 : Matrix (Fin q) (Fin q) ℝ))
  have hA_psd : ∀ i, (A i).PosSemidef := fun i ↦ by
    have hΩinv : ((omegaDiag (Z i) (Λ i) γ)⁻¹).PosSemidef :=
      (posDef_omegaDiag (Z i) (Λ i) γ (hΛ i) hγ).inv.posSemidef
    simpa [A, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hΩinv.conjTranspose_mul_mul_same (G i)
  have hB_psd : ∀ i, (B i).PosSemidef := fun i ↦
    posSemidef_fromBlocks_zero_bottomRight (posSemidef_nuGroup_sub_half_hadamard n Z Λ hΛ hγ i)
  have hC_psd : C.PosSemidef := posSemidef_fromBlocks_zero_bottomRight
    (posSemidef_smul_one (sub_nonneg.mpr (sum_nuGroup_le_weakConvexityBarEta n Z Λ hΛ_herm)))
  have hEq : (∑ i : Fin m, (A i - Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
        ((1 / 2 : ℝ) • Matrix.hadamard (H i) (H i)))) +
      Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
        (barEta • (1 : Matrix (Fin q) (Fin q) ℝ)) =
      (∑ i : Fin m, A i) + (∑ i : Fin m, B i) + C := by
    ext (_ | a) (_ | b)
    · simp [A, B, C, Matrix.sum_apply]
    · simp [A, B, C, Matrix.sum_apply]
    · simp [A, B, C, Matrix.sum_apply]
    · simp only [A, B, C, nuSum, Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Finset.sum_sub_distrib,
        sub_smul, smul_eq_mul, Finset.sum_mul, one_div]
      ring
  change ((∑ i : Fin m, (A i - Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
        ((1 / 2 : ℝ) • Matrix.hadamard (H i) (H i)))) +
      Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
        (barEta • (1 : Matrix (Fin q) (Fin q) ℝ))).PosSemidef
  rw [hEq]
  exact ((posSemidef_sum Finset.univ A fun i _ ↦ hA_psd i).add
    (posSemidef_sum Finset.univ B fun i _ ↦ hB_psd i)).add hC_psd

/-- Positive semidefiniteness of the uniformly shifted Hessian
$\nabla^2 \mathcal{L}(\beta, \gamma) + \bar\eta I_{p+q}$ on `nonnegCone p q`. -/
theorem posSemidef_hessLmeDiagNegLogLik_add_barEta_one {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {β : Euc p} {γ : Euc q} (hγ : (β, γ) ∈ nonnegCone p q) :
    (hessLmeDiagNegLogLik n X Z Y Λ β γ +
      weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) •
        (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)).PosSemidef := by
  set barEta := weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)
  have h1 : barEta • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) =
      Matrix.fromBlocks (barEta • (1 : Matrix (Fin p) (Fin p) ℝ)) 0 0 0 +
        Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
          (barEta • (1 : Matrix (Fin q) (Fin q) ℝ)) := by
    ext (_ | a) (_ | b) <;> simp [Matrix.one_apply]
  rw [h1, ← add_assoc, add_comm (hessLmeDiagNegLogLik n X Z Y Λ β γ), add_assoc]
  exact (posSemidef_fromBlocks_topLeft_zero
    (posSemidef_smul_one (weakConvexityBarEta_nonneg n Z Λ _))).add
    (posSemidef_hessLmeDiagNegLogLik_add_barEta n X Z Y Λ hΛ hγ)

/-- Quadratic lower bound for $\nabla^2 \mathcal{L}(\beta, \gamma) + \eta I_{p+q}$ on
`nonnegCone p q`. -/
theorem mul_dotProduct_le_hessLmeDiagNegLogLik_add_eta {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {β : Euc p} {γ : Euc q} (hγ : (β, γ) ∈ nonnegCone p q)
    {η : ℝ} (v : Fin p ⊕ Fin q → ℝ) :
    (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)) * dotProduct v v ≤
      dotProduct v ((hessLmeDiagNegLogLik n X Z Y Λ β γ + η • 1) *ᵥ v) := by
  set barEta := weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)
  have hnn : 0 ≤ dotProduct v ((hessLmeDiagNegLogLik n X Z Y Λ β γ + barEta • 1) *ᵥ v) := by
    simpa [star_trivial] using
      (posSemidef_hessLmeDiagNegLogLik_add_barEta_one n X Z Y Λ hΛ hγ).dotProduct_mulVec_nonneg v
  have hsplit : dotProduct v ((hessLmeDiagNegLogLik n X Z Y Λ β γ + η • 1) *ᵥ v) =
      dotProduct v ((hessLmeDiagNegLogLik n X Z Y Λ β γ + barEta • 1) *ᵥ v) +
        (η - barEta) * dotProduct v v := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]; ring
  linarith

/-- Positive definiteness and uniform quadratic lower bound of
$\nabla^2 \mathcal{L}(\beta, \gamma) + \eta I_{p+q}$ for $\eta > \bar\eta$ on
`nonnegCone p q`. -/
theorem posDef_hessLmeDiagNegLogLik_add_eta {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {β : Euc p} {γ : Euc q} (hγ : (β, γ) ∈ nonnegCone p q)
    {η : ℝ} (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) :
    (hessLmeDiagNegLogLik n X Z Y Λ β γ + η • 1).PosDef ∧
      ∀ v : Fin p ⊕ Fin q → ℝ,
        (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)) * dotProduct v v ≤
          dotProduct v ((hessLmeDiagNegLogLik n X Z Y Λ β γ + η • 1) *ᵥ v) := by
  set barEta := weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)
  have hpsd := posSemidef_hessLmeDiagNegLogLik_add_barEta_one n X Z Y Λ hΛ hγ
  have hdiff_pd : ((η - barEta) • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sub_pos.mpr hη)
  have hsum_eq : hessLmeDiagNegLogLik n X Z Y Λ β γ + η • 1 =
      (hessLmeDiagNegLogLik n X Z Y Λ β γ + barEta • 1) + (η - barEta) • 1 := by
    ext a b; simp [sub_mul]
  refine ⟨hsum_eq ▸ Matrix.PosDef.posSemidef_add hpsd hdiff_pd, fun v ↦
    mul_dotProduct_le_hessLmeDiagNegLogLik_add_eta n X Z Y Λ hΛ hγ v⟩

end ShiftedHessian

/-! ### Relaxed Inner Objective, Lower Semicontinuity, and Strong Convexity -/

section RelaxedInnerObj

/-- Relaxed inner objective $\mathcal{L}_{\eta,\mu}(x, w) =
\mathcal{L}(\beta, \gamma) + \phi_\mu(\gamma) +
\kappa_\eta(\beta - \tilde\beta, \gamma - \tilde\gamma)$
for $x = (\beta, \gamma)$ and $w = (\tilde\beta, \tilde\gamma)$. -/
noncomputable def relaxedInnerObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η μ : ℝ) (x w : Euc p × Euc q) : EReal :=
  ((lmeDiagNegLogLik n X Z Y Λ x.1 x.2 : ℝ) : EReal) + logBarrier q μ x.2 +
    ((couplingQuad η (x.1 - w.1) (x.2 - w.2) : ℝ) : EReal)

/-- Definitional unfolding of `relaxedInnerObj`. -/
theorem relaxedInnerObj_def {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η μ : ℝ) (x w : Euc p × Euc q) :
    relaxedInnerObj n X Z Y Λ η μ x w =
      ((lmeDiagNegLogLik n X Z Y Λ x.1 x.2 : ℝ) : EReal) + logBarrier q μ x.2 +
        ((couplingQuad η (x.1 - w.1) (x.2 - w.2) : ℝ) : EReal) := by rfl

/-- `relaxedInnerObj` never takes the value `⊥`. -/
@[simp, grind .]
theorem relaxedInnerObj_ne_bot {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η μ : ℝ) (x w : Euc p × Euc q) :
    relaxedInnerObj n X Z Y Λ η μ x w ≠ ⊥ := by
  rw [relaxedInnerObj_def]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr
    ⟨EReal.coe_ne_bot _, logBarrier_ne_bot q μ x.2⟩, EReal.coe_ne_bot _⟩

/-- Evaluation of `relaxedInnerObj` at `μ = 0` on `nonnegCone p q`. -/
@[simp, grind =]
theorem relaxedInnerObj_eq_coe_of_zero {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η : ℝ) {x : Euc p × Euc q} (w : Euc p × Euc q) (hx : ∀ j, 0 ≤ x.2 j) :
    relaxedInnerObj n X Z Y Λ η 0 x w =
      ((lmeDiagNegLogLik n X Z Y Λ x.1 x.2 +
        couplingQuad η (x.1 - w.1) (x.2 - w.2) : ℝ) : EReal) := by
  rw [relaxedInnerObj_def, logBarrier_zero,
    VariationalAnalysis.charIndicator_of_mem (show x.2 ∈ {γ : Euc q | ∀ j, 0 ≤ γ j} from hx),
    add_zero, EReal.coe_add]

/-- Evaluation of `relaxedInnerObj` at `0 < μ` on the strictly positive orthant. -/
@[simp, grind =]
theorem relaxedInnerObj_eq_coe_of_pos {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η : ℝ) {μ : ℝ} (hμ : 0 < μ) {x : Euc p × Euc q} (w : Euc p × Euc q)
    (hx : ∀ j, 0 < x.2 j) :
    relaxedInnerObj n X Z Y Λ η μ x w =
      ((lmeDiagNegLogLik n X Z Y Λ x.1 x.2 +
        (-μ * ∑ j : Fin q, Real.log (x.2 j / μ)) +
        couplingQuad η (x.1 - w.1) (x.2 - w.2) : ℝ) : EReal) := by
  rw [relaxedInnerObj_def, logBarrier_of_pos hμ hx, EReal.coe_add, EReal.coe_add]

/-- Evaluation of `relaxedInnerObj` at `μ = 0` outside `nonnegCone p q`. -/
@[simp, grind =]
theorem relaxedInnerObj_eq_top_of_zero {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η : ℝ) {x : Euc p × Euc q} (w : Euc p × Euc q) (hx : ¬ ∀ j, 0 ≤ x.2 j) :
    relaxedInnerObj n X Z Y Λ η 0 x w = ⊤ := by
  rw [relaxedInnerObj_def, logBarrier_zero,
    VariationalAnalysis.charIndicator_of_notMem (show x.2 ∉ {γ : Euc q | ∀ j, 0 ≤ γ j} from hx),
    EReal.coe_add_top, EReal.top_add_coe]

/-- Evaluation of `relaxedInnerObj` at `0 < μ` outside the strictly positive orthant. -/
@[simp, grind =]
theorem relaxedInnerObj_eq_top_of_pos {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η : ℝ) {μ : ℝ} (hμ : 0 < μ) {x : Euc p × Euc q} (w : Euc p × Euc q)
    (hx : ¬ ∀ j, 0 < x.2 j) :
    relaxedInnerObj n X Z Y Λ η μ x w = ⊤ := by
  rw [relaxedInnerObj_def, logBarrier_of_pos_not_pos hμ hx, EReal.coe_add_top, EReal.top_add_coe]

/-- Evaluation of `relaxedInnerObj` when `μ < 0`. -/
@[simp, grind =]
theorem relaxedInnerObj_eq_top_of_neg {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η : ℝ) {μ : ℝ} (hμ : μ < 0) (x w : Euc p × Euc q) :
    relaxedInnerObj n X Z Y Λ η μ x w = ⊤ := by
  rw [relaxedInnerObj_def, logBarrier_of_neg hμ, EReal.coe_add_top, EReal.top_add_coe]

private lemma logBarrier_eq_top_of_not_nonneg {q : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) {γ : Euc q}
    (hγ : ¬ ∀ j, 0 ≤ γ j) : logBarrier q μ γ = ⊤ := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [logBarrier_zero, VariationalAnalysis.charIndicator_of_notMem hγ]
  · exact logBarrier_of_pos_not_pos hμ_pos fun hpos ↦ hγ fun j ↦ (hpos j).le

/-- Joint lower semicontinuity of `(x, w) ↦ relaxedInnerObj n X Z Y Λ η μ x w` on
`(Euc p × Euc q) × (Euc p × Euc q)` whenever every `Λ i` is positive definite and `0 ≤ μ`. -/
theorem lowerSemicontinuous_relaxedInnerObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) (η : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    LowerSemicontinuous (fun p : (Euc p × Euc q) × (Euc p × Euc q) ↦
      relaxedInnerObj n X Z Y Λ η μ p.1 p.2) := by
  let g : Euc p × Euc q → EReal := fun x ↦
    ((lmeDiagNegLogLik n X Z Y Λ x.1 x.2 : ℝ) : EReal) + logBarrier q μ x.2
  have hg_bot : ∀ x, g x ≠ ⊥ := fun x ↦
    EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, logBarrier_ne_bot q μ x.2⟩
  have hg_lsc : LowerSemicontinuous g := by
    intro x₀ y hy
    induction y with
    | bot => exact Filter.Eventually.of_forall fun x ↦ bot_lt_iff_ne_bot.mpr (hg_bot x)
    | top => exact absurd hy not_top_lt
    | coe c =>
      by_cases hx₀ : x₀ ∈ nonnegCone p q
      · have hlsc_B : LowerSemicontinuousAt (fun x : Euc p × Euc q ↦ logBarrier q μ x.2) x₀ :=
          ((lowerSemicontinuous_logBarrier hμ).comp continuous_snd).lowerSemicontinuousAt x₀
        have hcont_r : ContinuousAt
            (fun x : Euc p × Euc q ↦ lmeDiagNegLogLik n X Z Y Λ x.1 x.2) x₀ :=
          (contDiffOn_lmeDiagNegLogLik (r := 0) n X Z Y Λ).continuousOn.continuousAt
            ((isOpen_lmePosDefDomain n Z Λ).mem_nhds
              (nonnegCone_subset_lmePosDefDomain n Z Λ hΛ hx₀))
        let L₀ : ℝ := lmeDiagNegLogLik n X Z Y Λ x₀.1 x₀.2
        cases hB₀ : logBarrier q μ x₀.2 using EReal.rec with
        | bot => exact absurd hB₀ (logBarrier_ne_bot q μ x₀.2)
        | coe b₀ =>
          have hlt : c < L₀ + b₀ := by
            have hy' : (c : EReal) < (L₀ : EReal) + logBarrier q μ x₀.2 := hy
            rwa [hB₀, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy'
          set δ : ℝ := (L₀ + b₀ - c) / 3
          have hL_ev : ∀ᶠ x in 𝓝 x₀, L₀ - δ < lmeDiagNegLogLik n X Z Y Λ x.1 x.2 :=
            hcont_r.eventually (Ioi_mem_nhds (by dsimp [δ]; linarith))
          have hB_ev : ∀ᶠ x in 𝓝 x₀, ((b₀ - δ : ℝ) : EReal) < logBarrier q μ x.2 :=
            hlsc_B ((b₀ - δ : ℝ) : EReal) (by
              change ((b₀ - δ : ℝ) : EReal) < logBarrier q μ x₀.2
              rw [hB₀, EReal.coe_lt_coe_iff]; dsimp [δ]; linarith)
          refine (hL_ev.and hB_ev).mono fun x ⟨hxL, hxB⟩ ↦ ?_
          exact (show ((c : ℝ) : EReal) < ((lmeDiagNegLogLik n X Z Y Λ x.1 x.2 : ℝ) : EReal) +
            ((b₀ - δ : ℝ) : EReal) by
              rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp [δ] at hxL ⊢; linarith).trans_le
            (add_le_add le_rfl hxB.le)
        | top =>
          have hL_ev : ∀ᶠ x in 𝓝 x₀, L₀ - 1 < lmeDiagNegLogLik n X Z Y Λ x.1 x.2 :=
            hcont_r.eventually (Ioi_mem_nhds (by linarith))
          have hB_ev : ∀ᶠ x in 𝓝 x₀, ((c - L₀ + 1 : ℝ) : EReal) < logBarrier q μ x.2 :=
            hlsc_B ((c - L₀ + 1 : ℝ) : EReal) (by
              change ((c - L₀ + 1 : ℝ) : EReal) < logBarrier q μ x₀.2
              rw [hB₀]; exact EReal.coe_lt_top _)
          refine (hL_ev.and hB_ev).mono fun x ⟨hxL, hxB⟩ ↦ ?_
          exact (show ((c : ℝ) : EReal) < ((lmeDiagNegLogLik n X Z Y Λ x.1 x.2 : ℝ) : EReal) +
            ((c - L₀ + 1 : ℝ) : EReal) by
              rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith).trans_le
            (add_le_add le_rfl hxB.le)
      · refine ((isClosed_nonnegCone p q).isOpen_compl.eventually_mem hx₀).mono fun x hx ↦ ?_
        dsimp [g]; rw [logBarrier_eq_top_of_not_nonneg hμ hx, EReal.coe_add_top]
        exact EReal.coe_lt_top c
  have hκ_cont : Continuous (fun p : (Euc p × Euc q) × (Euc p × Euc q) ↦
      ((couplingQuad η (p.1.1 - p.2.1) (p.1.2 - p.2.2) : ℝ) : EReal)) := by
    refine continuous_coe_real_ereal.comp ?_; simp only [couplingQuad_def]; fun_prop
  have hfst_lsc : LowerSemicontinuous (fun p : (Euc p × Euc q) × (Euc p × Euc q) ↦ g p.1) :=
    hg_lsc.comp continuous_fst
  have hsum_lsc := hfst_lsc.add' hκ_cont.lowerSemicontinuous fun p ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inl (hg_bot p.1))
  simpa [relaxedInnerObj_def, g] using hsum_lsc

private lemma convex_preimage_nonnegCone (p q : ℕ) :
    Convex ℝ (WithLp.ofLp ⁻¹' nonnegCone p q : Set (WithLp 2 (Euc p × Euc q))) := by
  intro x hx y hy a b ha hb hab j
  simp only [Set.mem_preimage, mem_nonnegCone_iff, WithLp.ofLp_add, WithLp.ofLp_smul,
    Prod.smul_snd, Prod.snd_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

private lemma line_inner_hess_eq_dotProduct {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (w : Euc p × Euc q) (d : WithLp 2 (Euc p × Euc q)) :
    let d₀ : Euc p × Euc q := WithLp.ofLp d;
    let v : Fin p ⊕ Fin q → ℝ := (EuclideanSpace.sumEquivProd.symm d₀).ofLp;
    let E := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin p) (κ := Fin q);
    ⟪(E (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLmeDiagNegLogLik n X Z Y Λ w.1 w.2)
      (E.symm d₀))).1, d₀.1⟫ +
    ⟪(E (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLmeDiagNegLogLik n X Z Y Λ w.1 w.2)
      (E.symm d₀))).2, d₀.2⟫ =
      dotProduct v (hessLmeDiagNegLogLik n X Z Y Λ w.1 w.2 *ᵥ v) := by
  intro d₀ v E
  set H := hessLmeDiagNegLogLik n X Z Y Λ w.1 w.2
  have h1 : ⟪(E (Matrix.toEuclideanCLM (𝕜 := ℝ) H (E.symm d₀))).1, d₀.1⟫ =
      ∑ j : Fin p, v (Sum.inl j) * (H *ᵥ v) (Sum.inl j) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, show v (Sum.inl j) = d₀.1 j by simp [v]]
    change d₀.1 j * (Matrix.toEuclideanCLM (𝕜 := ℝ) H (E.symm d₀)).ofLp (Sum.inl j) = _
    rw [Matrix.ofLp_toEuclideanCLM, show d₀.1 j = v (Sum.inl j) by simp [v]]
  have h2 : ⟪(E (Matrix.toEuclideanCLM (𝕜 := ℝ) H (E.symm d₀))).2, d₀.2⟫ =
      ∑ j : Fin q, v (Sum.inr j) * (H *ᵥ v) (Sum.inr j) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, show v (Sum.inr j) = d₀.2 j by simp [v]]
    change d₀.2 j * (Matrix.toEuclideanCLM (𝕜 := ℝ) H (E.symm d₀)).ofLp (Sum.inr j) = _
    rw [Matrix.ofLp_toEuclideanCLM, show d₀.2 j = v (Sum.inr j) by simp [v]]
  rw [h1, h2, dotProduct, Fintype.sum_sum_type]

private lemma hasDerivAt_const_add_smul {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] (x d : F) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • d) d t :=
  HasFDerivAtFilter.of_isLittleOTVS <|
    (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun _ ↦ by
      simp only [Pi.zero_apply, ContinuousLinearMap.toSpanSingleton_apply]; module

/-- Weak convexity (`StrongConvexOn` with modulus `-weakConvexityBarEta`) of
`lmeDiagNegLogLik` on `WithLp.ofLp ⁻¹' nonnegCone p q`. -/
theorem strongConvexOn_lmeDiagNegLogLik {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) :
    StrongConvexOn (WithLp.ofLp ⁻¹' nonnegCone p q : Set (WithLp 2 (Euc p × Euc q)))
      (-weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))
      (fun x : WithLp 2 (Euc p × Euc q) ↦
        lmeDiagNegLogLik n X Z Y Λ (WithLp.ofLp x).1 (WithLp.ofLp x).2) := by
  set barEta := weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_preimage_nonnegCone p q, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let d : WithLp 2 (Euc p × Euc q) := y - x
  let d₀ : Euc p × Euc q := WithLp.ofLp d
  let γ : ℝ → WithLp 2 (Euc p × Euc q) := fun t ↦ x + t • d
  let γ₀ : ℝ → Euc p × Euc q := fun t ↦ WithLp.ofLp x + t • d₀
  have hγ₀_eq : ∀ t : ℝ, WithLp.ofLp (γ t) = γ₀ t := fun t ↦ by
    dsimp only [γ, γ₀, d₀]; rw [WithLp.ofLp_add, WithLp.ofLp_smul]
  let E := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin p) (κ := Fin q)
  let v : Fin p ⊕ Fin q → ℝ := (E.symm d₀).ofLp
  let φ : ℝ → ℝ := fun t ↦
    lmeDiagNegLogLik n X Z Y Λ (γ₀ t).1 (γ₀ t).2 + (barEta / 2) * ‖γ t‖ ^ 2
  let φ' : ℝ → ℝ := fun t ↦
    ⟪gradBetaLmeNegLogLik n X Z Y Λ (γ₀ t).1 (γ₀ t).2, d₀.1⟫ +
      ⟪gradGammaLmeNegLogLik n X Z Y Λ (γ₀ t).1 (γ₀ t).2, d₀.2⟫ + barEta * ⟪γ t, d⟫
  let φ'' : ℝ → ℝ := fun t ↦
    dotProduct v ((hessLmeDiagNegLogLik n X Z Y Λ (γ₀ t).1 (γ₀ t).2 + barEta • 1) *ᵥ v)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (WithLp.ofLp ⁻¹' nonnegCone p q :
      Set (WithLp 2 (Euc p × Euc q))) := fun t ht ↦ by
    have hcomb := (convex_preimage_nonnegCone p q) hx hy (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    rwa [show (1 - t) • x + t • y = γ t by dsimp [γ, d]; module] at hcomb
  have hγ₀_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ₀ t ∈ nonnegCone p q := fun t ht ↦
    hγ₀_eq t ▸ hγ_mem t ht
  have hnorm_sq_eq : ∀ s : ℝ, ‖γ s‖ ^ 2 = ‖x‖ ^ 2 + 2 * s * ⟪x, d⟫ + s ^ 2 * ‖d‖ ^ 2 :=
    fun s ↦ by
      dsimp only [γ]
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hinner_eq : ∀ s : ℝ, ⟪γ s, d⟫ = ⟪x, d⟫ + s * ‖d‖ ^ 2 := fun s ↦ by
    dsimp only [γ]; rw [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    ((continuousOn_lmeDiagNegLogLik n X Z Y Λ hΛ).comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun t ht ↦ hγ₀_mem t ht).add
      (Continuous.continuousOn (by simp_rw [hnorm_sq_eq]; fun_prop))
  have hφ' : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt φ (φ' t) (interior (Icc (0 : ℝ) 1)) t := fun t ht ↦ by
    have hγ_pd := nonnegCone_subset_lmePosDefDomain n Z Λ hΛ (hγ₀_mem t (interior_subset ht))
    have hL_deriv : HasDerivAt (fun s ↦ lmeDiagNegLogLik n X Z Y Λ (γ₀ s).1 (γ₀ s).2)
        (⟪gradBetaLmeNegLogLik n X Z Y Λ (γ₀ t).1 (γ₀ t).2, d₀.1⟫ +
          ⟪gradGammaLmeNegLogLik n X Z Y Λ (γ₀ t).1 (γ₀ t).2, d₀.2⟫) t := by
      have hc := (hasFDerivAt_lmeDiagNegLogLik n X Z Y Λ hγ_pd).comp_hasDerivAt t
        (hasDerivAt_const_add_smul (WithLp.ofLp x) d₀ t)
      rwa [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, innerSL_apply_apply] at hc
    have hnorm_deriv : HasDerivAt (fun s ↦ (barEta / 2) * ‖γ s‖ ^ 2) (barEta * ⟪γ t, d⟫) t := by
      have h1 := (((hasDerivAt_const t (‖x‖ ^ 2)).add
        (((hasDerivAt_id' t).const_mul 2).mul_const ⟪x, d⟫)).add
        (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul_const (‖d‖ ^ 2))).const_mul (barEta / 2)
      convert h1 using 1
      · ext s; simp only [Pi.add_apply, Pi.mul_apply]; rw [hnorm_sq_eq s]; ring
      · rw [hinner_eq t]; ring
    exact (hL_deriv.add hnorm_deriv).hasDerivWithinAt
  have hφ'' : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt φ' (φ'' t) (interior (Icc (0 : ℝ) 1)) t := fun t ht ↦ by
    have hγ_pd := nonnegCone_subset_lmePosDefDomain n Z Λ hΛ (hγ₀_mem t (interior_subset ht))
    let H := hessLmeDiagNegLogLik n X Z Y Λ (γ₀ t).1 (γ₀ t).2
    let H_clm : (Euc p × Euc q) →L[ℝ] (Euc p × Euc q) :=
      E.toContinuousLinearMap.comp ((Matrix.toEuclideanCLM (𝕜 := ℝ) H).comp
        E.symm.toContinuousLinearMap)
    have hG_deriv : HasDerivAt (fun s ↦ gradLmeDiagNegLogLik n X Z Y Λ (γ₀ s).1 (γ₀ s).2)
        (H_clm d₀) t :=
      (hasFDerivAt_gradLmeDiagNegLogLik n X Z Y Λ hγ_pd).comp_hasDerivAt t
        (hasDerivAt_const_add_smul (WithLp.ofLp x) d₀ t)
    let L_inn : (Euc p × Euc q) →L[ℝ] ℝ := (innerSL ℝ d₀.1).coprod (innerSL ℝ d₀.2)
    have hL_inn : ∀ u : Euc p × Euc q, L_inn u = ⟪u.1, d₀.1⟫ + ⟪u.2, d₀.2⟫ := fun u ↦ by
      simp [L_inn, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, real_inner_comm]
    have hd12 : HasDerivAt (fun s ↦
        ⟪gradBetaLmeNegLogLik n X Z Y Λ (γ₀ s).1 (γ₀ s).2, d₀.1⟫ +
          ⟪gradGammaLmeNegLogLik n X Z Y Λ (γ₀ s).1 (γ₀ s).2, d₀.2⟫)
        (⟪(H_clm d₀).1, d₀.1⟫ + ⟪(H_clm d₀).2, d₀.2⟫) t := by
      convert L_inn.hasFDerivAt.comp_hasDerivAt t hG_deriv using 1
      · ext s; dsimp only [Function.comp_apply]
        rw [hL_inn, gradLmeDiagNegLogLik_fst, gradLmeDiagNegLogLik_snd]
      · exact (hL_inn (H_clm d₀)).symm
    have hd3 : HasDerivAt (fun s ↦ barEta * ⟪γ s, d⟫) (barEta * ⟪d, d⟫) t := by
      have h1 := ((hasDerivAt_const t ⟪x, d⟫).add
        ((hasDerivAt_id' t).mul_const (‖d‖ ^ 2))).const_mul barEta
      convert h1 using 1
      · ext s; rw [hinner_eq s]; rfl
      · rw [real_inner_self_eq_norm_sq]; ring
    have hdot_norm : ⟪d, d⟫ = dotProduct v v := by
      rw [real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2]
      have h1 : ‖d₀.1‖ ^ 2 = ∑ j : Fin p, (v (Sum.inl j)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show v (Sum.inl j) = d₀.1 j by simp [E, v], Real.norm_eq_abs, sq_abs]
      have h2 : ‖d₀.2‖ ^ 2 = ∑ j : Fin q, (v (Sum.inr j)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show v (Sum.inr j) = d₀.2 j by simp [E, v], Real.norm_eq_abs, sq_abs]
      change ‖d₀.1‖ ^ 2 + ‖d₀.2‖ ^ 2 = dotProduct v v
      rw [h1, h2, dotProduct, Fintype.sum_sum_type]; simp_rw [sq]
    have hval : ⟪(H_clm d₀).1, d₀.1⟫ + ⟪(H_clm d₀).2, d₀.2⟫ + barEta * ⟪d, d⟫ = φ'' t := by
      have hH_eq := line_inner_hess_eq_dotProduct n X Z Y Λ (γ₀ t) d
      dsimp only [φ'', H, H_clm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [hH_eq, hdot_norm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact (hval ▸ (hd12.add hd3)).hasDerivWithinAt
  have hφ''_nn : ∀ t ∈ interior (Icc (0 : ℝ) 1), 0 ≤ φ'' t := fun t ht ↦ by
    simpa only [φ'', star_trivial] using (posSemidef_hessLmeDiagNegLogLik_add_barEta_one n X Z Y Λ
      hΛ (β := (γ₀ t).1) (γ := (γ₀ t).2)
      (hγ₀_mem t (interior_subset ht))).dotProduct_mulVec_nonneg v
  have hcomb := (convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hφ_cont hφ' hφ''
    hφ''_nn).2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) ha hb hab
  have hpt : a • x + b • y = γ b := by
    dsimp [γ, d]; rw [show a = 1 - b from by linarith]; module
  rw [show a • (0 : ℝ) + b • 1 = b by simp] at hcomb; dsimp only [φ] at hcomb
  simp only [← hγ₀_eq, show γ 0 = x by simp [γ], show γ 1 = y by simp [γ, d],
    smul_eq_mul] at hcomb
  simpa only [hpt, neg_div, neg_mul, sub_neg_eq_add, smul_eq_mul] using hcomb

/-- Strong convexity of `couplingQuad η (· - w)` with modulus `η` on
`WithLp 2 (Euc p × Euc q)`. -/
theorem strongConvexOn_couplingQuad {p q : ℕ} (η : ℝ) (w : Euc p × Euc q) :
    StrongConvexOn (Set.univ : Set (WithLp 2 (Euc p × Euc q))) η
      (fun x : WithLp 2 (Euc p × Euc q) ↦
        couplingQuad η ((WithLp.ofLp x).1 - w.1) ((WithLp.ofLp x).2 - w.2)) := by
  rw [strongConvexOn_iff_convex]
  let L : WithLp 2 (Euc p × Euc q) → ℝ := fun x ↦
    -η * (⟪(WithLp.ofLp x).1, w.1⟫ + ⟪(WithLp.ofLp x).2, w.2⟫) +
      (η / 2) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
  have heq : (fun x : WithLp 2 (Euc p × Euc q) ↦
      couplingQuad η ((WithLp.ofLp x).1 - w.1) ((WithLp.ofLp x).2 - w.2) -
        η / 2 * ‖x‖ ^ 2) = L := by
    ext x
    rw [couplingQuad_def, WithLp.prod_norm_sq_eq_of_L2]
    change (η / 2) * (‖(WithLp.ofLp x).1 - w.1‖ ^ 2 + ‖(WithLp.ofLp x).2 - w.2‖ ^ 2) -
        η / 2 * (‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2) = L x
    rw [norm_sub_sq_real _ _, norm_sub_sq_real _ _]; dsimp [L]; ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp [L]; simp only [inner_add_left, inner_smul_left, conj_trivial]
  have hc : (η / 2) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) =
      (a + b) * ((η / 2) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) := by rw [hab, one_mul]
  linarith

/-- Strong convexity of $x \mapsto \mathcal{L}(x) + \kappa_\eta(x - w)$ on
`WithLp.ofLp ⁻¹' nonnegCone p q` with modulus $\eta - \bar\eta$. -/
theorem strongConvexOn_lmeDiagNegLogLik_add_couplingQuad {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) (η : ℝ) (w : Euc p × Euc q) :
    StrongConvexOn (WithLp.ofLp ⁻¹' nonnegCone p q : Set (WithLp 2 (Euc p × Euc q)))
      (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))
      (fun x : WithLp 2 (Euc p × Euc q) ↦
        lmeDiagNegLogLik n X Z Y Λ (WithLp.ofLp x).1 (WithLp.ofLp x).2 +
          couplingQuad η ((WithLp.ofLp x).1 - w.1) ((WithLp.ofLp x).2 - w.2)) := by
  have hK : StrongConvexOn (WithLp.ofLp ⁻¹' nonnegCone p q : Set (WithLp 2 (Euc p × Euc q))) η
      (fun x : WithLp 2 (Euc p × Euc q) ↦
        couplingQuad η ((WithLp.ofLp x).1 - w.1) ((WithLp.ofLp x).2 - w.2)) :=
    ⟨convex_preimage_nonnegCone p q, fun _ _ _ _ _ _ ha hb hab ↦
      (strongConvexOn_couplingQuad η w).2 trivial trivial ha hb hab⟩
  refine ((strongConvexOn_lmeDiagNegLogLik n X Z Y Λ hΛ).add hK).mono fun r ↦ ?_
  dsimp only [Pi.add_apply]; linarith

/-- Convexity of $x \mapsto \mathcal{L}(x) + \kappa_\eta(x - w)$ on
`WithLp.ofLp ⁻¹' nonnegCone p q` whenever $\bar\eta \le \eta$. -/
theorem convexOn_lmeDiagNegLogLik_add_couplingQuad {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) ≤ η)
    (w : Euc p × Euc q) :
    ConvexOn ℝ (WithLp.ofLp ⁻¹' nonnegCone p q : Set (WithLp 2 (Euc p × Euc q)))
      (fun x : WithLp 2 (Euc p × Euc q) ↦
        lmeDiagNegLogLik n X Z Y Λ (WithLp.ofLp x).1 (WithLp.ofLp x).2 +
          couplingQuad η ((WithLp.ofLp x).1 - w.1) ((WithLp.ofLp x).2 - w.2)) :=
  (strongConvexOn_lmeDiagNegLogLik_add_couplingQuad n X Z Y Λ hΛ η w).convexOn fun r ↦
    mul_nonneg (div_nonneg (sub_nonneg.mpr hη) zero_le_two) (sq_nonneg r)

/-- Strict convexity of $x \mapsto \mathcal{L}(x) + \kappa_\eta(x - w)$ on
`WithLp.ofLp ⁻¹' nonnegCone p q` whenever $\eta > \bar\eta$. -/
theorem strictConvexOn_lmeDiagNegLogLik_add_couplingQuad {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (w : Euc p × Euc q) :
    StrictConvexOn ℝ (WithLp.ofLp ⁻¹' nonnegCone p q : Set (WithLp 2 (Euc p × Euc q)))
      (fun x : WithLp 2 (Euc p × Euc q) ↦
        lmeDiagNegLogLik n X Z Y Λ (WithLp.ofLp x).1 (WithLp.ofLp x).2 +
          couplingQuad η ((WithLp.ofLp x).1 - w.1) ((WithLp.ofLp x).2 - w.2)) :=
  (strongConvexOn_lmeDiagNegLogLik_add_couplingQuad n X Z Y Λ hΛ η w).strictConvexOn
    (sub_pos.mpr hη)

private lemma coe_add_le_coe_iff {a b : ℝ} {z : EReal} (hz : z ≠ ⊥) :
    ((a : EReal) + z ≤ (b : EReal)) ↔ z ≤ ((b - a : ℝ) : EReal) := by
  induction z using EReal.rec with
  | bot => exact absurd rfl hz
  | top => simp only [EReal.coe_add_top, top_le_iff, EReal.coe_ne_top]
  | coe c =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

private lemma nonneg_of_logBarrier_le_coe {q : ℕ} {μ r : ℝ} (hμ : 0 ≤ μ) {γ : Euc q}
    (h : logBarrier q μ γ ≤ (r : EReal)) : ∀ j, 0 ≤ γ j := by
  by_contra hnot
  rw [logBarrier_eq_top_of_not_nonneg hμ hnot, top_le_iff] at h
  exact EReal.coe_ne_top r h

/-- Joint convexity of the real epigraph of `x ↦ relaxedInnerObj n X Z Y Λ η μ x w` when
`0 ≤ μ` and `weakConvexityBarEta ≤ η`. -/
theorem convex_epigraph_relaxedInnerObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ} (hμ : 0 ≤ μ)
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) ≤ η)
    (w : Euc p × Euc q) :
    Convex ℝ {p : (Euc p × Euc q) × ℝ | relaxedInnerObj n X Z Y Λ η μ p.1 w ≤ (p.2 : EReal)} := by
  let g : Euc p × Euc q → ℝ := fun x ↦
    lmeDiagNegLogLik n X Z Y Λ x.1 x.2 + couplingQuad η (x.1 - w.1) (x.2 - w.2)
  have hg_conv : ConvexOn ℝ (nonnegCone p q) g :=
    ⟨convex_nonnegCone p q, fun x hx y hy a b ha hb hab ↦
      (convexOn_lmeDiagNegLogLik_add_couplingQuad n X Z Y Λ hΛ hη w).2
        (x := WithLp.toLp 2 x) hx (y := WithLp.toLp 2 y) hy ha hb hab⟩
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  have hrew : ∀ x : Euc p × Euc q,
      relaxedInnerObj n X Z Y Λ η μ x w = ((g x : ℝ) : EReal) + logBarrier q μ x.2 := fun x ↦ by
    rw [relaxedInnerObj_def, add_assoc, add_comm (logBarrier q μ x.2), ← add_assoc,
      ← EReal.coe_add]
  rw [hrew x₁, coe_add_le_coe_iff (logBarrier_ne_bot q μ x₁.2)] at hx₁
  rw [hrew x₂, coe_add_le_coe_iff (logBarrier_ne_bot q μ x₂.2)] at hx₂
  have hbar := convex_epigraph_logBarrier (q := q) hμ
    (x := (x₁.2, r₁ - g x₁)) (y := (x₂.2, r₂ - g x₂)) hx₁ hx₂ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hbar
  have hg_le : g (a • x₁ + b • x₂) ≤ a * g x₁ + b * g x₂ := hg_conv.2
    (nonneg_of_logBarrier_le_coe hμ hx₁) (nonneg_of_logBarrier_le_coe hμ hx₂) ha hb hab
  rw [hrew (a • x₁ + b • x₂), coe_add_le_coe_iff (logBarrier_ne_bot q μ _)]
  exact hbar.trans (by rw [EReal.coe_le_coe_iff]; linarith)

/-- First-order strong convexity inequality for the real-valued relaxed inner objective on its
effective domain, with strong convexity modulus $\eta - \bar\eta$. -/
theorem relaxedInnerObj_strongConvex_firstOrder {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ} (hμ : 0 ≤ μ)
    (w x y : Euc p × Euc q) (hx : ∀ j, 0 ≤ x.2 j) (hy : ∀ j, 0 ≤ y.2 j)
    (hx_pos : 0 < μ → ∀ j, 0 < x.2 j) (hy_pos : 0 < μ → ∀ j, 0 < y.2 j) :
    (lmeDiagNegLogLik n X Z Y Λ x.1 x.2 +
      (if 0 < μ then -μ * ∑ j : Fin q, Real.log (x.2 j / μ) else 0) +
      couplingQuad η (x.1 - w.1) (x.2 - w.2)) +
      (⟪gradBetaLmeNegLogLik n X Z Y Λ x.1 x.2 + η • (x.1 - w.1), y.1 - x.1⟫ +
        ⟪gradGammaLmeNegLogLik n X Z Y Λ x.1 x.2 +
          (WithLp.toLp 2 fun j : Fin q ↦ -μ / x.2 j) + η • (x.2 - w.2), y.2 - x.2⟫) +
      ((η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)) / 2) *
        (‖y.1 - x.1‖ ^ 2 + ‖y.2 - x.2‖ ^ 2) ≤
      lmeDiagNegLogLik n X Z Y Λ y.1 y.2 +
        (if 0 < μ then -μ * ∑ j : Fin q, Real.log (y.2 j / μ) else 0) +
        couplingQuad η (y.1 - w.1) (y.2 - w.2) := by
  let x_lp : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 x
  let y_lp : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 y
  let w_lp : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 w
  have hL_fderiv := (hasGradientAt_lmeDiagNegLogLik n X Z Y Λ (w₀ := x_lp)
    (nonnegCone_subset_lmePosDefDomain n Z Λ hΛ hx)).hasFDerivAt
  have hκ_eq : (fun z : WithLp 2 (Euc p × Euc q) ↦
      couplingQuad η ((WithLp.ofLp z).1 - w.1) ((WithLp.ofLp z).2 - w.2)) =
      fun z ↦ (η / 2) * ‖z - w_lp‖ ^ 2 := by
    ext z; rw [couplingQuad_def, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hκ_fderiv : HasFDerivAt
      (fun z : WithLp 2 (Euc p × Euc q) ↦
        couplingQuad η ((WithLp.ofLp z).1 - w.1) ((WithLp.ofLp z).2 - w.2))
      ((η / 2) • (2 • (innerSL ℝ (x_lp - w_lp)).comp
        (ContinuousLinearMap.id ℝ (WithLp 2 (Euc p × Euc q))))) x_lp := by
    rw [hκ_eq]; exact (((hasFDerivAt_id (𝕜 := ℝ) x_lp).sub_const w_lp).norm_sq).const_mul (η / 2)
  have hfo := (strongConvexOn_lmeDiagNegLogLik_add_couplingQuad n X Z Y Λ hΛ η
    w).add_add_le_of_hasFDerivWithinAt (x := x_lp) (y := y_lp) hx hy
    (hL_fderiv.add hκ_fderiv).hasFDerivWithinAt
  have hnorm_sq : ‖y_lp - x_lp‖ ^ 2 = ‖y.1 - x.1‖ ^ 2 + ‖y.2 - x.2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hg_deriv_val :
      (InnerProductSpace.toDual ℝ (WithLp 2 (Euc p × Euc q)) (WithLp.toLp 2
          (gradBetaLmeNegLogLik n X Z Y Λ x.1 x.2,
           gradGammaLmeNegLogLik n X Z Y Λ x.1 x.2)) +
        (η / 2) • (2 • (innerSL ℝ (x_lp - w_lp)).comp
          (ContinuousLinearMap.id ℝ (WithLp 2 (Euc p × Euc q))))) (y_lp - x_lp) =
      ⟪gradBetaLmeNegLogLik n X Z Y Λ x.1 x.2 + η • (x.1 - w.1), y.1 - x.1⟫ +
        ⟪gradGammaLmeNegLogLik n X Z Y Λ x.1 x.2 + η • (x.2 - w.2), y.2 - x.2⟫ := by
    dsimp only [x_lp, y_lp, w_lp]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, inner_add_left,
      inner_smul_left, conj_trivial, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hnorm_sq, hg_deriv_val] at hfo
  have hbar_le : (if 0 < μ then -μ * ∑ j : Fin q, Real.log (x.2 j / μ) else 0) +
      ⟪WithLp.toLp 2 fun j : Fin q ↦ -μ / x.2 j, y.2 - x.2⟫ ≤
      (if 0 < μ then -μ * ∑ j : Fin q, Real.log (y.2 j / μ) else 0) := by
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · have hzero : (WithLp.toLp 2 fun j : Fin q ↦ -(0 : ℝ) / x.2 j) = 0 := by ext j; simp
      rw [hzero]; simp
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hμ_pos h]
      rw [PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hxj := hx_pos hμ_pos j; have hyj := hy_pos hμ_pos j
      have hlog_diff : Real.log (y.2 j / μ) - Real.log (x.2 j / μ) =
          Real.log (y.2 j / x.2 j) := by
        rw [← Real.log_div (div_pos hyj hμ_pos).ne' (div_pos hxj hμ_pos).ne']
        congr 1; field_simp [hμ_pos.ne', hxj.ne']
      have hterm : (-μ / x.2 j) * (y.2 j - x.2 j) = -μ * (y.2 j / x.2 j - 1) := by
        field_simp [hxj.ne']
      have hmul := mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos (div_pos hyj hxj))
        (neg_nonpos.mpr hμ_pos.le)
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      rw [mul_comm (y.2 j - x.2 j), hterm]
      linarith [hmul, show -μ * Real.log (y.2 j / μ) - (-μ * Real.log (x.2 j / μ)) =
        -μ * Real.log (y.2 j / x.2 j) by rw [← hlog_diff]; ring]
  have hinner_split : ⟪gradGammaLmeNegLogLik n X Z Y Λ x.1 x.2 +
      (WithLp.toLp 2 fun j : Fin q ↦ -μ / x.2 j) + η • (x.2 - w.2), y.2 - x.2⟫ =
      ⟪gradGammaLmeNegLogLik n X Z Y Λ x.1 x.2 + η • (x.2 - w.2), y.2 - x.2⟫ +
        ⟪WithLp.toLp 2 fun j : Fin q ↦ -μ / x.2 j, y.2 - x.2⟫ := by
    rw [add_right_comm, inner_add_left]
  rw [hinner_split]; dsimp only [x_lp, y_lp] at hfo; linarith

private lemma minEigenvalue_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    minEigenvalue (1 : Matrix ι ι ℝ) Matrix.isHermitian_one = 1 := by
  apply le_antisymm
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
    have hnorm : ‖e‖ ^ 2 = 1 := by simp [e]
    have hdot : dotProduct e.ofLp ((1 : Matrix ι ι ℝ) *ᵥ e.ofLp) = 1 := by
      rw [Matrix.one_mulVec, ← hnorm, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hle := minEigenvalue_mul_norm_sq_le_dotProduct
      (1 : Matrix ι ι ℝ) Matrix.isHermitian_one e
    rw [hnorm, mul_one, hdot] at hle; exact hle
  · rw [minEigenvalue_def, Finset.le_inf'_iff]; intro k _
    let h1 : (1 : Matrix ι ι ℝ).IsHermitian := Matrix.isHermitian_one
    let v : EuclideanSpace ℝ ι := h1.eigenvectorBasis k
    have hv1 : ‖v‖ = 1 := h1.eigenvectorBasis.orthonormal.norm_eq_one k
    have hmul : v.ofLp = (h1.eigenvalues k) • v.ofLp := by
      simpa [Matrix.one_mulVec] using h1.mulVec_eigenvectorBasis k
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h0 ↦ by
      have : v = 0 := WithLp.ofLp_injective 2 h0; rw [this, norm_zero] at hv1; norm_num at hv1)
    exact (mul_right_cancel₀ hj (by
      simpa [one_mul, Pi.smul_apply, smul_eq_mul] using congrFun hmul j)).le

/-- Nontrivial (`m = 2, p = 2, q = 2`) non-vacuity witness showing `0 < weakConvexityBarEta`,
`weakConvexityBarEta < η`, Hessian positive definiteness, and strict strong convexity of the
relaxed inner objective. -/
theorem exists_weakConvexity_witness :
    ∃ (n : Fin 2 → ℕ)
      (X : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ)
      (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
      (hΛ : ∀ i, (Λ i).PosDef) (η μ : ℝ) (w : Euc 2 × Euc 2),
      0 < weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) ∧
      weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧
      0 < η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) ∧
      0 < μ ∧
      (∀ w₀ ∈ nonnegCone 2 2,
        (hessLmeDiagNegLogLik n X Z Y Λ w₀.1 w₀.2 + η • 1).PosDef) ∧
      StrongConvexOn (WithLp.ofLp ⁻¹' nonnegCone 2 2 : Set (WithLp 2 (Euc 2 × Euc 2)))
        (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))
        (fun x : WithLp 2 (Euc 2 × Euc 2) ↦
          lmeDiagNegLogLik n X Z Y Λ (WithLp.ofLp x).1 (WithLp.ofLp x).2 +
            couplingQuad η ((WithLp.ofLp x).1 - w.1) ((WithLp.ofLp x).2 - w.2)) ∧
      StrictConvexOn ℝ (WithLp.ofLp ⁻¹' nonnegCone 2 2 : Set (WithLp 2 (Euc 2 × Euc 2)))
        (fun x : WithLp 2 (Euc 2 × Euc 2) ↦
          lmeDiagNegLogLik n X Z Y Λ (WithLp.ofLp x).1 (WithLp.ofLp x).2 +
            couplingQuad η ((WithLp.ofLp x).1 - w.1) ((WithLp.ofLp x).2 - w.2)) := by
  let n : Fin 2 → ℕ := fun _ ↦ 2
  let X : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Y : ∀ i, EuclideanSpace ℝ (Fin (n i)) := fun _ ↦ 0
  let Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun _ ↦ 1
  have hΛ : ∀ i, (Λ i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hΛ_herm : ∀ i, (Λ i).IsHermitian := fun i ↦ (hΛ i).isHermitian
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    refine le_antisymm Matrix.l2_opNorm_one_le ?_
    have h0 := Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    rwa [Matrix.one_apply_eq, norm_one] at h0
  have hnuGroup_eq : ∀ i : Fin 2, nuGroup n Z Λ hΛ_herm i = (1 / 2 : ℝ) := fun i ↦ by
    rw [nuGroup_of_pos n Z Λ hΛ_herm (i := i) Nat.zero_lt_two]
    dsimp [Z, Λ, n]; rw [minEigenvalue_one, hnorm_one]; norm_num
  have hnu_eq : weakConvexityNu n Z Λ hΛ_herm = (1 / 2 : ℝ) := by
    rw [weakConvexityNu_def]
    split_ifs with hm
    · exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hnuGroup_eq i).le)
        ((hnuGroup_eq 0) ▸ Finset.le_sup' (nuGroup n Z Λ hΛ_herm) (Finset.mem_univ 0))
    · exact absurd Nat.zero_lt_two hm
  have hbarEta_eq : weakConvexityBarEta n Z Λ hΛ_herm = 1 := by
    rw [weakConvexityBarEta_def, hnu_eq]; norm_num
  refine ⟨n, X, Z, Y, Λ, hΛ, 2, 1, (0, 0), by rw [hbarEta_eq]; exact one_pos,
    by rw [hbarEta_eq]; exact one_lt_two, by rw [hbarEta_eq]; norm_num, one_pos,
    fun w₀ hw₀ ↦ (posDef_hessLmeDiagNegLogLik_add_eta n X Z Y Λ hΛ hw₀
      (by rw [hbarEta_eq]; exact one_lt_two)).1,
    strongConvexOn_lmeDiagNegLogLik_add_couplingQuad n X Z Y Λ hΛ 2 (0, 0),
    strictConvexOn_lmeDiagNegLogLik_add_couplingQuad n X Z Y Λ hΛ
      (by rw [hbarEta_eq]; exact one_lt_two) (0, 0)⟩

end RelaxedInnerObj

end Papers.arxiv_2209_10575
