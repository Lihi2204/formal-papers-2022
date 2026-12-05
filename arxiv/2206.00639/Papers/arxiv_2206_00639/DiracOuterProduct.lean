module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Dale, Alicia Herrero, Juan Antonio
   Morales-Lladosa, "Essential Fierz identities for a fermionic field", arXiv:2206.00639 (v1),
   https://arxiv.org/abs/2206.00639, DOI: https://doi.org/10.1088/1402-4896/ace1b3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00639.DiracClifford

import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.BilinearExtension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Spinor Outer Product `Z = 4 Ψ \barΨ` and Clifford Trace Algebra

This module develops the 16-element trace-orthogonal Dirac Clifford basis, the covariant Clifford
contraction maps `cliffordVecCov` and `bivectorCov` (with their anticommutation, commutation, and
Hodge-star duality identities), and proves the repaired Footnote 5 matrix
expansion `spinorOuterProd_eq` for `Z = 4 Ψ \barΨ`.

## Main declarations

- `spinorOuterProd`, `spinorOuterProd_def`, `trace_spinorOuterProd_mul`.
- `trace_gamma`, `trace_gamma5`, `trace_gamma_mul_gamma5`, `trace_gamma_mul_gamma`,
  `trace_gamma_triple`, `trace_gamma_mul_gamma_mul_gamma5`, `trace_gamma_triple_mul_gamma5`,
  `trace_gamma_four_of_pair_lt`.
- `cliffordVecCov`, `cliffordVecCov_def`, `cliffordVecCov_apply`, `cliffordVecCov_basis`,
  `cliffordVecCov_mul_add_mul`, `cliffordVecCov_mul_self`, `cliffordVecCov_mul_gamma5`,
  `trace_cliffordVecCov_mul_cliffordVecCov`, `trace_cliffordVecCov_mul_gamma5`,
  `diracAdjoint_cliffordVecCov`, `diracAdjoint_cliffordVecCov_gamma5`.
- `bivectorCov`, `bivectorCov_def`, `bivectorCov_apply`, `bivectorCov_bivector_lt`,
  `bivectorCov_wedgeOne`, `bivectorCov_eq_half_sum`, `trace_bivectorCov_mul_bivectorCov`,
  `trace_bivectorCov`, `trace_bivectorCov_mul_gamma5`, `bivectorCov_mul_gamma5`,
  `gamma5_mul_bivectorCov`, `bivectorCov_comm_cliffordVecCov`.
- `ext_exteriorPower_two`, `ext_exteriorPower_two_of_forall`.
- `spinorOuterProd_eq_cov`, `spinorOuterProd_eq`.

## Source correspondence

- `main.tex` (Footnote 5).
-/

public section

namespace Papers.arxiv_2206_00639

open scoped Matrix
open exteriorPower

/-- Scalar multiplication by `r : ℝ` on `DiracMatrix` equals scalar multiplication by
`(r : ℂ)`. -/
theorem real_smul_diracMatrix (r : ℝ) (M : DiracMatrix) : r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

/-- Spinor outer-product matrix `Z = 4 Ψ \barΨ`. -/
noncomputable def spinorOuterProd (rep : DiracGammaRep) (Ψ : DiracSpinor) : DiracMatrix :=
  (4 : ℂ) • Matrix.of (fun a b ↦ Ψ a * diracAdjoint rep Ψ b)

/-- Definitional unfolding of `spinorOuterProd`. -/
theorem spinorOuterProd_def (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    spinorOuterProd rep Ψ =
      (4 : ℂ) • Matrix.of (fun a b ↦ Ψ a * diracAdjoint rep Ψ b) := by rfl

/-- Trace formula `tr(Z M) = 4 \barΨ M Ψ`. -/
theorem trace_spinorOuterProd_mul (rep : DiracGammaRep) (Ψ : DiracSpinor) (M : DiracMatrix) :
    (spinorOuterProd rep Ψ * M).trace = 4 * (diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ)) := by
  rw [spinorOuterProd_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, dotProduct,
    Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma mul_gamma_left (rep : DiracGammaRep) {i j : Fin 4} (h : j ≠ i) (M : DiracMatrix) :
    rep.gamma j * (rep.gamma i * M) = -(rep.gamma i * (rep.gamma j * M)) := by
  rw [← Matrix.mul_assoc, gamma_anticomm rep h, Matrix.neg_mul, Matrix.mul_assoc]

private lemma mul_gamma_zero_left (rep : DiracGammaRep) (M : DiracMatrix) :
    rep.gamma 0 * (rep.gamma 0 * M) = M := by
  rw [← Matrix.mul_assoc, gamma_sq_zero, Matrix.one_mul]

/-- Trace of any Dirac gamma matrix vanishes: `tr(γ^μ) = 0`. -/
theorem trace_gamma (rep : DiracGammaRep) (μ : Fin 4) : (rep.gamma μ).trace = 0 := by
  have h5 := congrArg Matrix.trace
    (congrArg (fun M ↦ gamma5 rep * M) (gamma5_mul_gamma rep μ))
  rw [← Matrix.mul_assoc, gamma5_mul_self, Matrix.one_mul, Matrix.mul_neg, Matrix.trace_neg,
    Matrix.trace_mul_comm (gamma5 rep), Matrix.mul_assoc, gamma5_mul_self, Matrix.mul_one] at h5
  linear_combination h5 / 2

/-- Trace of `γ⁵` vanishes: `tr(γ⁵) = 0`. -/
theorem trace_gamma5 (rep : DiracGammaRep) : (gamma5 rep).trace = 0 := by
  have h0 := congrArg Matrix.trace
    (congrArg (fun M ↦ rep.gamma 0 * M) (gamma5_mul_gamma rep 0))
  rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm (rep.gamma 0), Matrix.mul_assoc,
    gamma_sq_zero, Matrix.mul_one, ← Matrix.mul_assoc, gamma_sq_zero, Matrix.one_mul] at h0
  linear_combination h0 / 2

/-- Trace of `γ^μ γ⁵` vanishes. -/
theorem trace_gamma_mul_gamma5 (rep : DiracGammaRep) (μ : Fin 4) :
    (rep.gamma μ * gamma5 rep).trace = 0 := by
  have h := congrArg Matrix.trace (gamma5_mul_gamma rep μ)
  rw [Matrix.trace_neg, Matrix.trace_mul_comm] at h; linear_combination h / 2

/-- Trace of a product of two gamma matrices: `tr(γ^μ γ^ν) = -4 g_{μν}`. -/
theorem trace_gamma_mul_gamma (rep : DiracGammaRep) (μ ν : Fin 4) :
    (rep.gamma μ * rep.gamma ν).trace =
      -4 * (minkowskiBilin (minkowskiBasis μ) (minkowskiBasis ν) : ℂ) := by
  have h := congrArg Matrix.trace (gamma_mul_add_gamma_mul rep μ ν)
  have htr1 : (1 : DiracMatrix).trace = 4 := by simp
  rw [Matrix.trace_add, Matrix.trace_mul_comm (rep.gamma ν), ← two_mul, Matrix.trace_smul,
    htr1, smul_eq_mul] at h
  linear_combination h / 2

private lemma exists_ne_three (α β μ : Fin 4) : ∃ l : Fin 4, l ≠ α ∧ l ≠ β ∧ l ≠ μ := by
  fin_cases α <;> fin_cases β <;> fin_cases μ <;> decide

private lemma trace_eq_zero_of_conj_gamma (rep : DiracGammaRep) (l : Fin 4) {M : DiracMatrix}
    (h : rep.gamma l * M * rep.gamma l = -(M * (rep.gamma l * rep.gamma l))) :
    M.trace = 0 := by
  have htr := congrArg Matrix.trace h
  rw [Matrix.trace_mul_comm (rep.gamma l * M), ← Matrix.mul_assoc, gamma_sq rep l,
    smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one] at htr
  simp only [Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul] at htr
  have hnz : (-minkowskiBilin (minkowskiBasis l) (minkowskiBasis l) : ℂ) ≠ 0 := by
    rw [minkowskiBilin_basis]; fin_cases l <;> simp
  exact (mul_eq_zero.mp (by linear_combination htr :
    (2 : ℂ) * (-minkowskiBilin (minkowskiBasis l) (minkowskiBasis l) : ℂ) * M.trace =
      0)).resolve_left (mul_ne_zero (by norm_num) hnz)

/-- Trace of any triple product `γ^α γ^β γ^μ` vanishes. -/
theorem trace_gamma_triple (rep : DiracGammaRep) (α β μ : Fin 4) :
    (rep.gamma α * rep.gamma β * rep.gamma μ).trace = 0 := by
  obtain ⟨l, hlα, hlβ, hlμ⟩ := exists_ne_three α β μ
  refine trace_eq_zero_of_conj_gamma rep l ?_
  simp only [Matrix.mul_assoc]
  rw [mul_gamma_left rep hlα, mul_gamma_left rep hlβ, mul_gamma_left rep hlμ]
  simp only [Matrix.mul_neg, neg_neg]

/-- Trace of `γ^α γ^β γ⁵` vanishes. -/
theorem trace_gamma_mul_gamma_mul_gamma5 (rep : DiracGammaRep) (α β : Fin 4) :
    (rep.gamma α * rep.gamma β * gamma5 rep).trace = 0 := by
  by_cases hab : α = β
  · subst hab
    rw [gamma_sq rep α, smul_mul_assoc, Matrix.one_mul, Matrix.trace_smul, trace_gamma5,
      smul_zero]
  · obtain ⟨l, hlα, hlβ, _⟩ := exists_ne_three α β α
    refine trace_eq_zero_of_conj_gamma rep l ?_
    have h5l : rep.gamma l * gamma5 rep = -(gamma5 rep * rep.gamma l) := by
      rw [gamma5_mul_gamma, neg_neg]
    simp only [Matrix.mul_assoc]
    rw [mul_gamma_left rep hlα, mul_gamma_left rep hlβ,
      ← Matrix.mul_assoc (rep.gamma l) (gamma5 rep), h5l, Matrix.neg_mul, Matrix.mul_assoc]
    simp only [Matrix.mul_neg, neg_neg]

/-- Trace of `γ^α γ^β γ^μ γ⁵` vanishes. -/
theorem trace_gamma_triple_mul_gamma5 (rep : DiracGammaRep) (α β μ : Fin 4) :
    (rep.gamma α * rep.gamma β * rep.gamma μ * gamma5 rep).trace = 0 := by
  by_cases hab : α = β
  · subst hab; rw [gamma_sq rep α]; simp [trace_gamma_mul_gamma5]
  · by_cases ham : α = μ
    · subst ham
      rw [Matrix.mul_assoc (rep.gamma α) (rep.gamma β) (rep.gamma α),
        gamma_anticomm rep (Ne.symm hab), Matrix.mul_neg, Matrix.neg_mul,
        ← Matrix.mul_assoc (rep.gamma α), gamma_sq rep α]
      simp [trace_gamma_mul_gamma5]
    · by_cases hbm : β = μ
      · subst hbm; rw [Matrix.mul_assoc (rep.gamma α) (rep.gamma β) (rep.gamma β), gamma_sq rep β]
        simp [trace_gamma_mul_gamma5]
      · refine trace_eq_zero_of_conj_gamma rep α ?_
        have h5a : rep.gamma α * gamma5 rep = -(gamma5 rep * rep.gamma α) := by
          rw [gamma5_mul_gamma, neg_neg]
        simp only [Matrix.mul_assoc]
        rw [mul_gamma_left rep hab, mul_gamma_left rep ham,
          ← Matrix.mul_assoc (rep.gamma α) (gamma5 rep), h5a, Matrix.neg_mul, Matrix.mul_assoc]
        simp only [Matrix.mul_neg, neg_neg]

/-- Trace of ordered bivector gamma products `(γ^a γ^b)(γ^c γ^d)` (`a < b`, `c < d`). -/
theorem trace_gamma_four_of_pair_lt (rep : DiracGammaRep) {a b c d : Fin 4}
    (hab : a < b) (hcd : c < d) :
    (rep.gamma a * rep.gamma b * (rep.gamma c * rep.gamma d)).trace =
      if a = c ∧ b = d then
        -4 * (minkowskiBilin (minkowskiBasis a) (minkowskiBasis a) *
          minkowskiBilin (minkowskiBasis b) (minkowskiBasis b) : ℂ)
      else 0 := by
  have htr1 : (1 : DiracMatrix).trace = 4 := by simp
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd; simp only [↓reduceIte, and_self]
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (rep.gamma a) (rep.gamma b) (rep.gamma a),
        gamma_anticomm rep hab.ne', Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
        gamma_sq rep a, Matrix.mul_assoc, gamma_sq rep b]
      simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.trace_neg,
        Matrix.trace_smul, htr1, smul_eq_mul]; ring
    · simp only [hbd, and_false, ↓reduceIte]
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (rep.gamma a) (rep.gamma b) (rep.gamma a),
        gamma_anticomm rep hab.ne', Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
        gamma_sq rep a]
      simp only [smul_mul_assoc, Matrix.one_mul, Matrix.trace_neg, Matrix.trace_smul,
        trace_gamma_mul_gamma, minkowskiBilin_basis, hbd, ↓reduceIte, Complex.ofReal_zero,
        mul_zero, smul_zero, neg_zero]
  · simp only [hac, false_and, ↓reduceIte]
    by_cases hbd : b = d
    · subst hbd
      rw [Matrix.mul_assoc (rep.gamma a) (rep.gamma b) (rep.gamma c * rep.gamma b),
        ← Matrix.mul_assoc (rep.gamma b) (rep.gamma c) (rep.gamma b), gamma_anticomm rep hcd.ne',
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, gamma_sq rep b]
      simp only [mul_smul_comm, Matrix.mul_one, Matrix.trace_neg, Matrix.trace_smul,
        trace_gamma_mul_gamma, minkowskiBilin_basis, hac, ↓reduceIte, Complex.ofReal_zero,
        mul_zero, smul_zero, neg_zero]
    · by_cases had : a = d
      · subst had
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          Matrix.mul_assoc (rep.gamma c) (rep.gamma a) (rep.gamma a), gamma_sq rep a]
        simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_one, Matrix.trace_smul,
          trace_gamma_mul_gamma, minkowskiBilin_basis, (show c ≠ b by omega), ↓reduceIte,
          Complex.ofReal_zero, mul_zero, smul_zero]
      · by_cases hbc : b = c
        · subst hbc
          rw [← Matrix.mul_assoc, Matrix.mul_assoc (rep.gamma a) (rep.gamma b) (rep.gamma b),
            gamma_sq rep b]
          simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_one, Matrix.trace_smul,
            trace_gamma_mul_gamma, minkowskiBilin_basis, (show a ≠ d by omega), ↓reduceIte,
            Complex.ofReal_zero, mul_zero, smul_zero]
        · have h0123 : (rep.gamma 0 * (rep.gamma 1 * (rep.gamma 2 * rep.gamma 3))).trace = 0 := by
            rw [show rep.gamma 0 * (rep.gamma 1 * (rep.gamma 2 * rep.gamma 3)) =
                Complex.I • gamma5 rep by
              rw [gamma5_def, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
              simp only [Matrix.mul_assoc], Matrix.trace_smul, trace_gamma5, smul_zero]
          have h0213 : (rep.gamma 0 * (rep.gamma 2 * (rep.gamma 1 * rep.gamma 3))).trace = 0 := by
            rw [mul_gamma_left rep (by decide : (2 : Fin 4) ≠ 1), Matrix.mul_neg,
              Matrix.trace_neg, h0123, neg_zero]
          have h0312 : (rep.gamma 0 * (rep.gamma 3 * (rep.gamma 1 * rep.gamma 2))).trace = 0 := by
            rw [mul_gamma_left rep (by decide : (3 : Fin 4) ≠ 1)]
            simp only [Matrix.mul_neg, Matrix.trace_neg]
            rw [gamma_anticomm rep (by decide : (3 : Fin 4) ≠ 2)]
            simp only [Matrix.mul_neg, Matrix.trace_neg, neg_neg, h0123]
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> dsimp <;>
            first | exact absurd hab (by decide) | exact absurd hcd (by decide) |
              exact absurd hac (by decide) | exact absurd hbd (by decide) |
              exact absurd had (by decide) | exact absurd hbc (by decide) |
              (simp only [Matrix.mul_assoc]; first | exact h0123 | exact h0213 | exact h0312) |
              (rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc];
                first | exact h0312 | exact h0213 | exact h0123)

/-- Covariant Clifford contraction `u_μ γ^μ` of a spacetime vector `u : MinkowskiVec`. -/
noncomputable def cliffordVecCov (rep : DiracGammaRep) : MinkowskiVec →ₗ[ℝ] DiracMatrix where
  toFun u := ∑ α : Fin 4, (minkowskiBilin u (minkowskiBasis α) : ℂ) • rep.gamma α
  map_add' u w := by
    simp only [map_add, LinearMap.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Complex.coe_smul (c : ℝ), smul_smul]

/-- Definitional unfolding of `cliffordVecCov`. -/
theorem cliffordVecCov_def (rep : DiracGammaRep) :
    (cliffordVecCov rep : MinkowskiVec → DiracMatrix) =
      fun u ↦ ∑ α : Fin 4, (minkowskiBilin u (minkowskiBasis α) : ℂ) • rep.gamma α := by rfl

/-- Application formula `cliffordVecCov rep u = ∑_α g(u, e_α) γ^α`. -/
theorem cliffordVecCov_apply (rep : DiracGammaRep) (u : MinkowskiVec) :
    cliffordVecCov rep u =
      ∑ α : Fin 4, (minkowskiBilin u (minkowskiBasis α) : ℂ) • rep.gamma α := by rfl

/-- On basis vectors, `cliffordVecCov rep (e_μ) = g_{μμ} γ^μ`. -/
theorem cliffordVecCov_basis (rep : DiracGammaRep) (μ : Fin 4) :
    cliffordVecCov rep (minkowskiBasis μ) =
      (minkowskiBilin (minkowskiBasis μ) (minkowskiBasis μ) : ℂ) • rep.gamma μ := by
  rw [cliffordVecCov_apply]
  rw [Finset.sum_eq_single μ (fun α _ h ↦ by
    rw [minkowskiBilin_basis, ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm h),
      Complex.ofReal_zero, zero_smul]) (by simp)]

/-- Square of each diagonal basis metric coefficient is `1`. -/
theorem minkowskiBilin_basis_sq (α : Fin 4) :
    minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) ^ 2 = 1 := by
  rw [minkowskiBilin_basis]; fin_cases α <;> norm_num

/-- Diagonal basis expansion `g(u, w) = ∑_α g(u, e_α) g(w, e_α) g_{αα}`. -/
theorem minkowskiBilin_eq_sum_diag (u w : MinkowskiVec) :
    minkowskiBilin u w = ∑ α : Fin 4, minkowskiBilin u (minkowskiBasis α) *
      minkowskiBilin w (minkowskiBasis α) *
      minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) := by
  have hdiag : ∀ v : MinkowskiVec, ∀ α : Fin 4,
      minkowskiBasis.repr v α * minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) =
        minkowskiBilin v (minkowskiBasis α) := fun v α ↦ by
    conv_rhs => rw [← minkowskiBasis.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single α (fun β _ h ↦ by
      rw [minkowskiBilin_basis, ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), mul_zero])
      (by simp)]
  rw [minkowskiBilin_eq_sum_repr]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single α (fun β _ h ↦ by
    rw [minkowskiBilin_basis, ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm h), mul_zero])
    (by simp), ← hdiag u α, ← hdiag w α]
  have ha := minkowskiBilin_basis_sq α
  linear_combination -(minkowskiBasis.repr u α * minkowskiBasis.repr w α *
    minkowskiBilin (minkowskiBasis α) (minkowskiBasis α)) * ha

/-- Clifford anticommutation for covariant contractions: `{u_μ γ^μ, w_ν γ^ν} = -2 g(u, w) I`. -/
theorem cliffordVecCov_mul_add_mul (rep : DiracGammaRep) (u w : MinkowskiVec) :
    cliffordVecCov rep u * cliffordVecCov rep w + cliffordVecCov rep w * cliffordVecCov rep u =
      (-2 * (minkowskiBilin u w : ℂ)) • (1 : DiracMatrix) := by
  rw [cliffordVecCov_apply, cliffordVecCov_apply]
  simp only [Finset.sum_mul]; simp only [Finset.mul_sum, smul_mul_smul_comm]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  trans ∑ α : Fin 4, ∑ β : Fin 4,
      ((minkowskiBilin u (minkowskiBasis α) : ℂ) * (minkowskiBilin w (minkowskiBasis β) : ℂ) *
        (-2 * (minkowskiBilin (minkowskiBasis α) (minkowskiBasis β) : ℂ))) •
        (1 : DiracMatrix)
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [mul_comm (minkowskiBilin w (minkowskiBasis β) : ℂ), ← smul_add, gamma_mul_add_gamma_mul,
        smul_smul]
  · simp only [← Finset.sum_smul]; congr 1
    rw [minkowskiBilin_eq_sum_diag]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single α (fun β _ hba ↦ by
      simp only [minkowskiBilin_basis, hba.symm, ↓reduceIte, Complex.ofReal_zero, mul_zero])
      (by simp)]
    ring

/-- Square of a covariant vector contraction: `(u_μ γ^μ)² = -g(u, u) I`. -/
theorem cliffordVecCov_mul_self (rep : DiracGammaRep) (u : MinkowskiVec) :
    cliffordVecCov rep u * cliffordVecCov rep u =
      (-minkowskiBilin u u : ℂ) • (1 : DiracMatrix) := by
  have h2 : (2 : ℂ) • (cliffordVecCov rep u * cliffordVecCov rep u) =
      (2 : ℂ) • ((-minkowskiBilin u u : ℂ) • (1 : DiracMatrix)) := by
    rw [two_smul, cliffordVecCov_mul_add_mul, smul_smul]; congr 1; ring
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2

/-- Anticommutation of `cliffordVecCov` with `γ⁵`. -/
theorem cliffordVecCov_mul_gamma5 (rep : DiracGammaRep) (u : MinkowskiVec) :
    cliffordVecCov rep u * gamma5 rep = -(gamma5 rep * cliffordVecCov rep u) := by
  simp only [cliffordVecCov_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, gamma5_mul_gamma, smul_neg, neg_neg]

/-- Trace of a product of two covariant vector contractions: `tr(c(u) c(w)) = -4 g(u, w)`. -/
theorem trace_cliffordVecCov_mul_cliffordVecCov (rep : DiracGammaRep) (u w : MinkowskiVec) :
    (cliffordVecCov rep u * cliffordVecCov rep w).trace = -4 * (minkowskiBilin u w : ℂ) := by
  have h := congrArg Matrix.trace (cliffordVecCov_mul_add_mul rep u w)
  have htr1 : (1 : DiracMatrix).trace = 4 := by simp
  rw [Matrix.trace_add, Matrix.trace_mul_comm (cliffordVecCov rep w), ← two_mul,
    Matrix.trace_smul, htr1, smul_eq_mul] at h
  linear_combination h / 2

/-- Trace of `c(u) c(w) γ⁵` vanishes. -/
theorem trace_cliffordVecCov_mul_gamma5 (rep : DiracGammaRep) (u w : MinkowskiVec) :
    (cliffordVecCov rep u * cliffordVecCov rep w * gamma5 rep).trace = 0 := by
  simp only [cliffordVecCov_apply, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
    smul_mul_assoc, Matrix.trace_smul, mul_smul_comm, smul_eq_mul]
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
  rw [trace_gamma_mul_gamma_mul_gamma5, mul_zero, mul_zero]

/-- Dirac expectation `\barΨ c(u) Ψ = g(u, J)`. -/
theorem diracAdjoint_cliffordVecCov (rep : DiracGammaRep) (Ψ : DiracSpinor) (u : MinkowskiVec) :
    diracAdjoint rep Ψ ⬝ᵥ (cliffordVecCov rep u *ᵥ Ψ) =
      (minkowskiBilin u (vectorCurrent rep Ψ) : ℂ) := by
  simp only [cliffordVecCov_apply, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, ← vectorCurrentComp_cast]
  rw [vectorCurrent_def, map_sum]; push_cast
  exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul]; push_cast; ring

/-- Dirac expectation `\barΨ c(u) γ⁵ Ψ = g(u, K)`. -/
theorem diracAdjoint_cliffordVecCov_gamma5 (rep : DiracGammaRep) (Ψ : DiracSpinor)
    (u : MinkowskiVec) :
    diracAdjoint rep Ψ ⬝ᵥ ((cliffordVecCov rep u * gamma5 rep) *ᵥ Ψ) =
      (minkowskiBilin u (axialCurrent rep Ψ) : ℂ) := by
  simp only [cliffordVecCov_apply, Finset.sum_mul, Matrix.sum_mulVec, dotProduct_sum,
    smul_mul_assoc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← axialCurrentComp_cast]
  rw [axialCurrent_def, map_sum]; push_cast
  exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul]; push_cast; ring

private def pairLtEquivFin6 : { p : Fin 4 × Fin 4 // p.1 < p.2 } ≃ Fin 6 where
  toFun p := match p.1.1, p.1.2 with
    | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 1, 2 => 3 | 1, 3 => 4 | _, _ => 5
  invFun := ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
    ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩]
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl
  right_inv k := by fin_cases k <;> rfl

private lemma eq_sum_lt_smul_bivector (S : ⋀[ℝ]^2 MinkowskiVec) :
    S = ∑ p : { p : Fin 4 × Fin 4 // p.1 < p.2 },
      minkowskiBasis.bivectorCoord p.1.1 p.1.2 p.2 S •
        minkowskiBasis.bivector p.1.1 p.1.2 := by
  rw [Fintype.sum_equiv pairLtEquivFin6 _ (fun k ↦
    minkowskiBasis.bivectorCoord (pairLtEquivFin6.symm k).1.1
      (pairLtEquivFin6.symm k).1.2 (pairLtEquivFin6.symm k).2 S •
      minkowskiBasis.bivector (pairLtEquivFin6.symm k).1.1
        (pairLtEquivFin6.symm k).1.2) (fun _ ↦ by simp)]
  simp only [Fin.sum_univ_six]
  conv_lhs => rw [minkowskiBasis.eq_sum_bivectorCoord_smul_bivector S]
  dsimp [pairLtEquivFin6]

/-- Covariant Clifford bivector contraction `(1 / 2) S_{μν} γ^μ γ^ν` of a 2-form `S`. -/
noncomputable def bivectorCov (rep : DiracGammaRep) : ⋀[ℝ]^2 MinkowskiVec →ₗ[ℝ] DiracMatrix :=
  ∑ p : { p : Fin 4 × Fin 4 // p.1 < p.2 },
    ((minkowskiBilin.exteriorPower 2).flip (minkowskiBasis.bivector p.1.1 p.1.2)).smulRight
      (rep.gamma p.1.1 * rep.gamma p.1.2)

/-- Definitional unfolding of `bivectorCov`. -/
theorem bivectorCov_def (rep : DiracGammaRep) :
    bivectorCov rep = ∑ p : { p : Fin 4 × Fin 4 // p.1 < p.2 },
      ((minkowskiBilin.exteriorPower 2).flip (minkowskiBasis.bivector p.1.1 p.1.2)).smulRight
        (rep.gamma p.1.1 * rep.gamma p.1.2) := by rfl

/-- Ordered basis sum formula for `bivectorCov rep S`. -/
theorem bivectorCov_apply (rep : DiracGammaRep) (S : ⋀[ℝ]^2 MinkowskiVec) :
    bivectorCov rep S =
      ∑ p : { p : Fin 4 × Fin 4 // p.1 < p.2 },
        ((minkowskiBilin.exteriorPower 2 S (minkowskiBasis.bivector p.1.1 p.1.2) : ℝ) : ℂ) •
          (rep.gamma p.1.1 * rep.gamma p.1.2) := by
  simp only [bivectorCov_def, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    real_smul_diracMatrix]
  rfl

private lemma minkowskiBilin_exteriorPower_bivector_lt {i j a b : Fin 4}
    (hij : i < j) (hab : a < b) :
    minkowskiBilin.exteriorPower 2 (minkowskiBasis.bivector i j)
        (minkowskiBasis.bivector a b) =
      if i = a ∧ j = b then
        minkowskiBilin (minkowskiBasis i) (minkowskiBasis i) *
          minkowskiBilin (minkowskiBasis j) (minkowskiBasis j)
      else 0 := by
  rw [Module.Basis.bivector_def, Module.Basis.bivector_def,
    LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, minkowskiBilin_basis]
  by_cases h : i = a ∧ j = b
  · rcases h with ⟨rfl, rfl⟩; simp [hij.ne, hij.ne']
  · simp only [h, ↓reduceIte]
    have h2 : ¬(i = b ∧ j = a) := fun ⟨h1', h2'⟩ ↦ by omega
    by_cases hia : i = a <;> by_cases hjb : j = b <;>
      by_cases hib : i = b <;> by_cases hja : j = a <;> simp_all

/-- Action of `bivectorCov` on an ordered basis bivector `e_i ∧ e_j` (`i < j`). -/
theorem bivectorCov_bivector_lt (rep : DiracGammaRep) {i j : Fin 4} (hij : i < j) :
    bivectorCov rep (minkowskiBasis.bivector i j) =
      (minkowskiBilin (minkowskiBasis i) (minkowskiBasis i) *
        minkowskiBilin (minkowskiBasis j) (minkowskiBasis j) : ℂ) •
          (rep.gamma i * rep.gamma j) := by
  rw [bivectorCov_apply, Finset.sum_eq_single ⟨(i, j), hij⟩]
  · simp [minkowskiBilin_exteriorPower_bivector_lt hij hij]
  · intro ⟨⟨a, b⟩, hab⟩ _ hne
    have hne' : ¬(i = a ∧ j = b) := fun ⟨h1, h2⟩ ↦ hne (Subtype.ext (Prod.ext h1.symm h2.symm))
    simp [minkowskiBilin_exteriorPower_bivector_lt hij hab, hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Covariant bivector image of a simple wedge `x ∧ y`: `biv(x ∧ y) = (1/2) [c(x), c(y)]`. -/
theorem bivectorCov_wedgeOne (rep : DiracGammaRep) (x y : MinkowskiVec) :
    bivectorCov rep (wedgeOne x y) =
      (1 / 2 : ℂ) • (cliffordVecCov rep x * cliffordVecCov rep y -
        cliffordVecCov rep y * cliffordVecCov rep x) := by
  have hord : ∀ {a b : Fin 4}, a < b →
      bivectorCov rep (wedgeOne (minkowskiBasis a) (minkowskiBasis b)) =
        (1 / 2 : ℂ) • (cliffordVecCov rep (minkowskiBasis a) *
          cliffordVecCov rep (minkowskiBasis b) -
          cliffordVecCov rep (minkowskiBasis b) * cliffordVecCov rep (minkowskiBasis a)) := by
    intro a b hab
    rw [wedgeOne_apply, ← Module.Basis.bivector_def, bivectorCov_bivector_lt rep hab,
      cliffordVecCov_basis, cliffordVecCov_basis]
    simp only [smul_mul_smul_comm, gamma_anticomm rep hab.ne']
    rw [mul_comm (minkowskiBilin (minkowskiBasis b) (minkowskiBasis b) : ℂ), ← smul_sub,
      sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]; congr 1; ring
  have hbas : ∀ i j : Fin 4,
      bivectorCov rep (wedgeOne (minkowskiBasis i) (minkowskiBasis j)) =
        (1 / 2 : ℂ) • (cliffordVecCov rep (minkowskiBasis i) *
          cliffordVecCov rep (minkowskiBasis j) -
          cliffordVecCov rep (minkowskiBasis j) *
          cliffordVecCov rep (minkowskiBasis i)) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hord hij
    · simp [wedgeOne_self]
    · rw [wedgeOne_swap, map_neg, hord hji, ← smul_neg, neg_sub]
  conv_lhs => rw [← minkowskiBasis.sum_repr x, ← minkowskiBasis.sum_repr y]
  conv_rhs => rw [← minkowskiBasis.sum_repr x, ← minkowskiBasis.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, real_smul_diracMatrix,
    hbas, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_sub,
    smul_smul]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1 <;> (congr 1; push_cast; ring)

/-- Full-sum expression `bivectorCov rep S = (1/2) ∑_{μ, ν} S_{μν} γ^μ γ^ν`. -/
theorem bivectorCov_eq_half_sum (rep : DiracGammaRep) (S : ⋀[ℝ]^2 MinkowskiVec) :
    bivectorCov rep S =
      (1 / 2 : ℂ) • ∑ μ : Fin 4, ∑ ν : Fin 4,
        ((minkowskiBilin.exteriorPower 2 S
          (wedgeOne (minkowskiBasis μ) (minkowskiBasis ν)) : ℝ) : ℂ) •
          (rep.gamma μ * rep.gamma ν) := by
  let f : Fin 4 → Fin 4 → DiracMatrix := fun μ ν ↦
    ((minkowskiBilin.exteriorPower 2 S
      (wedgeOne (minkowskiBasis μ) (minkowskiBasis ν)) : ℝ) : ℂ) •
      (rep.gamma μ * rep.gamma ν)
  have hf_diag : ∀ μ : Fin 4, f μ μ = 0 := fun μ ↦ by simp [f, wedgeOne_self]
  have hf_symm : ∀ μ ν : Fin 4, μ ≠ ν → f ν μ = f μ ν := fun μ ν h ↦ by
    dsimp only [f]
    rw [wedgeOne_swap, map_neg, Complex.ofReal_neg, gamma_anticomm rep h, smul_neg, neg_smul]
  change _ = (1 / 2 : ℂ) • ∑ μ : Fin 4, ∑ ν : Fin 4, f μ ν
  rw [bivectorCov_apply, Fintype.sum_equiv pairLtEquivFin6 _ (fun k ↦
    f (pairLtEquivFin6.symm k).1.1 (pairLtEquivFin6.symm k).1.2)
    (fun p ↦ by simp [f, Module.Basis.bivector_def, ← wedgeOne_apply])]
  simp only [Fin.sum_univ_six, Fin.sum_univ_four]
  dsimp [pairLtEquivFin6]
  simp only [hf_diag, hf_symm 0 1 (by decide), hf_symm 0 2 (by decide), hf_symm 0 3 (by decide),
    hf_symm 1 2 (by decide), hf_symm 1 3 (by decide), hf_symm 2 3 (by decide)]
  module

private lemma trace_bivectorCov_bivector_lt (rep : DiracGammaRep) {i j k l : Fin 4}
    (hij : i < j) (hkl : k < l) :
    (bivectorCov rep (minkowskiBasis.bivector i j) *
        bivectorCov rep (minkowskiBasis.bivector k l)).trace =
      -4 * (minkowskiBilin.exteriorPower 2 (minkowskiBasis.bivector i j)
        (minkowskiBasis.bivector k l) : ℂ) := by
  rw [bivectorCov_bivector_lt rep hij, bivectorCov_bivector_lt rep hkl, smul_mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul, trace_gamma_four_of_pair_lt rep hij hkl,
    minkowskiBilin_exteriorPower_bivector_lt hij hkl]
  by_cases h : i = k ∧ j = l
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, minkowskiBilin_basis]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
  · simp [h]

/-- Trace pairing of two bivector contractions: `tr(biv(S) biv(T)) = -4 B^{∧2}(S, T)`. -/
theorem trace_bivectorCov_mul_bivectorCov (rep : DiracGammaRep) (S T : ⋀[ℝ]^2 MinkowskiVec) :
    (bivectorCov rep S * bivectorCov rep T).trace =
      -4 * (minkowskiBilin.exteriorPower 2 S T : ℂ) := by
  have hR : ∀ {k l : Fin 4} (hkl : k < l),
      (bivectorCov rep S * bivectorCov rep (minkowskiBasis.bivector k l)).trace =
        -4 * (minkowskiBilin.exteriorPower 2 S (minkowskiBasis.bivector k l) : ℂ) :=
    fun {k l} hkl ↦ by
      conv_lhs => rw [eq_sum_lt_smul_bivector S]
      conv_rhs => rw [eq_sum_lt_smul_bivector S]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
        Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul, real_smul_diracMatrix, smul_eq_mul]
      push_cast; simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [trace_bivectorCov_bivector_lt rep p.2 hkl]; ring
  conv_lhs => rw [eq_sum_lt_smul_bivector T]
  conv_rhs => rw [eq_sum_lt_smul_bivector T]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.trace_sum, mul_smul_comm,
    Matrix.trace_smul, real_smul_diracMatrix, smul_eq_mul]
  push_cast; simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hR p.2]; ring

/-- Trace of `bivectorCov rep S` vanishes. -/
theorem trace_bivectorCov (rep : DiracGammaRep) (S : ⋀[ℝ]^2 MinkowskiVec) :
    (bivectorCov rep S).trace = 0 := by
  rw [bivectorCov_apply, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [Matrix.trace_smul, trace_gamma_mul_gamma, minkowskiBilin_basis]
  simp [p.2.ne]

/-- Trace of `bivectorCov rep S * gamma5 rep` vanishes. -/
theorem trace_bivectorCov_mul_gamma5 (rep : DiracGammaRep) (S : ⋀[ℝ]^2 MinkowskiVec) :
    (bivectorCov rep S * gamma5 rep).trace = 0 := by
  rw [bivectorCov_apply, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  simp [trace_gamma_mul_gamma_mul_gamma5]

/-- Extensionality of `⋀[ℝ]^2 MinkowskiVec` against ordered basis bivectors. -/
theorem ext_exteriorPower_two {S T : ⋀[ℝ]^2 MinkowskiVec}
    (h : ∀ a b : Fin 4, a < b →
      minkowskiBilin.exteriorPower 2 S (minkowskiBasis.bivector a b) =
        minkowskiBilin.exteriorPower 2 T (minkowskiBasis.bivector a b)) : S = T := by
  let X := S - T
  have hc : ∀ a b : Fin 4, (hab : a < b) →
      minkowskiBasis.bivectorCoord a b hab X = 0 := fun a b hab ↦ by
    have h0 : minkowskiBilin.exteriorPower 2 X (minkowskiBasis.bivector a b) = 0 := by
      simp [X, sub_eq_zero.mpr (h a b hab)]
    conv_lhs at h0 => rw [minkowskiBasis.eq_sum_bivectorCoord_smul_bivector X]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.bivector_def, LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti,
      Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      minkowskiBilin_basis] at h0
    fin_cases a <;> fin_cases b <;> dsimp at h0 ⊢ <;>
      first | exact absurd hab (by decide) | (simp at h0; linarith)
  refine minkowskiBasis.ext_bivectorCoord ?_ ?_ ?_ ?_ ?_ ?_ <;>
    exact sub_eq_zero.mp (by simpa [X] using hc _ _ (by decide))

/-- Extensionality of `⋀[ℝ]^2 MinkowskiVec` from equality of all `B^{∧2}(·, U)` pairings. -/
theorem ext_exteriorPower_two_of_forall {S T : ⋀[ℝ]^2 MinkowskiVec}
    (h : ∀ U : ⋀[ℝ]^2 MinkowskiVec,
      minkowskiBilin.exteriorPower 2 S U = minkowskiBilin.exteriorPower 2 T U) : S = T :=
  ext_exteriorPower_two fun a b _ ↦ h (minkowskiBasis.bivector a b)

private lemma minkowskiBasis_det_bivector (i j a b : Fin 4) :
    minkowskiBasis.det ![minkowskiBasis i, minkowskiBasis j, minkowskiBasis a,
      minkowskiBasis b] =
      (Matrix.of fun r c : Fin 4 ↦ if ![i, j, a, b] c = r then (1 : ℝ) else 0).det := by
  rw [Module.Basis.det_apply]; congr 1; ext r c
  rw [Matrix.of_apply, Module.Basis.toMatrix_apply]
  fin_cases c <;> simp [Module.Basis.repr_self, Finsupp.single_apply] <;>
    split_ifs with h <;> simp [h]

private lemma minkowskiBilin_exteriorPower_hodgeStarTwo_bivector (i j a b : Fin 4) :
    minkowskiBilin.exteriorPower 2 (hodgeStarTwo (minkowskiBasis.bivector i j))
        (minkowskiBasis.bivector a b) =
      -minkowskiBasis.det ![minkowskiBasis i, minkowskiBasis j, minkowskiBasis a,
        minkowskiBasis b] := by
  have hp := exteriorPower_hodgeStar_apply minkowskiBilin bijective_minkowskiBilin minkowskiVol
    (k := 2) (l := 2) (by rw [finrank_minkowskiVec]) (minkowskiBasis.bivector i j)
    (minkowskiBasis.bivector a b)
  rw [show exteriorPower.hodgeStar minkowskiBilin bijective_minkowskiBilin minkowskiVol
      (by rw [finrank_minkowskiVec]) = hodgeStarTwo by rw [hodgeStarTwo_def]] at hp
  rw [hp]
  let v : Fin 4 → MinkowskiVec :=
    ![minkowskiBasis i, minkowskiBasis j, minkowskiBasis a, minkowskiBasis b]
  let z : ⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec :=
    LinearEquiv.ofEq (⋀[ℝ]^4 MinkowskiVec)
      (⋀[ℝ]^(Module.finrank ℝ MinkowskiVec) MinkowskiVec)
      (congrArg (⋀[ℝ]^· MinkowskiVec) finrank_minkowskiVec.symm) (exteriorPower.ιMulti ℝ 4 v)
  have hz : ((minkowskiBasis.bivector i j : ExteriorAlgebra ℝ MinkowskiVec) *
      (minkowskiBasis.bivector a b : ExteriorAlgebra ℝ MinkowskiVec)) =
      (z : ExteriorAlgebra ℝ MinkowskiVec) := by
    rw [Module.Basis.bivector_def, Module.Basis.bivector_def]
    have hw := congrArg Subtype.val (exteriorPower.wedge_ιMulti (R := ℝ) (M := MinkowskiVec)
      ![minkowskiBasis i, minkowskiBasis j] ![minkowskiBasis a, minkowskiBasis b])
    simp only [exteriorPower.coe_wedge, exteriorPower.ιMulti_apply_coe] at hw
    have ha : Fin.append ![minkowskiBasis i, minkowskiBasis j]
        ![minkowskiBasis a, minkowskiBasis b] = v ∘ Fin.cast (rfl : 2 + 2 = 4) := by
      funext k; fin_cases k <;> rfl
    change (ExteriorAlgebra.ιMulti ℝ 2 ![minkowskiBasis i, minkowskiBasis j]) *
      (ExteriorAlgebra.ιMulti ℝ 2 ![minkowskiBasis a, minkowskiBasis b]) = _
    rw [hw, ha, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
    simp only [z, exteriorPower.ofEq_ιMulti finrank_minkowskiVec.symm,
      exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]
  rw [wedgePairing_apply_eq_of_coe_mul_eq minkowskiVol (by rw [finrank_minkowskiVec]) _ _ z hz]
  exact minkowskiVol_ofEq_ιMulti v

private lemma hodgeStarTwo_bivector_eq {i j c d : Fin 4} (hcd : c < d) (s : ℝ)
    (hs : ∀ a b : Fin 4, a < b →
      -minkowskiBasis.det ![minkowskiBasis i, minkowskiBasis j, minkowskiBasis a,
        minkowskiBasis b] =
        if c = a ∧ d = b then
          s * ((if c = 0 then (-1 : ℝ) else 1) * (if d = 0 then (-1 : ℝ) else 1))
        else 0) :
    hodgeStarTwo (minkowskiBasis.bivector i j) = s • minkowskiBasis.bivector c d := by
  refine ext_exteriorPower_two fun a b hab ↦ ?_
  rw [minkowskiBilin_exteriorPower_hodgeStarTwo_bivector, hs a b hab, map_smul,
    LinearMap.smul_apply, smul_eq_mul, minkowskiBilin_exteriorPower_bivector_lt hcd hab]
  by_cases h : c = a ∧ d = b
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, minkowskiBilin_basis]
  · simp [h]

private lemma hodgeStarTwo_bivector_01 :
    hodgeStarTwo (minkowskiBasis.bivector 0 1) = -minkowskiBasis.bivector 2 3 := by
  rw [← neg_one_smul ℝ (minkowskiBasis.bivector 2 3)]
  exact hodgeStarTwo_bivector_eq (by decide) (-1) fun a b hab ↦ by
    rw [minkowskiBasis_det_bivector, Matrix.det_fin_four]
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp

private lemma hodgeStarTwo_bivector_02 :
    hodgeStarTwo (minkowskiBasis.bivector 0 2) = minkowskiBasis.bivector 1 3 := by
  rw [← one_smul ℝ (minkowskiBasis.bivector 1 3)]
  exact hodgeStarTwo_bivector_eq (by decide) 1 fun a b hab ↦ by
    rw [minkowskiBasis_det_bivector, Matrix.det_fin_four]
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp

private lemma hodgeStarTwo_bivector_03 :
    hodgeStarTwo (minkowskiBasis.bivector 0 3) = -minkowskiBasis.bivector 1 2 := by
  rw [← neg_one_smul ℝ (minkowskiBasis.bivector 1 2)]
  exact hodgeStarTwo_bivector_eq (by decide) (-1) fun a b hab ↦ by
    rw [minkowskiBasis_det_bivector, Matrix.det_fin_four]
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp

private lemma hodgeStarTwo_bivector_12 :
    hodgeStarTwo (minkowskiBasis.bivector 1 2) = minkowskiBasis.bivector 0 3 := by
  rw [← one_smul ℝ (minkowskiBasis.bivector 0 3)]
  exact hodgeStarTwo_bivector_eq (by decide) 1 fun a b hab ↦ by
    rw [minkowskiBasis_det_bivector, Matrix.det_fin_four]
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp

private lemma hodgeStarTwo_bivector_13 :
    hodgeStarTwo (minkowskiBasis.bivector 1 3) = -minkowskiBasis.bivector 0 2 := by
  rw [← neg_one_smul ℝ (minkowskiBasis.bivector 0 2)]
  exact hodgeStarTwo_bivector_eq (by decide) (-1) fun a b hab ↦ by
    rw [minkowskiBasis_det_bivector, Matrix.det_fin_four]
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp

private lemma hodgeStarTwo_bivector_23 :
    hodgeStarTwo (minkowskiBasis.bivector 2 3) = minkowskiBasis.bivector 0 1 := by
  rw [← one_smul ℝ (minkowskiBasis.bivector 0 1)]
  exact hodgeStarTwo_bivector_eq (by decide) 1 fun a b hab ↦ by
    rw [minkowskiBasis_det_bivector, Matrix.det_fin_four]
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp

/-- Chirality duality identity `biv(S) γ⁵ = -i biv(*S)`. -/
theorem bivectorCov_mul_gamma5 (rep : DiracGammaRep) (S : ⋀[ℝ]^2 MinkowskiVec) :
    bivectorCov rep S * gamma5 rep = (-Complex.I) • bivectorCov rep (hodgeStarTwo S) := by
  have h01 :
      rep.gamma 0 * rep.gamma 1 * gamma5 rep = (-Complex.I) • (rep.gamma 2 * rep.gamma 3) := by
    rw [gamma5_def, mul_smul_comm]; congr 1; simp only [Matrix.mul_assoc]
    rw [mul_gamma_left rep (by decide : (1 : Fin 4) ≠ 0)]; simp only [Matrix.mul_neg]
    rw [mul_gamma_zero_left, ← Matrix.mul_assoc (rep.gamma 1),
      show rep.gamma 1 * rep.gamma 1 = -1 from gamma_sq_succ rep 0]; simp
  have h02 :
      rep.gamma 0 * rep.gamma 2 * gamma5 rep = Complex.I • (rep.gamma 1 * rep.gamma 3) := by
    rw [gamma5_def, mul_smul_comm, neg_smul, ← smul_neg]; congr 1; simp only [Matrix.mul_assoc]
    rw [mul_gamma_left rep (by decide : (2 : Fin 4) ≠ 0)]; simp only [Matrix.mul_neg]
    rw [mul_gamma_zero_left, mul_gamma_left rep (by decide : (2 : Fin 4) ≠ 1)]
    simp only [neg_neg]
    rw [← Matrix.mul_assoc (rep.gamma 2),
      show rep.gamma 2 * rep.gamma 2 = -1 from gamma_sq_succ rep 1]; simp
  have h03 :
      rep.gamma 0 * rep.gamma 3 * gamma5 rep = (-Complex.I) • (rep.gamma 1 * rep.gamma 2) := by
    rw [gamma5_def, mul_smul_comm]; congr 1; simp only [Matrix.mul_assoc]
    rw [mul_gamma_left rep (by decide : (3 : Fin 4) ≠ 0)]; simp only [Matrix.mul_neg]
    rw [mul_gamma_zero_left, mul_gamma_left rep (by decide : (3 : Fin 4) ≠ 1)]
    simp only [neg_neg]
    rw [mul_gamma_left rep (by decide : (3 : Fin 4) ≠ 2),
      show rep.gamma 3 * rep.gamma 3 = -1 from gamma_sq_succ rep 2]; simp
  have hflip : ∀ {M N : DiracMatrix} {c c' : ℂ},
      M * gamma5 rep = c • N → c' * c = 1 → N * gamma5 rep = c' • M := by
    intro M N c c' h hc
    have h' := congrArg (fun X ↦ c' • (X * gamma5 rep)) h
    simp only [Matrix.mul_assoc, gamma5_mul_self, Matrix.mul_one, smul_mul_assoc, smul_smul,
      hc, one_smul] at h'
    exact h'.symm
  have h23 := hflip (c' := Complex.I) h01 (by simp)
  have h13 := hflip (c' := -Complex.I) h02 (by simp)
  have h12 := hflip (c' := Complex.I) h03 (by simp)
  have hstep : ∀ {i j : Fin 4} (c d : Fin 4) (hij : i < j) (hcd : c < d) (s : ℝ),
      hodgeStarTwo (minkowskiBasis.bivector i j) = s • minkowskiBasis.bivector c d →
      rep.gamma i * rep.gamma j * gamma5 rep =
        (-Complex.I * ((minkowskiBilin (minkowskiBasis i) (minkowskiBasis i) *
          minkowskiBilin (minkowskiBasis j) (minkowskiBasis j)) *
          (s * (minkowskiBilin (minkowskiBasis c) (minkowskiBasis c) *
            minkowskiBilin (minkowskiBasis d) (minkowskiBasis d))) : ℝ) : ℂ) •
          (rep.gamma c * rep.gamma d) →
      bivectorCov rep (minkowskiBasis.bivector i j) * gamma5 rep =
        (-Complex.I) • bivectorCov rep (hodgeStarTwo (minkowskiBasis.bivector i j)) := by
    intro i j c d hij hcd s hstar hgam
    rw [hstar, map_smul, real_smul_diracMatrix, bivectorCov_bivector_lt rep hij,
      bivectorCov_bivector_lt rep hcd, smul_mul_assoc, hgam, smul_smul, smul_smul, smul_smul]
    congr 1; push_cast
    have hsq : ∀ α : Fin 4,
        (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) ^ 2 = 1 :=
      fun α ↦ by exact_mod_cast minkowskiBilin_basis_sq α
    linear_combination -Complex.I * (s : ℂ) *
      (minkowskiBilin (minkowskiBasis c) (minkowskiBasis c) : ℂ) *
      (minkowskiBilin (minkowskiBasis d) (minkowskiBasis d) : ℂ) *
      ((minkowskiBilin (minkowskiBasis j) (minkowskiBasis j) : ℂ) ^ 2 * hsq i + hsq j)
  have hlt : ∀ p : { p : Fin 4 × Fin 4 // p.1 < p.2 },
      bivectorCov rep (minkowskiBasis.bivector p.1.1 p.1.2) * gamma5 rep =
        (-Complex.I) • bivectorCov rep (hodgeStarTwo (minkowskiBasis.bivector p.1.1 p.1.2)) := by
    intro p
    obtain ⟨k, hk⟩ := pairLtEquivFin6.symm.surjective p
    subst hk
    fin_cases k <;> dsimp [pairLtEquivFin6]
    · exact hstep 2 3 (by decide) (by decide) (-1) (by rw [hodgeStarTwo_bivector_01]; module)
        (by rw [h01]; simp only [minkowskiBilin_basis]; simp)
    · exact hstep 1 3 (by decide) (by decide) 1 (by rw [hodgeStarTwo_bivector_02, one_smul])
        (by rw [h02]; simp only [minkowskiBilin_basis]; simp)
    · exact hstep 1 2 (by decide) (by decide) (-1) (by rw [hodgeStarTwo_bivector_03]; module)
        (by rw [h03]; simp only [minkowskiBilin_basis]; simp)
    · exact hstep 0 3 (by decide) (by decide) 1 (by rw [hodgeStarTwo_bivector_12, one_smul])
        (by rw [h12]; simp only [minkowskiBilin_basis]; simp)
    · exact hstep 0 2 (by decide) (by decide) (-1) (by rw [hodgeStarTwo_bivector_13]; module)
        (by rw [h13]; simp only [minkowskiBilin_basis]; simp)
    · exact hstep 0 1 (by decide) (by decide) 1 (by rw [hodgeStarTwo_bivector_23, one_smul])
        (by rw [h23]; simp only [minkowskiBilin_basis]; simp)
  conv_lhs => rw [eq_sum_lt_smul_bivector S]
  conv_rhs => rw [eq_sum_lt_smul_bivector S]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum,
    real_smul_diracMatrix]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hlt p, smul_comm _ (-Complex.I)]

/-- `γ⁵` commutes with `bivectorCov rep S`: `γ⁵ biv(S) = biv(S) γ⁵`. -/
theorem gamma5_mul_bivectorCov (rep : DiracGammaRep) (S : ⋀[ℝ]^2 MinkowskiVec) :
    gamma5 rep * bivectorCov rep S = bivectorCov rep S * gamma5 rep := by
  rw [bivectorCov_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc]; congr 1
  rw [← Matrix.mul_assoc, gamma5_mul_gamma, Matrix.neg_mul, Matrix.mul_assoc, gamma5_mul_gamma,
    Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- Commutator of a bivector contraction with a vector contraction:
`[biv(S), c(u)] = 2 c(i(u) S)`. -/
theorem bivectorCov_comm_cliffordVecCov (rep : DiracGammaRep) (S : ⋀[ℝ]^2 MinkowskiVec)
    (u : MinkowskiVec) :
    bivectorCov rep S * cliffordVecCov rep u - cliffordVecCov rep u * bivectorCov rep S =
      (2 : ℂ) • cliffordVecCov rep (interiorProd u S) := by
  have hcomm : ∀ a b : MinkowskiVec,
      cliffordVecCov rep a * cliffordVecCov rep b * cliffordVecCov rep u -
          cliffordVecCov rep u * (cliffordVecCov rep a * cliffordVecCov rep b) =
        (2 : ℂ) • ((minkowskiBilin u a : ℂ) • cliffordVecCov rep b -
          (minkowskiBilin u b : ℂ) • cliffordVecCov rep a) := fun a b ↦ by
    have hanti : ∀ v : MinkowskiVec, cliffordVecCov rep v * cliffordVecCov rep u =
        -(cliffordVecCov rep u * cliffordVecCov rep v) +
          (-2 * (minkowskiBilin v u : ℂ)) • (1 : DiracMatrix) := fun v ↦
      eq_add_of_sub_eq' (by rw [sub_neg_eq_add]; exact cliffordVecCov_mul_add_mul rep v u)
    rw [Matrix.mul_assoc, hanti b, Matrix.mul_add, Matrix.mul_neg, mul_smul_comm, Matrix.mul_one,
      ← Matrix.mul_assoc, hanti a]
    simp only [Matrix.add_mul, Matrix.neg_mul, smul_mul_assoc, Matrix.one_mul, Matrix.mul_assoc,
      minkowskiBilin_comm u a, minkowskiBilin_comm u b]
    module
  have hwedge : ∀ x y : MinkowskiVec,
      bivectorCov rep (wedgeOne x y) * cliffordVecCov rep u -
          cliffordVecCov rep u * bivectorCov rep (wedgeOne x y) =
        (2 : ℂ) • cliffordVecCov rep (interiorProd u (wedgeOne x y)) := fun x y ↦ by
    rw [bivectorCov_wedgeOne, interiorProd_wedgeOne]
    let cx := cliffordVecCov rep x; let cy := cliffordVecCov rep y; let cu := cliffordVecCov rep u
    rw [show (1 / 2 : ℂ) • (cx * cy - cy * cx) * cu - cu * ((1 / 2 : ℂ) • (cx * cy - cy * cx)) =
        (1 / 2 : ℂ) • ((cx * cy * cu - cu * (cx * cy)) - (cy * cx * cu - cu * (cy * cx))) by
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]; module,
      hcomm x y, hcomm y x, map_sub, map_smul, map_smul, real_smul_diracMatrix,
      real_smul_diracMatrix]
    module
  conv_lhs => rw [eq_sum_lt_smul_bivector S]
  conv_rhs => rw [eq_sum_lt_smul_bivector S]
  simp only [map_sum, map_smul, Finset.sum_mul, Matrix.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, real_smul_diracMatrix, ← Finset.sum_sub_distrib,
    Module.Basis.bivector_def, ← wedgeOne_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← smul_sub, hwedge, smul_comm _ (2 : ℂ)]

private abbrev DiracIdx : Type :=
  Unit ⊕ Fin 4 ⊕ { p : Fin 4 × Fin 4 // p.1 < p.2 } ⊕ Fin 4 ⊕ Unit

private noncomputable def diracBasis (rep : DiracGammaRep) : DiracIdx → DiracMatrix
  | .inl () => 1
  | .inr (.inl μ) => rep.gamma μ
  | .inr (.inr (.inl p)) => rep.gamma p.1.1 * rep.gamma p.1.2
  | .inr (.inr (.inr (.inl μ))) => rep.gamma μ * gamma5 rep
  | .inr (.inr (.inr (.inr ()))) => gamma5 rep

private lemma trace_diracBasis_mul (rep : DiracGammaRep) (i j : DiracIdx) :
    (diracBasis rep i * diracBasis rep j).trace =
      if i = j then
        match i with
        | .inl () => 4
        | .inr (.inl μ) => -4 * (minkowskiBilin (minkowskiBasis μ) (minkowskiBasis μ) : ℂ)
        | .inr (.inr (.inl p)) =>
            -4 * (minkowskiBilin (minkowskiBasis p.1.1) (minkowskiBasis p.1.1) *
              minkowskiBilin (minkowskiBasis p.1.2) (minkowskiBasis p.1.2) : ℂ)
        | .inr (.inr (.inr (.inl μ))) =>
            4 * (minkowskiBilin (minkowskiBasis μ) (minkowskiBasis μ) : ℂ)
        | .inr (.inr (.inr (.inr ()))) => 4
      else 0 := by
  have htr1 : (1 : DiracMatrix).trace = 4 := by simp
  have h5 := gamma5_mul_gamma rep
  rcases i with ⟨⟩ | μ | ⟨⟨a, b⟩, hab⟩ | μ | ⟨⟩ <;>
    rcases j with ⟨⟩ | ν | ⟨⟨c, d⟩, hcd⟩ | ν | ⟨⟩ <;>
    simp only [diracBasis, Matrix.one_mul, Matrix.mul_one, reduceCtorEq, Sum.inl.injEq,
      Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq, ↓reduceIte]
  · exact htr1
  · exact trace_gamma rep ν
  · rw [trace_gamma_mul_gamma, minkowskiBilin_basis]; simp [hcd.ne]
  · exact trace_gamma_mul_gamma5 rep ν
  · exact trace_gamma5 rep
  · exact trace_gamma rep μ
  · simp only [trace_gamma_mul_gamma, minkowskiBilin_basis]; fin_cases μ <;> fin_cases ν <;> simp
  · rw [← Matrix.mul_assoc]; exact trace_gamma_triple rep μ c d
  · rw [← Matrix.mul_assoc]; exact trace_gamma_mul_gamma_mul_gamma5 rep μ ν
  · exact trace_gamma_mul_gamma5 rep μ
  · rw [trace_gamma_mul_gamma, minkowskiBilin_basis]; simp [hab.ne]
  · exact trace_gamma_triple rep a b ν
  · exact trace_gamma_four_of_pair_lt rep hab hcd
  · rw [← Matrix.mul_assoc]; exact trace_gamma_triple_mul_gamma5 rep a b ν
  · exact trace_gamma_mul_gamma_mul_gamma5 rep a b
  · exact trace_gamma_mul_gamma5 rep μ
  · rw [Matrix.mul_assoc, h5 ν, Matrix.mul_neg, Matrix.trace_neg, ← Matrix.mul_assoc,
      trace_gamma_mul_gamma_mul_gamma5, neg_zero]
  · rw [Matrix.mul_assoc (rep.gamma μ), ← Matrix.mul_assoc (gamma5 rep), h5 c]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]; rw [h5 d]
    simp [← Matrix.mul_assoc, trace_gamma_triple_mul_gamma5]
  · have heq : rep.gamma μ * gamma5 rep * (rep.gamma ν * gamma5 rep) =
        -(rep.gamma μ * rep.gamma ν) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (gamma5 rep), h5 ν, Matrix.neg_mul,
        Matrix.mul_assoc, gamma5_mul_self, Matrix.mul_one, Matrix.mul_neg]
    simp only [heq, Matrix.trace_neg, trace_gamma_mul_gamma, minkowskiBilin_basis]
    fin_cases μ <;> fin_cases ν <;> simp
  · rw [Matrix.mul_assoc, gamma5_mul_self, Matrix.mul_one, trace_gamma rep μ]
  · exact trace_gamma5 rep
  · rw [h5 ν, Matrix.trace_neg, trace_gamma_mul_gamma5, neg_zero]
  · rw [Matrix.trace_mul_comm (gamma5 rep), trace_gamma_mul_gamma_mul_gamma5]
  · rw [← Matrix.mul_assoc, h5 ν, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc,
      gamma5_mul_self, Matrix.mul_one, trace_gamma rep ν, neg_zero]
  · rw [gamma5_mul_self]; exact htr1

private lemma trace_diracBasis_self_ne_zero (rep : DiracGammaRep) (i : DiracIdx) :
    (diracBasis rep i * diracBasis rep i).trace ≠ 0 := by
  simp only [trace_diracBasis_mul, ↓reduceIte]
  rcases i with ⟨⟩ | μ | ⟨⟨a, b⟩, hab⟩ | μ | ⟨⟩
  · norm_num
  · simp only [minkowskiBilin_basis]; fin_cases μ <;> norm_num
  · simp only [minkowskiBilin_basis]; fin_cases a <;> fin_cases b <;> norm_num
  · simp only [minkowskiBilin_basis]; fin_cases μ <;> norm_num
  · norm_num

private lemma exists_diracBasis_sum (rep : DiracGammaRep) (M : DiracMatrix) :
    ∃ c : DiracIdx → ℂ, M = ∑ i : DiracIdx, c i • diracBasis rep i := by
  let T : (DiracIdx → ℂ) →ₗ[ℂ] DiracMatrix :=
    { toFun := fun c ↦ ∑ i : DiracIdx, c i • diracBasis rep i
      map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc; ext j
    have htr : ((∑ i : DiracIdx, c i • diracBasis rep i) * diracBasis rep j).trace = 0 := by
      change (T c * diracBasis rep j).trace = 0; rw [hc, Matrix.zero_mul, Matrix.trace_zero]
    simp only [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
      trace_diracBasis_mul] at htr
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)] at htr
    simp only [↓reduceIte] at htr
    have hnz := trace_diracBasis_self_ne_zero rep j
    simp only [trace_diracBasis_mul, ↓reduceIte] at hnz
    exact (mul_eq_zero.mp htr).resolve_right hnz
  have hrank : Module.finrank ℂ (DiracIdx → ℂ) = Module.finrank ℂ DiracMatrix := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_matrix,
      show Fintype.card DiracIdx = 16 by decide, Fintype.card_sum, Fintype.card_fin,
      Module.finrank_self]
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj M
  exact ⟨c, hc.symm⟩

/-- Covariant form of the spinor outer-product expansion (`Z = Ω₁ I - c(J) + i biv(S) + c(K)γ⁵
- i Ω₂ γ⁵`). -/
theorem spinorOuterProd_eq_cov (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    spinorOuterProd rep Ψ =
      (scalarOmega1 rep Ψ : ℂ) • (1 : DiracMatrix) -
        cliffordVecCov rep (vectorCurrent rep Ψ) +
        Complex.I • bivectorCov rep (spinTwoForm rep Ψ) +
        cliffordVecCov rep (axialCurrent rep Ψ) * gamma5 rep -
        (Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) • gamma5 rep := by
  obtain ⟨c, hc⟩ := exists_diracBasis_sum rep (spinorOuterProd rep Ψ)
  have hcoeff : ∀ j : DiracIdx,
      (spinorOuterProd rep Ψ * diracBasis rep j).trace =
        c j * (diracBasis rep j * diracBasis rep j).trace := fun j ↦ by
    conv_lhs => rw [hc]
    simp only [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [trace_diracBasis_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hij), mul_zero]) (by simp)]
  have hgSq : ∀ α : Fin 4, (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) ^ 2 = 1 :=
    fun α ↦ by exact_mod_cast minkowskiBilin_basis_sq α
  have hc0 : c (.inl ()) = (scalarOmega1 rep Ψ : ℂ) := by
    have h := hcoeff (.inl ())
    rw [trace_spinorOuterProd_mul, trace_diracBasis_mul, diracBasis, Matrix.one_mulVec,
      ← scalarOmega1_cast] at h
    simp only [↓reduceIte] at h; linear_combination (-h) / 4
  have hbil_sum : ∀ (w : Fin 4 → ℝ) (μ : Fin 4),
      minkowskiBilin (∑ α : Fin 4, w α • minkowskiBasis α) (minkowskiBasis μ) =
        w μ * minkowskiBilin (minkowskiBasis μ) (minkowskiBasis μ) := fun w μ ↦ by
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single μ (fun α _ hα ↦ by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, minkowskiBilin_basis,
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq hα), mul_zero]) (by simp),
      map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  have hcVec : ∀ μ : Fin 4,
      c (.inr (.inl μ)) = -((minkowskiBilin (vectorCurrent rep Ψ) (minkowskiBasis μ) : ℝ) : ℂ) :=
    fun μ ↦ by
      have h := hcoeff (.inr (.inl μ))
      rw [trace_spinorOuterProd_mul, trace_diracBasis_mul, diracBasis,
        ← vectorCurrentComp_cast] at h
      simp only [↓reduceIte] at h
      rw [vectorCurrent_def, hbil_sum]; push_cast
      have hsq := hgSq μ
      linear_combination (minkowskiBilin (minkowskiBasis μ) (minkowskiBasis μ) : ℂ) * h / 4 -
        c (.inr (.inl μ)) * hsq
  have hcBiv : ∀ p : { p : Fin 4 × Fin 4 // p.1 < p.2 },
      c (.inr (.inr (.inl p))) =
        Complex.I * ((minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ)
          (minkowskiBasis.bivector p.1.1 p.1.2) : ℝ) : ℂ) := fun ⟨⟨a, b⟩, hab⟩ ↦ by
    have h := hcoeff (.inr (.inr (.inl ⟨⟨a, b⟩, hab⟩)))
    rw [trace_spinorOuterProd_mul, trace_diracBasis_mul, diracBasis] at h
    simp only [↓reduceIte] at h
    have hcast := spinTwoFormComp_cast rep Ψ a b
    rw [show rep.gamma a * rep.gamma b - rep.gamma b * rep.gamma a =
        (2 : ℂ) • (rep.gamma a * rep.gamma b) by
      rw [gamma_anticomm rep hab.ne', sub_neg_eq_add, two_smul],
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hcast
    have hS : diracAdjoint rep Ψ ⬝ᵥ ((rep.gamma a * rep.gamma b) *ᵥ Ψ) =
        (-Complex.I) * (spinTwoFormComp rep Ψ a b : ℂ) := by
      rw [hcast]; ring_nf; rw [Complex.I_sq]; ring
    dsimp only; rw [hS] at h
    rw [Module.Basis.bivector_def, ← wedgeOne_apply,
      minkowskiBilin_exteriorPower_spinTwoForm_basis]
    push_cast at h ⊢; have hsqA := hgSq a; have hsqB := hgSq b
    linear_combination (minkowskiBilin (minkowskiBasis a) (minkowskiBasis a) : ℂ) *
      (minkowskiBilin (minkowskiBasis b) (minkowskiBasis b) : ℂ) * h / 4 -
      c (.inr (.inr (.inl ⟨⟨a, b⟩, hab⟩))) *
        ((minkowskiBilin (minkowskiBasis a) (minkowskiBasis a) : ℂ) ^ 2 * hsqB + hsqA)
  have hcAx : ∀ μ : Fin 4,
      c (.inr (.inr (.inr (.inl μ)))) =
        ((minkowskiBilin (axialCurrent rep Ψ) (minkowskiBasis μ) : ℝ) : ℂ) := fun μ ↦ by
    have h := hcoeff (.inr (.inr (.inr (.inl μ))))
    rw [trace_spinorOuterProd_mul, trace_diracBasis_mul, diracBasis, ← axialCurrentComp_cast] at h
    simp only [↓reduceIte] at h
    rw [axialCurrent_def, hbil_sum]; push_cast
    have hsq := hgSq μ
    linear_combination -(minkowskiBilin (minkowskiBasis μ) (minkowskiBasis μ) : ℂ) * h / 4 -
      c (.inr (.inr (.inr (.inl μ)))) * hsq
  have hc5 :
      c (.inr (.inr (.inr (.inr ())))) = -(Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) := by
    have h := hcoeff (.inr (.inr (.inr (.inr ()))))
    rw [trace_spinorOuterProd_mul, trace_diracBasis_mul, diracBasis] at h
    simp only [↓reduceIte] at h
    have h2 : diracAdjoint rep Ψ ⬝ᵥ (gamma5 rep *ᵥ Ψ) =
        -Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ) := by
      rw [pseudoscalarOmega2_cast]; ring_nf; rw [Complex.I_sq]; ring
    rw [h2] at h; linear_combination (-h) / 4
  rw [hc]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, diracBasis]
  rw [hc0, hc5]
  simp_rw [hcVec, hcAx, hcBiv, neg_smul, Finset.sum_neg_distrib, ← smul_smul Complex.I,
    ← Finset.smul_sum, ← bivectorCov_apply]
  simp only [cliffordVecCov_apply, Finset.sum_mul, smul_mul_assoc]
  abel

/-- **Repaired Footnote 5**: representation-independent Clifford expansion of
`Z = 4 Ψ \barΨ` for every `rep : DiracGammaRep` and `Ψ : DiracSpinor`. -/
theorem spinorOuterProd_eq (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    spinorOuterProd rep Ψ =
      (scalarOmega1 rep Ψ : ℂ) • (1 : DiracMatrix) -
        ∑ μ : Fin 4,
          ((minkowskiBilin (vectorCurrent rep Ψ) (minkowskiBasis μ) : ℝ) : ℂ) • rep.gamma μ +
        (Complex.I / 2) • ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ)
            (wedgeOne (minkowskiBasis μ) (minkowskiBasis ν)) : ℝ) : ℂ) •
            (rep.gamma μ * rep.gamma ν) +
        ∑ μ : Fin 4,
          ((minkowskiBilin (axialCurrent rep Ψ) (minkowskiBasis μ) : ℝ) : ℂ) •
            (rep.gamma μ * gamma5 rep) -
        (Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) • gamma5 rep := by
  rw [spinorOuterProd_eq_cov, bivectorCov_eq_half_sum, smul_smul,
    show Complex.I * (1 / 2 : ℂ) = Complex.I / 2 by ring]
  simp only [cliffordVecCov_apply, Finset.sum_mul, smul_mul_assoc]

end Papers.arxiv_2206_00639
