/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A mathematical theory for mass lumping and its generalization with applications to
   isogeometric analysis", arXiv:2212.03614 (v1), https://arxiv.org/abs/2212.03614, DOI:
   https://doi.org/10.1016/j.cma.2023.116033. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2212_03614.VariationalBounds

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Eigenangles, Generalized Bauer–Fike Bounds, and Crawford's Perturbation Estimate

Perturbation theory for real symmetric definite matrix pencils `(A, B)`: Stewart's generalized
eigenangle `\theta = \mathrm{arccot}(\lambda)`, the Euclidean inverse operator norm
`\|B^{-1}\|_2 = \lambda_1(B)^{-1}`, eigenspace-aware generalized Bauer–Fike perturbation bounds
(both Euclidean and Parlett's `\tilde{B}`-weighted form), Crawford's uniform perturbation
estimate, and a concrete `2 \times 2` witness.

## Main declarations

- **Eigenangles and inverse operator norm**: `Papers.arxiv_2212_03614.eigenAngle`,
  `Papers.arxiv_2212_03614.eigenAngle_mem_Ioo`,
  `Papers.arxiv_2212_03614.cot_eigenAngle`,
  `Papers.arxiv_2212_03614.posDef_l2_opNorm_inv_eq`.
- **Bauer–Fike and Crawford perturbation estimates**:
  `Papers.arxiv_2212_03614.bauerFike_eigenpair`,
  `Papers.arxiv_2212_03614.exists_isPencilEigenbasis_bauerFike`,
  `Papers.arxiv_2212_03614.crawford_eigenvalue_bound`,
  `Papers.arxiv_2212_03614.bauerFike_eigenpair_weightedNorm`,
  `Papers.arxiv_2212_03614.exists_isPencilEigenbasis_bauerFike_weightedNorm`,
  `Papers.arxiv_2212_03614.pencil_eig_bounds_fin_two_witness`.

## Source correspondence

Corresponds to `Article.tex` (`arXiv:2212.03614v1`), Section 3.2:
- Eigenangles (unlabelled display in Section 3.2): `eigenAngle`, `eigenAngle_mem_Ioo`,
  `cot_eigenAngle`, `eigenAngle_eq_arctan_inv`, `eigenAngle_strictAnti`.
- `\label{th:Bauer_Fike}`, `\label{eq: Bauer_Fike_1}`, `\label{eq: Bauer_Fike_2}`:
  `bauerFike_eigenpair`, `exists_isPencilEigenbasis_bauerFike`.
- `\label{eq: Crawford_1976}`: `crawford_eigenvalue_bound`.
- Parlett weighted-norm remark (`Theorem 15.9.1`): `bauerFike_eigenpair_weightedNorm`,
  `exists_isPencilEigenbasis_bauerFike_weightedNorm`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2212_03614

section PerturbationTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pencilNormalized_one (A B : Matrix ι ι ℝ) :
    Matrix.pencilNormalized A B (1 : Matrix ι ι ℝ) =
      (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹ := by
  simp only [Matrix.pencilNormalized_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Stewart's generalized eigenangle `\theta = \mathrm{arccot}(\lambda) \in (0, \pi)`,
realized as `\pi / 2 - \arctan \lambda`. -/
def eigenAngle (lam : ℝ) : ℝ := Real.pi / 2 - Real.arctan lam

/-- Definitional unfolding of `eigenAngle`. -/
theorem eigenAngle_def (lam : ℝ) : eigenAngle lam = Real.pi / 2 - Real.arctan lam := by rfl

/-- The eigenangle lies in the open interval `(0, \pi)`. -/
theorem eigenAngle_mem_Ioo (lam : ℝ) : eigenAngle lam ∈ Set.Ioo 0 Real.pi := by
  have h1 := Real.arctan_lt_pi_div_two lam
  have h2 := Real.neg_pi_div_two_lt_arctan lam
  exact ⟨by rw [eigenAngle_def]; linarith, by rw [eigenAngle_def]; linarith⟩

/-- Cotangent inversion identity: `\cos(\theta) / \sin(\theta) = \lambda` for
`\theta = \arccot(\lambda)`. -/
theorem cot_eigenAngle (lam : ℝ) :
    Real.cos (eigenAngle lam) / Real.sin (eigenAngle lam) = lam := by
  rw [eigenAngle_def, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

/-- On positive eigenvalues, `eigenAngle lam = Real.arctan lam⁻¹`. -/
theorem eigenAngle_eq_arctan_inv {lam : ℝ} (hlam : 0 < lam) :
    eigenAngle lam = Real.arctan lam⁻¹ := by
  rw [eigenAngle_def, Real.arctan_inv_of_pos hlam]

/-- `eigenAngle` is strictly decreasing. -/
theorem eigenAngle_strictAnti : StrictAnti eigenAngle := fun _ _ hxy ↦
  sub_lt_sub_left (Real.arctan_strictMono hxy) _

/-- The Euclidean operator norm of the inverse of a positive-definite real matrix `B` equals the
reciprocal of its smallest eigenvalue: `\|B^{-1}\|_2 = \lambda_1(B)^{-1}`. -/
theorem posDef_l2_opNorm_inv_eq [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    ‖B⁻¹‖ = (pencilEigenvalues B 1 hB.isHermitian.isSymm Matrix.PosDef.one
      ⟨0, Fintype.card_pos⟩)⁻¹ := by
  have hB1 := hB.isHermitian
  have hzero : (0 : ℝ) ∉ spectrum ℝ B := by
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff]
    exact hB.isUnit
  have hnorm := hB1.l2_opNorm_inv_sub_smul_one (z := 0) hzero
  simp only [zero_smul, sub_zero, RCLike.ofReal_real_eq_id, id_eq] at hnorm
  rw [hnorm, pencilEigenvalues_one_right hB.isHermitian.isSymm Matrix.PosDef.one]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have he (i : Fin (Fintype.card ι)) : hB1.eigenvalues (e i) = hB1.eigenvalues₀ i := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  let j0 : ι := e ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hj0 : hB1.eigenvalues j0 = hB1.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
    rw [he, Matrix.IsHermitian.eigenvaluesInc_def]
    congr 1
  have hlam0 : 0 < hB1.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
    rw [← hj0]; exact hB.eigenvalues_pos j0
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hlam0.le)).2 fun j ↦ ?_
    have hj_pos : 0 < hB1.eigenvalues j := hB.eigenvalues_pos j
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hj_pos.le)]
    refine inv_anti₀ hlam0 ?_
    have hle : hB1.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤
        hB1.eigenvaluesInc (e.symm j).rev :=
      hB1.eigenvaluesInc_mono (Fin.zero_le _)
    simpa only [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev,
      Matrix.IsHermitian.eigenvalues₀, Matrix.IsHermitian.eigenvalues, Equiv.apply_symm_apply]
      using hle
  · have hstep := norm_le_pi_norm (fun j ↦ (hB1.eigenvalues j)⁻¹) j0
    rwa [hj0, Real.norm_of_nonneg (inv_nonneg.mpr hlam0.le)] at hstep

private lemma l2_opNorm_inv_cfcSqrt_sq [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    ‖(CFC.sqrt B)⁻¹‖ ^ 2 =
      (pencilEigenvalues B 1 hB.isHermitian.isSymm Matrix.PosDef.one
        ⟨0, Fintype.card_pos⟩)⁻¹ := by
  let R := CFC.sqrt B
  have hR_inv_H : (R⁻¹)ᴴ = R⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.isSymm.inv).eq
  have hR_inv_sq : (R⁻¹)ᴴ * R⁻¹ = B⁻¹ := by
    rw [hR_inv_H, ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self R⁻¹, hR_inv_sq, posDef_l2_opNorm_inv_eq hB]

/-- **Eigenspace-aware generalized Bauer–Fike perturbation bound** for an individual eigenpair
`(\lambda, u)` of `(A, B)` under perturbation `(E, F)`:
`\min_j |\tilde{\lambda}_j - \lambda| \leq \frac{1}{\lambda_1(\tilde{B})}
  (\frac{\|E u\|_2}{\|u\|_2} + |\lambda| \frac{\|F u\|_2}{\|u\|_2})`. -/
theorem bauerFike_eigenpair [Nonempty ι] {A B E F : Matrix ι ι ℝ}
    (hAt : (A + E).IsSymm) (hBt : (B + F).PosDef)
    {lam : ℝ} {u : ι → ℝ} (hu : Matrix.IsPencilEigenpair A B lam u) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ |pencilEigenvalues (A + E) (B + F) hAt hBt j - lam|) ≤
      (pencilEigenvalues (B + F) 1 hBt.isHermitian.isSymm Matrix.PosDef.one
          ⟨0, Fintype.card_pos⟩)⁻¹ *
        (‖WithLp.toLp 2 (E *ᵥ u)‖ / ‖WithLp.toLp 2 u‖ +
          |lam| * (‖WithLp.toLp 2 (F *ᵥ u)‖ / ‖WithLp.toLp 2 u‖)) := by
  let R := CFC.sqrt (B + F)
  let S := Matrix.pencilNormalized (A + E) (B + F) (1 : Matrix ι ι ℝ)
  have hR_det : IsUnit R.det := hBt.posDef_cfcSqrt.2
  have hR_sq : R * R = B + F := CFC.sqrt_mul_sqrt_self (B + F) hBt.posSemidef.nonneg
  have hS : S.IsHermitian :=
    Matrix.isHermitian_pencilNormalized (Matrix.isHermitian_iff_isSymm.mpr hAt) (B + F) 1
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  let b := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  let lamt := pencilEigenvalues (A + E) (B + F) hAt hBt
  let m := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |lamt j - lam|)
  have hm_nonneg : 0 ≤ m := by
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ |lamt j - lam|)
    change 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |lamt j - lam|)
    rw [hj₀]
    exact abs_nonneg _
  let r : ι → ℝ := (A + E) *ᵥ u - lam • ((B + F) *ᵥ u)
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (R *ᵥ u)
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (R⁻¹ *ᵥ r)
  have hw_lin : w = (S - lam • 1).toEuclideanLin y := by
    apply WithLp.ofLp_injective 2
    simp only [w, y, S, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, pencilNormalized_one]
    have h1 : R⁻¹ *ᵥ ((A + E) *ᵥ u) = (R⁻¹ * (A + E) * R⁻¹) *ᵥ (R *ᵥ u) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul R hR_det, Matrix.mul_one]
    have h2 : R⁻¹ *ᵥ ((B + F) *ᵥ u) = R *ᵥ u := by
      rw [← hR_sq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc R⁻¹ R R,
        Matrix.nonsing_inv_mul R hR_det, Matrix.one_mul]
    rw [show r = (A + E) *ᵥ u - lam • ((B + F) *ᵥ u) from rfl,
      Matrix.mulVec_sub, Matrix.mulVec_smul, h1, h2]
  have hparseval_w : ‖w‖ ^ 2 = ∑ j : Fin (Fintype.card ι), ‖⟪b j, w⟫_ℝ‖ ^ 2 := by
    simpa only [sq] using (b.sum_sq_norm_inner_right w).symm
  have hparseval_y : ‖y‖ ^ 2 = ∑ j : Fin (Fintype.card ι), ‖⟪b j, y⟫_ℝ‖ ^ 2 := by
    simpa only [sq] using (b.sum_sq_norm_inner_right y).symm
  have hcoeff : ∀ j, ⟪b j, w⟫_ℝ = (lamt j - lam) * ⟪b j, y⟫_ℝ := fun j ↦ by
    have hSb : S.toEuclideanLin (b j) = lamt j • b j := by
      simpa only [b, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
        lamt, pencilEigenvalues_def, Matrix.IsHermitian.eigenvaluesInc_def,
        Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace j.rev
    have hsymm : (S - lam • (1 : Matrix ι ι ℝ)).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (hS.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all lam)))
    rw [hw_lin, ← hsymm (b j) y, map_sub, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hSb, ← sub_smul,
      inner_smul_left, starRingEnd_apply, star_trivial]
  have hm_mul_y : m * ‖y‖ ≤ ‖w‖ := by
    refine (sq_le_sq₀ (mul_nonneg hm_nonneg (norm_nonneg y)) (norm_nonneg w)).mp ?_
    rw [mul_pow, hparseval_y, hparseval_w, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hcoeff j, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (sq_le_sq₀ hm_nonneg (abs_nonneg _)).mpr (Finset.inf'_le _ (Finset.mem_univ j))
  have hu_le : ‖WithLp.toLp 2 u‖ ≤ ‖R⁻¹‖ * ‖y‖ := by
    have hu_eq : (EuclideanSpace.equiv ι ℝ).symm (R⁻¹ *ᵥ y) = WithLp.toLp 2 u := by
      apply WithLp.ofLp_injective 2
      change R⁻¹ *ᵥ (R *ᵥ u) = u
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hR_det, Matrix.one_mulVec]
    simpa only [hu_eq] using R⁻¹.l2_opNorm_mulVec y
  have hw_le : ‖w‖ ≤ ‖R⁻¹‖ * ‖WithLp.toLp 2 r‖ := by
    have hw_eq : (EuclideanSpace.equiv ι ℝ).symm (R⁻¹ *ᵥ WithLp.toLp 2 r) = w := rfl
    simpa only [hw_eq] using R⁻¹.l2_opNorm_mulVec (WithLp.toLp 2 r)
  have hr_le :
      ‖WithLp.toLp 2 r‖ ≤ ‖WithLp.toLp 2 (E *ᵥ u)‖ + |lam| * ‖WithLp.toLp 2 (F *ᵥ u)‖ := by
    have hr_eq : r = E *ᵥ u - lam • (F *ᵥ u) := by
      rw [show r = (A + E) *ᵥ u - lam • ((B + F) *ᵥ u) from rfl, Matrix.add_mulVec,
        Matrix.add_mulVec, smul_add, hu.mulVec_eq]
      abel
    have htoLp : WithLp.toLp 2 r = WithLp.toLp 2 (E *ᵥ u) - lam • WithLp.toLp 2 (F *ᵥ u) := by
      apply WithLp.ofLp_injective 2; simp [hr_eq]
    rw [htoLp]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  have hmain : m * ‖WithLp.toLp 2 u‖ ≤
      ‖R⁻¹‖ ^ 2 * (‖WithLp.toLp 2 (E *ᵥ u)‖ + |lam| * ‖WithLp.toLp 2 (F *ᵥ u)‖) := by
    calc
      m * ‖WithLp.toLp 2 u‖
        ≤ m * (‖R⁻¹‖ * ‖y‖) := mul_le_mul_of_nonneg_left hu_le hm_nonneg
      _ = ‖R⁻¹‖ * (m * ‖y‖) := by ring
      _ ≤ ‖R⁻¹‖ * ‖w‖ := mul_le_mul_of_nonneg_left hm_mul_y (norm_nonneg _)
      _ ≤ ‖R⁻¹‖ * (‖R⁻¹‖ * ‖WithLp.toLp 2 r‖) := mul_le_mul_of_nonneg_left hw_le (norm_nonneg _)
      _ = ‖R⁻¹‖ ^ 2 * ‖WithLp.toLp 2 r‖ := by ring
      _ ≤ ‖R⁻¹‖ ^ 2 * (‖WithLp.toLp 2 (E *ᵥ u)‖ + |lam| * ‖WithLp.toLp 2 (F *ᵥ u)‖) :=
            mul_le_mul_of_nonneg_left hr_le (sq_nonneg _)
  have hu_pos : 0 < ‖WithLp.toLp 2 u‖ :=
    norm_pos_iff.mpr fun h0 ↦ hu.ne_zero (congrArg WithLp.ofLp h0)
  rw [l2_opNorm_inv_cfcSqrt_sq hBt] at hmain
  refine (le_div_iff₀ hu_pos).mpr hmain |>.trans_eq ?_
  rw [mul_div_assoc, add_div, mul_div_assoc]

/-- Symmetric two-sided generalized **Bauer–Fike theorem**: existence of `B`-orthonormal and
`(B + F)`-orthonormal generalized eigenbases satisfying both forward and backward eigenspace
perturbation bounds. -/
theorem exists_isPencilEigenbasis_bauerFike [Nonempty ι] {A B E F : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.PosDef) (hE : E.IsSymm) (hBt : (B + F).PosDef) :
    ∃ (u ut : Fin (Fintype.card ι) → (ι → ℝ)),
      (∀ j k, u j ⬝ᵥ B *ᵥ u k = if j = k then 1 else 0) ∧
      (∀ k, Matrix.IsPencilEigenpair A B (pencilEigenvalues A B hA hB k) (u k)) ∧
      (∀ j k, ut j ⬝ᵥ (B + F) *ᵥ ut k = if j = k then 1 else 0) ∧
      (∀ k, Matrix.IsPencilEigenpair (A + E) (B + F)
        (pencilEigenvalues (A + E) (B + F) (hA.add hE) hBt k) (ut k)) ∧
      (∀ i, Finset.univ.inf' Finset.univ_nonempty (fun j ↦
          |pencilEigenvalues (A + E) (B + F) (hA.add hE) hBt j -
            pencilEigenvalues A B hA hB i|) ≤
        (pencilEigenvalues (B + F) 1 hBt.isHermitian.isSymm Matrix.PosDef.one
            ⟨0, Fintype.card_pos⟩)⁻¹ *
          (‖WithLp.toLp 2 (E *ᵥ u i)‖ / ‖WithLp.toLp 2 (u i)‖ +
            |pencilEigenvalues A B hA hB i| *
              (‖WithLp.toLp 2 (F *ᵥ u i)‖ / ‖WithLp.toLp 2 (u i)‖))) ∧
      (∀ i, Finset.univ.inf' Finset.univ_nonempty (fun j ↦
          |pencilEigenvalues A B hA hB j -
            pencilEigenvalues (A + E) (B + F) (hA.add hE) hBt i|) ≤
        (pencilEigenvalues B 1 hB.isHermitian.isSymm Matrix.PosDef.one
            ⟨0, Fintype.card_pos⟩)⁻¹ *
          (‖WithLp.toLp 2 (E *ᵥ ut i)‖ / ‖WithLp.toLp 2 (ut i)‖ +
            |pencilEigenvalues (A + E) (B + F) (hA.add hE) hBt i| *
              (‖WithLp.toLp 2 (F *ᵥ ut i)‖ / ‖WithLp.toLp 2 (ut i)‖))) := by
  obtain ⟨u, hortho, heig, -, -⟩ := exists_pencilEigenpairs_basis hA hB
  obtain ⟨ut, horthot, heigt, -, -⟩ := exists_pencilEigenpairs_basis (hA.add hE) hBt
  refine ⟨u, ut, hortho, heig, horthot, heigt,
    fun i ↦ bauerFike_eigenpair (hA.add hE) hBt (heig i), fun i ↦ ?_⟩
  have hswA : (A + E) + (-E) = A := add_neg_cancel_right A E
  have hswB : (B + F) + (-F) = B := add_neg_cancel_right B F
  have hA' : ((A + E) + (-E)).IsSymm := hswA.symm ▸ hA
  have hB' : ((B + F) + (-F)).PosDef := hswB.symm ▸ hB
  have hback := bauerFike_eigenpair (A := A + E) (B := B + F) (E := -E) (F := -F)
    hA' hB' (heigt i)
  have hnegE : WithLp.toLp 2 ((-E) *ᵥ ut i) = -WithLp.toLp 2 (E *ᵥ ut i) := by
    apply WithLp.ofLp_injective 2; simp [Matrix.neg_mulVec]
  have hnegF : WithLp.toLp 2 ((-F) *ᵥ ut i) = -WithLp.toLp 2 (F *ᵥ ut i) := by
    apply WithLp.ofLp_injective 2; simp [Matrix.neg_mulVec]
  simpa only [hswA, hswB, pencilEigenvalues_congr hswA hswB hA' hB' hA hB,
    hnegE, hnegF, norm_neg] using hback

private lemma abs_dotProduct_mulVec_le_l2_opNorm {M : Matrix ι ι ℝ} (x : ι → ℝ) :
    |x ⬝ᵥ M *ᵥ x| ≤ ‖M‖ * (x ⬝ᵥ x) := by
  let x' : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hsq : ‖x'‖ ^ 2 = x ⬝ᵥ x := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hinner : ⟪x', (EuclideanSpace.equiv ι ℝ).symm (M *ᵥ x')⟫_ℝ = x ⬝ᵥ M *ᵥ x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [← hinner, ← hsq]
  refine (abs_real_inner_le_norm x' _).trans ?_
  calc
    ‖x'‖ * ‖(EuclideanSpace.equiv ι ℝ).symm (M *ᵥ x')‖
      ≤ ‖x'‖ * (‖M‖ * ‖x'‖) := mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec x') (norm_nonneg _)
    _ = ‖M‖ * ‖x'‖ ^ 2 := by ring

private lemma smallest_eigenvalue_mul_dotProduct_le [Nonempty ι] {B : Matrix ι ι ℝ}
    (hB : B.PosDef) (x : ι → ℝ) :
    pencilEigenvalues B 1 hB.isHermitian.isSymm Matrix.PosDef.one ⟨0, Fintype.card_pos⟩ *
        (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < x ⬝ᵥ x := by
      simpa only [star_trivial, Matrix.one_mulVec] using Matrix.PosDef.one.dotProduct_mulVec_pos hx
    have hray := pencilEigenvalues_zero_le_rayleighPencil hB.isHermitian.isSymm Matrix.PosDef.one hx
    rwa [rayleighPencil_def, Matrix.one_mulVec, le_div_iff₀ hpos] at hray

/-- **Crawford's uniform perturbation bound**: for symmetric `(A, B)` with `B` positive definite
and symmetric perturbation `(E, F)` keeping `B + F` positive definite, every ascending eigenvalue
satisfies
`|\tilde{\lambda}_k - \lambda_k| \leq \lambda_1(B + F)^{-1} (\|E\|_2 + |\lambda_k|\|F\|_2)`. -/
theorem crawford_eigenvalue_bound [Nonempty ι] {A B E F : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.PosDef) (hE : E.IsSymm) (hBt : (B + F).PosDef)
    (k : Fin (Fintype.card ι)) :
    |pencilEigenvalues (A + E) (B + F) (hA.add hE) hBt k -
        pencilEigenvalues A B hA hB k| ≤
      (pencilEigenvalues (B + F) 1 hBt.isHermitian.isSymm Matrix.PosDef.one
          ⟨0, Fintype.card_pos⟩)⁻¹ *
        (‖E‖ + |pencilEigenvalues A B hA hB k| * ‖F‖) := by
  let lam := pencilEigenvalues A B hA hB k
  let lamt := pencilEigenvalues (A + E) (B + F) (hA.add hE) hBt k
  let lam1 := pencilEigenvalues (B + F) 1 hBt.isHermitian.isSymm Matrix.PosDef.one
    ⟨0, Fintype.card_pos⟩
  have hlam1_pos : 0 < lam1 :=
    posDef_pencilEigenvalues_pos hBt Matrix.PosDef.one ⟨0, Fintype.card_pos⟩
  obtain ⟨Flo, Fhi, hFlo_dim, hFhi_dim, hFlo_le, hFhi_ge⟩ :=
    exists_prefix_suffix_eigenspaces hA hB k
  obtain ⟨Flot, Fhit, hFlot_dim, hFhit_dim, hFlot_le, hFhit_ge⟩ :=
    exists_prefix_suffix_eigenspaces (hA.add hE) hBt k
  have hquad_err : ∀ x : ι → ℝ,
      |x ⬝ᵥ E *ᵥ x - lam * (x ⬝ᵥ F *ᵥ x)| ≤ (‖E‖ + |lam| * ‖F‖) * (x ⬝ᵥ x) := fun x ↦ by
    calc
      |x ⬝ᵥ E *ᵥ x - lam * (x ⬝ᵥ F *ᵥ x)|
        ≤ |x ⬝ᵥ E *ᵥ x| + |lam * (x ⬝ᵥ F *ᵥ x)| := abs_sub _ _
      _ = |x ⬝ᵥ E *ᵥ x| + |lam| * |x ⬝ᵥ F *ᵥ x| := by rw [abs_mul]
      _ ≤ ‖E‖ * (x ⬝ᵥ x) + |lam| * (‖F‖ * (x ⬝ᵥ x)) :=
            add_le_add (abs_dotProduct_mulVec_le_l2_opNorm x)
              (mul_le_mul_of_nonneg_left (abs_dotProduct_mulVec_le_l2_opNorm x) (abs_nonneg _))
      _ = (‖E‖ + |lam| * ‖F‖) * (x ⬝ᵥ x) := by ring
  have hinter : ∀ U V : Submodule ℝ (ι → ℝ),
      Module.finrank ℝ U = k.1 + 1 → Module.finrank ℝ V = Fintype.card ι - k.1 →
      ∃ x ∈ U ⊓ V, x ≠ 0 := fun U V hU hV ↦ by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ ?_
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hU, hV, hbot, finrank_bot, add_zero] at hsum
    have hle : Module.finrank ℝ ↥(U ⊔ V) ≤ Fintype.card ι :=
      (Submodule.finrank_le (U ⊔ V)).trans_eq (Module.finrank_pi ℝ)
    have hk := k.2
    omega
  have hfinish : ∀ d e : ℝ, ∀ x : ι → ℝ, x ≠ 0 →
      d * (x ⬝ᵥ (B + F) *ᵥ x) ≤ e → |e| ≤ (‖E‖ + |lam| * ‖F‖) * (x ⬝ᵥ x) →
      d ≤ lam1⁻¹ * (‖E‖ + |lam| * ‖F‖) := fun d e x hx0 hmul habs ↦ by
    have hposX : 0 < x ⬝ᵥ x := by
      simpa only [star_trivial, Matrix.one_mulVec] using Matrix.PosDef.one.dotProduct_mulVec_pos hx0
    by_cases hsign : d ≤ 0
    · exact hsign.trans (mul_nonneg (inv_nonneg.mpr hlam1_pos.le)
        (add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))))
    · have hcomb : (d * lam1) * (x ⬝ᵥ x) ≤ (‖E‖ + |lam| * ‖F‖) * (x ⬝ᵥ x) :=
        calc (d * lam1) * (x ⬝ᵥ x) = d * (lam1 * (x ⬝ᵥ x)) := by ring
          _ ≤ d * (x ⬝ᵥ (B + F) *ᵥ x) := mul_le_mul_of_nonneg_left
                (smallest_eigenvalue_mul_dotProduct_le hBt x) (not_le.mp hsign).le
          _ ≤ |e| := hmul.trans (le_abs_self e)
          _ ≤ (‖E‖ + |lam| * ‖F‖) * (x ⬝ᵥ x) := habs
      have hdiv := (mul_le_mul_iff_of_pos_right hposX).mp hcomb
      exact (le_inv_mul_iff₀ hlam1_pos).mpr (by linarith [hdiv])
  have hposB : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ B *ᵥ x := fun x hx0 ↦ by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hx0
  have hposBt : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (B + F) *ᵥ x := fun x hx0 ↦ by
    simpa only [star_trivial] using hBt.dotProduct_mulVec_pos hx0
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨x, hx, hx0⟩ := hinter Flo Fhit hFlo_dim hFhit_dim
    have h1 : x ⬝ᵥ A *ᵥ x ≤ lam * (x ⬝ᵥ B *ᵥ x) := by
      simpa only [rayleighPencil_def, div_le_iff₀ (hposB x hx0)] using hFlo_le x hx.1 hx0
    have h2 : lamt * (x ⬝ᵥ (B + F) *ᵥ x) ≤ x ⬝ᵥ (A + E) *ᵥ x := by
      simpa only [rayleighPencil_def, le_div_iff₀ (hposBt x hx0)] using hFhit_ge x hx.2 hx0
    have hdiff : (lamt - lam) * (x ⬝ᵥ (B + F) *ᵥ x) ≤ x ⬝ᵥ E *ᵥ x - lam * (x ⬝ᵥ F *ᵥ x) := by
      simp only [Matrix.add_mulVec, dotProduct_add] at h2 ⊢; linarith
    exact hfinish _ _ x hx0 hdiff (hquad_err x)
  · obtain ⟨x, hx, hx0⟩ := hinter Flot Fhi hFlot_dim hFhi_dim
    have h1 : lam * (x ⬝ᵥ B *ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
      simpa only [rayleighPencil_def, le_div_iff₀ (hposB x hx0)] using hFhi_ge x hx.2 hx0
    have h2 : x ⬝ᵥ (A + E) *ᵥ x ≤ lamt * (x ⬝ᵥ (B + F) *ᵥ x) := by
      simpa only [rayleighPencil_def, div_le_iff₀ (hposBt x hx0)] using hFlot_le x hx.1 hx0
    have hdiff : (lam - lamt) * (x ⬝ᵥ (B + F) *ᵥ x) ≤ -(x ⬝ᵥ E *ᵥ x - lam * (x ⬝ᵥ F *ᵥ x)) := by
      simp only [Matrix.add_mulVec, dotProduct_add] at h2 ⊢; linarith
    exact hfinish _ _ x hx0 hdiff (by simpa only [abs_neg] using hquad_err x)

/-- Parlett's weighted-norm generalized **Bauer–Fike perturbation bound** for an individual
eigenpair `(\lambda, u)` of `(A, B)` under perturbation `(E, F)`:
`\min_j |\tilde{\lambda}_j - \lambda| \leq
  (\|E u\|_{\tilde{B}^{-1}} + |\lambda| \|F u\|_{\tilde{B}^{-1}}) / \|u\|_{\tilde{B}}`. -/
theorem bauerFike_eigenpair_weightedNorm [Nonempty ι]
    {A B E F : Matrix ι ι ℝ} (hAt : (A + E).IsSymm) (hBt : (B + F).PosDef)
    {lam : ℝ} {u : ι → ℝ} (hu : Matrix.IsPencilEigenpair A B lam u) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ |pencilEigenvalues (A + E) (B + F) hAt hBt j - lam|) ≤
      (Matrix.weightedNorm (B + F)⁻¹ (WithLp.toLp 2 (E *ᵥ u)) +
        |lam| * Matrix.weightedNorm (B + F)⁻¹ (WithLp.toLp 2 (F *ᵥ u))) /
        Matrix.weightedNorm (B + F) (WithLp.toLp 2 u) := by
  let R := CFC.sqrt (B + F)
  let S := Matrix.pencilNormalized (A + E) (B + F) (1 : Matrix ι ι ℝ)
  have hR_det : IsUnit R.det := hBt.posDef_cfcSqrt.2
  have hR_sq : R * R = B + F := CFC.sqrt_mul_sqrt_self (B + F) hBt.posSemidef.nonneg
  have hS : S.IsHermitian :=
    Matrix.isHermitian_pencilNormalized (Matrix.isHermitian_iff_isSymm.mpr hAt) (B + F) 1
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  let b := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  let lamt := pencilEigenvalues (A + E) (B + F) hAt hBt
  let m := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |lamt j - lam|)
  have hm_nonneg : 0 ≤ m := by
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ |lamt j - lam|)
    exact (show 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |lamt j - lam|) from
      hj₀ ▸ abs_nonneg _)
  let r : ι → ℝ := (A + E) *ᵥ u - lam • ((B + F) *ᵥ u)
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (R *ᵥ u)
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (R⁻¹ *ᵥ r)
  have hw_lin : w = (S - lam • 1).toEuclideanLin y := by
    apply WithLp.ofLp_injective 2
    simp only [w, y, S, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.pencilNormalized_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have h1 : R⁻¹ *ᵥ ((A + E) *ᵥ u) = (R⁻¹ * (A + E) * R⁻¹) *ᵥ (R *ᵥ u) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul R hR_det, Matrix.mul_one]
    have h2 : R⁻¹ *ᵥ ((B + F) *ᵥ u) = R *ᵥ u := by
      rw [← hR_sq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc R⁻¹ R R,
        Matrix.nonsing_inv_mul R hR_det, Matrix.one_mul]
    rw [show r = (A + E) *ᵥ u - lam • ((B + F) *ᵥ u) from rfl,
      Matrix.mulVec_sub, Matrix.mulVec_smul, h1, h2]
  have hcoeff : ∀ j, ⟪b j, w⟫_ℝ = (lamt j - lam) * ⟪b j, y⟫_ℝ := fun j ↦ by
    have hSb : S.toEuclideanLin (b j) = lamt j • b j := by
      simpa only [b, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
        lamt, pencilEigenvalues_def, Matrix.IsHermitian.eigenvaluesInc_def,
        Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace j.rev
    have hsymm : (S - lam • (1 : Matrix ι ι ℝ)).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (hS.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all lam)))
    rw [hw_lin, ← hsymm (b j) y, map_sub, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hSb, ← sub_smul,
      inner_smul_left, starRingEnd_apply, star_trivial]
  have hm_mul_y : m * ‖y‖ ≤ ‖w‖ := by
    refine (sq_le_sq₀ (mul_nonneg hm_nonneg (norm_nonneg y)) (norm_nonneg w)).mp ?_
    rw [mul_pow, show ‖y‖ ^ 2 = ∑ j : Fin (Fintype.card ι), ‖⟪b j, y⟫_ℝ‖ ^ 2 from by
        simpa only [sq] using (b.sum_sq_norm_inner_right y).symm,
      show ‖w‖ ^ 2 = ∑ j : Fin (Fintype.card ι), ‖⟪b j, w⟫_ℝ‖ ^ 2 from by
        simpa only [sq] using (b.sum_sq_norm_inner_right w).symm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hcoeff j, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ hm_nonneg (abs_nonneg _)).mpr (Finset.inf'_le _ (Finset.mem_univ j)))
      (sq_nonneg _)
  have hR_tr_sq : Rᵀ * R = B + F := by
    rw [((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B + F))).isHermitian.isSymm).eq, hR_sq]
  have hRinv_tr_sq : (R⁻¹)ᵀ * R⁻¹ = (B + F)⁻¹ := by
    rw [((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B + F))).isHermitian.isSymm.inv).eq,
      ← Matrix.mul_inv_rev, hR_sq]
  have hy_norm : ‖y‖ = Matrix.weightedNorm (B + F) (WithLp.toLp 2 u) :=
    (Matrix.weightedNorm_eq_norm_toEuclideanLin hR_tr_sq (WithLp.toLp 2 u)).symm
  have hw_norm : ‖w‖ = Matrix.weightedNorm (B + F)⁻¹ (WithLp.toLp 2 r) :=
    (Matrix.weightedNorm_eq_norm_toEuclideanLin hRinv_tr_sq (WithLp.toLp 2 r)).symm
  have hr_eq : WithLp.toLp 2 r =
      WithLp.toLp 2 (E *ᵥ u) + -(lam • WithLp.toLp 2 (F *ᵥ u)) := by
    apply WithLp.ofLp_injective 2
    simp only [r, Matrix.add_mulVec, smul_add, hu.mulVec_eq,
      WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul]; abel
  have hr_le : Matrix.weightedNorm (B + F)⁻¹ (WithLp.toLp 2 r) ≤
      Matrix.weightedNorm (B + F)⁻¹ (WithLp.toLp 2 (E *ᵥ u)) +
        |lam| * Matrix.weightedNorm (B + F)⁻¹ (WithLp.toLp 2 (F *ᵥ u)) := by
    rw [hr_eq]
    refine (Matrix.weightedNorm_add_le_of_posSemidef hBt.inv.posSemidef _ _).trans_eq ?_
    rw [Matrix.weightedNorm_neg, Matrix.weightedNorm_smul]
  have hu_pos : 0 < Matrix.weightedNorm (B + F) (WithLp.toLp 2 u) :=
    lt_of_le_of_ne (Matrix.weightedNorm_nonneg _ _) fun h0 ↦ hu.ne_zero
      (congrArg WithLp.ofLp ((Matrix.weightedNorm_eq_zero_iff_of_posDef hBt).mp h0.symm))
  rw [hy_norm, hw_norm] at hm_mul_y
  exact (le_div_iff₀ hu_pos).mpr (hm_mul_y.trans hr_le)

/-- Symmetric two-sided Parlett weighted-norm **Bauer–Fike theorem** for simultaneous `B`- and
`(B + F)`-orthonormal eigenbases. -/
theorem exists_isPencilEigenbasis_bauerFike_weightedNorm [Nonempty ι] {A B E F : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.PosDef) (hE : E.IsSymm) (hBt : (B + F).PosDef) :
    ∃ (u ut : Fin (Fintype.card ι) → (ι → ℝ)),
      (∀ j k, u j ⬝ᵥ B *ᵥ u k = if j = k then 1 else 0) ∧
      (∀ k, Matrix.IsPencilEigenpair A B (pencilEigenvalues A B hA hB k) (u k)) ∧
      (∀ j k, ut j ⬝ᵥ (B + F) *ᵥ ut k = if j = k then 1 else 0) ∧
      (∀ k, Matrix.IsPencilEigenpair (A + E) (B + F)
        (pencilEigenvalues (A + E) (B + F) (hA.add hE) hBt k) (ut k)) ∧
      (∀ i, Finset.univ.inf' Finset.univ_nonempty (fun j ↦
          |pencilEigenvalues (A + E) (B + F) (hA.add hE) hBt j -
            pencilEigenvalues A B hA hB i|) ≤
        (Matrix.weightedNorm (B + F)⁻¹ (WithLp.toLp 2 (E *ᵥ u i)) +
          |pencilEigenvalues A B hA hB i| *
            Matrix.weightedNorm (B + F)⁻¹ (WithLp.toLp 2 (F *ᵥ u i))) /
          Matrix.weightedNorm (B + F) (WithLp.toLp 2 (u i))) ∧
      (∀ i, Finset.univ.inf' Finset.univ_nonempty (fun j ↦
          |pencilEigenvalues A B hA hB j -
            pencilEigenvalues (A + E) (B + F) (hA.add hE) hBt i|) ≤
        (Matrix.weightedNorm B⁻¹ (WithLp.toLp 2 (E *ᵥ ut i)) +
          |pencilEigenvalues (A + E) (B + F) (hA.add hE) hBt i| *
            Matrix.weightedNorm B⁻¹ (WithLp.toLp 2 (F *ᵥ ut i))) /
          Matrix.weightedNorm B (WithLp.toLp 2 (ut i))) := by
  obtain ⟨u, hortho, heig, -, -⟩ := exists_pencilEigenpairs_basis hA hB
  obtain ⟨ut, horthot, heigt, -, -⟩ := exists_pencilEigenpairs_basis (hA.add hE) hBt
  refine ⟨u, ut, hortho, heig, horthot, heigt,
    fun i ↦ bauerFike_eigenpair_weightedNorm (hA.add hE) hBt (heig i), fun i ↦ ?_⟩
  have hswA : (A + E) + (-E) = A := add_neg_cancel_right A E
  have hswB : (B + F) + (-F) = B := add_neg_cancel_right B F
  have hA' : ((A + E) + (-E)).IsSymm := hswA.symm ▸ hA
  have hB' : ((B + F) + (-F)).PosDef := hswB.symm ▸ hB
  have hback := bauerFike_eigenpair_weightedNorm (A := A + E) (B := B + F) (E := -E) (F := -F)
    hA' hB' (heigt i)
  have hneg (M : Matrix ι ι ℝ) :
      WithLp.toLp 2 ((-M) *ᵥ ut i) = -WithLp.toLp 2 (M *ᵥ ut i) := by
    apply WithLp.ofLp_injective 2; simp [Matrix.neg_mulVec]
  simpa only [hswA, hswB, pencilEigenvalues_congr hswA hswB hA' hB' hA hB,
    hneg E, hneg F, Matrix.weightedNorm_neg] using hback

private lemma finTwo_offDiagOne_posDef_pert :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hsum : star x ⬝ᵥ (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1) *ᵥ x =
        (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hsum]
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)

/-- Concrete `2 \times 2` non-vacuity witness with non-diagonal positive-definite matrices
`(A, B, C)` verifying `pencilEigenvalues_le_mul` and `mul_le_pencilEigenvalues`. -/
theorem pencil_eig_bounds_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 8]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    ∃ (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef),
      ∀ k : Fin 2,
        pencilEigenvalues A C hA.isHermitian.isSymm hC k *
          pencilEigenvalues C B hC.isHermitian.isSymm hB 0 ≤
          pencilEigenvalues A B hA.isHermitian.isSymm hB k ∧
        pencilEigenvalues A B hA.isHermitian.isSymm hB k ≤
          pencilEigenvalues A C hA.isHermitian.isSymm hC k *
          pencilEigenvalues C B hC.isHermitian.isSymm hB 1 := by
  intro A B C
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := finTwo_offDiagOne_posDef_pert
  have hC : C.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  exact ⟨hA, hB, hC, fun k ↦
    ⟨(mul_le_pencilEigenvalues hA hB hC k).1, (pencilEigenvalues_le_mul hA hB hC k).1⟩⟩

end PerturbationTheory

end Papers.arxiv_2212_03614
