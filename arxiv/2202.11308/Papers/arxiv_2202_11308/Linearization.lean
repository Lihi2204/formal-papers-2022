module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Guo Liu, Zibu Liu, "Convergence of
   Oja's online principal component flow", arXiv:2202.11308, https://arxiv.org/abs/2202.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2202_11308.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearization Near Equilibria and Stability Classification

Formalization of Appendix 6.3 (, `\eqref{eq:linearization}`, and
`\eqref{eq:stable}`) of Jian-Guo Liu and Zibu Liu, *Convergence of Oja's online principal
component flow* (`arXiv:2202.11308`), computing the Fréchet derivative of `ojaField` at every
signed permutation equilibrium and proving linear Hurwitz stability iff `τ = 1`.

## Source correspondence

- Appendix 6.3 (, `\eqref{eq:linearization}`, `\eqref{eq:stable}`):
  `ojaFieldFDeriv`, `hasFDerivAt_ojaField`, `fderiv_ojaField`, `permColMatrix`,
  `ojaLinearizationBlock`, `fderiv_ojaField_signedPermColMatrix_col`,
  `fderiv_ojaField_permColMatrix_col`, `erratum4_printed_linearization_ne_fderiv`,
  `forall_ojaLinearizationBlock_diag_neg_iff_eq_one`,
  `inner_fderiv_ojaField_signedPermColMatrix_mul_skew`,
  `forall_inner_fderiv_ojaField_signedPermColMatrix_neg_iff_eq_one`.

## Formalization Notes

- `\eqref{eq:linearization}` (line 1497) prints `E_{τ(j), i}` instead of `E_{i, τ(j)}`;
  `fderiv_ojaField_permColMatrix_col` proves the exact `E_{i, τ(j)}` formula and
  `erratum4_printed_linearization_ne_fderiv` refutes the printed index order on `O(2)`.
-/

public section

noncomputable section

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators

namespace Papers.arxiv_2202_11308

section Linearization

variable {n : ℕ}

private def ojaUpperTriPart (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦ if r < c then 2 * M r c else if r = c then M r c else 0
private lemma ojaUpperTriPart_add (M N : Matrix (Fin n) (Fin n) ℝ) :
    ojaUpperTriPart (M + N) = ojaUpperTriPart M + ojaUpperTriPart N := by
  ext r c; simp only [ojaUpperTriPart, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> ring
private lemma ojaUpperTriPart_smul (a : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ojaUpperTriPart (a • M) = a • ojaUpperTriPart M := by
  ext r c; simp only [ojaUpperTriPart, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> ring
private lemma norm_ojaUpperTriPart_le (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖ojaUpperTriPart M‖ ≤ 2 * ‖M‖ := by
  have hsq : ‖ojaUpperTriPart M‖ ^ 2 ≤ (2 * ‖M‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ by
      simp only [ojaUpperTriPart, Matrix.of_apply]
      split_ifs <;> nlinarith [mul_self_nonneg (M r c)]
  nlinarith [norm_nonneg (ojaUpperTriPart M), norm_nonneg M]
private lemma ojaUpperTri_eq_part (A Q : Matrix (Fin n) (Fin n) ℝ) :
    ojaUpperTri A Q = ojaUpperTriPart (Qᵀ * A * Q) := by
  ext r c; simp [ojaUpperTri_apply, ojaUpperTriPart]
private lemma norm_transpose_mul_mul (X A Y : Matrix (Fin n) (Fin n) ℝ) :
    ‖Xᵀ * A * Y‖ ≤ ‖X‖ * ‖A‖ * ‖Y‖ :=
  (Matrix.frobenius_norm_mul _ _).trans <| mul_le_mul_of_nonneg_right
    ((Matrix.frobenius_norm_mul _ _).trans_eq (by rw [Matrix.frobenius_norm_transpose]))
    (norm_nonneg _)
private lemma norm_linSym_le (Q A H : Matrix (Fin n) (Fin n) ℝ) :
    ‖Hᵀ * A * Q + Qᵀ * A * H‖ ≤ 2 * ‖Q‖ * ‖A‖ * ‖H‖ := by
  linarith [norm_add_le (Hᵀ * A * Q) (Qᵀ * A * H),
    norm_transpose_mul_mul H A Q, norm_transpose_mul_mul Q A H]

/-- Explicit continuous linear Fréchet derivative of `ojaField A` at `Q`. -/
def ojaFieldFDeriv (A Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H ↦
        A * H - H * ojaUpperTri A Q - Q * ojaUpperTriPart (Hᵀ * A * Q + Qᵀ * A * H)
      map_add' := fun H₁ H₂ ↦ by
        simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        rw [show H₁ᵀ * A * Q + H₂ᵀ * A * Q + (Qᵀ * A * H₁ + Qᵀ * A * H₂) =
            (H₁ᵀ * A * Q + Qᵀ * A * H₁) + (H₂ᵀ * A * Q + Qᵀ * A * H₂) by abel,
          ojaUpperTriPart_add]; simp only [Matrix.mul_add]; abel
      map_smul' := fun a H ↦ by
        simp only [RingHom.id_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          ← smul_add, ojaUpperTriPart_smul, smul_sub] }
    (‖A‖ + ‖ojaUpperTri A Q‖ + 4 * ‖Q‖ ^ 2 * ‖A‖) fun H ↦ by
      have h3 : ‖Q * ojaUpperTriPart (Hᵀ * A * Q + Qᵀ * A * H)‖ ≤ 4 * ‖Q‖ ^ 2 * ‖A‖ * ‖H‖ :=
        (Matrix.frobenius_norm_mul _ _).trans <| (mul_le_mul_of_nonneg_left
          ((norm_ojaUpperTriPart_le _).trans (mul_le_mul_of_nonneg_left
            (norm_linSym_le Q A H) (by norm_num))) (norm_nonneg _)).trans_eq (by ring)
      change ‖A * H - H * ojaUpperTri A Q - Q * ojaUpperTriPart (Hᵀ * A * Q + Qᵀ * A * H)‖ ≤ _
      linarith [Matrix.frobenius_norm_mul A H, Matrix.frobenius_norm_mul H (ojaUpperTri A Q),
        norm_sub_le (A * H) (H * ojaUpperTri A Q),
        norm_sub_le (A * H - H * ojaUpperTri A Q) (Q * ojaUpperTriPart (Hᵀ * A * Q + Qᵀ * A * H))]
@[simp] theorem ojaFieldFDeriv_apply (A Q H : Matrix (Fin n) (Fin n) ℝ) :
    ojaFieldFDeriv A Q H = A * H - H * ojaUpperTri A Q -
      Q * Matrix.of (fun r c ↦ if r < c then 2 * (Hᵀ * A * Q + Qᵀ * A * H) r c
        else if r = c then (Hᵀ * A * Q + Qᵀ * A * H) r c else 0) := by rfl
theorem ojaFieldFDeriv_def (A Q : Matrix (Fin n) (Fin n) ℝ) :
    (ojaFieldFDeriv A Q : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) = fun H ↦
      A * H - H * ojaUpperTri A Q - Q * Matrix.of (fun r c ↦
        if r < c then 2 * (Hᵀ * A * Q + Qᵀ * A * H) r c
        else if r = c then (Hᵀ * A * Q + Qᵀ * A * H) r c else 0) :=
  funext (ojaFieldFDeriv_apply A Q)

/-- `ojaField A` is Fréchet differentiable at every `Q` with derivative `ojaFieldFDeriv A Q`. -/
theorem hasFDerivAt_ojaField (A Q : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (ojaField A) (ojaFieldFDeriv A Q) Q := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  let C : ℝ := 6 * ‖Q‖ * ‖A‖ + 2 * ‖A‖ + 1; have hC : 0 < C := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨min 1 (c / C), lt_min zero_lt_one (div_pos hc hC),
    fun H hH ↦ ?_⟩; rw [dist_zero_right] at hH
  have hHc : C * ‖H‖ ≤ c := (mul_le_mul_of_nonneg_left
    (lt_of_lt_of_le hH (min_le_right _ _)).le hC.le).trans_eq (mul_div_cancel₀ c hC.ne')
  have hTadd : ojaUpperTri A (Q + H) = ojaUpperTri A Q +
      ojaUpperTriPart (Hᵀ * A * Q + Qᵀ * A * H) + ojaUpperTriPart (Hᵀ * A * H) := by
    rw [ojaUpperTri_eq_part, ojaUpperTri_eq_part, show (Q + H)ᵀ * A * (Q + H) = Qᵀ * A * Q +
      (Hᵀ * A * Q + Qᵀ * A * H) + Hᵀ * A * H by
      simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel,
      ojaUpperTriPart_add, ojaUpperTriPart_add]
  have hrem : ojaField A (Q + H) - ojaField A Q - ojaFieldFDeriv A Q H =
      -H * (ojaUpperTriPart (Hᵀ * A * Q + Qᵀ * A * H) + ojaUpperTriPart (Hᵀ * A * H)) -
        Q * ojaUpperTriPart (Hᵀ * A * H) := by
    have hF : ojaFieldFDeriv A Q H =
        A * H - H * ojaUpperTri A Q - Q * ojaUpperTriPart (Hᵀ * A * Q + Qᵀ * A * H) := rfl
    rw [ojaField_eq_sub_mul_ojaUpperTri, ojaField_eq_sub_mul_ojaUpperTri, hF, hTadd]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul]; abel
  have hM2 : ‖Hᵀ * A * H‖ ≤ ‖A‖ * ‖H‖ * ‖H‖ := (norm_transpose_mul_mul H A H).trans_eq (by ring)
  have hM2' : ‖Hᵀ * A * H‖ ≤ ‖A‖ * ‖H‖ := hM2.trans <| (mul_le_mul_of_nonneg_left
    (lt_of_lt_of_le hH (min_le_left _ _)).le (by positivity)).trans_eq (mul_one _)
  have hR1 : ‖-H * (ojaUpperTriPart (Hᵀ * A * Q + Qᵀ * A * H) + ojaUpperTriPart (Hᵀ * A * H))‖ ≤
      (4 * ‖Q‖ * ‖A‖ + 2 * ‖A‖) * ‖H‖ * ‖H‖ := (Matrix.frobenius_norm_mul _ _).trans <| by
    rw [norm_neg]; exact (mul_le_mul_of_nonneg_left (le_trans ((norm_add_le _ _).trans
      (add_le_add (norm_ojaUpperTriPart_le _) (norm_ojaUpperTriPart_le _))) (show _ ≤
        (4 * ‖Q‖ * ‖A‖ + 2 * ‖A‖) * ‖H‖ by linarith [norm_linSym_le Q A H, hM2']))
      (norm_nonneg _)).trans_eq (by ring)
  have hR2 : ‖Q * ojaUpperTriPart (Hᵀ * A * H)‖ ≤ 2 * ‖Q‖ * ‖A‖ * ‖H‖ * ‖H‖ :=
    (Matrix.frobenius_norm_mul _ _).trans <| (mul_le_mul_of_nonneg_left ((norm_ojaUpperTriPart_le
      _).trans (mul_le_mul_of_nonneg_left hM2 (by norm_num))) (norm_nonneg _)).trans_eq (by ring)
  exact (congrArg norm hrem).trans_le (((norm_sub_le _ _).trans (by
    dsimp [C]; nlinarith [sq_nonneg ‖H‖])).trans (mul_le_mul_of_nonneg_right hHc (norm_nonneg _)))
/-- Exact Fréchet derivative `fderiv ℝ (ojaField A) Q = ojaFieldFDeriv A Q`. -/
theorem fderiv_ojaField (A Q : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (ojaField A) Q = ojaFieldFDeriv A Q := (hasFDerivAt_ojaField A Q).fderiv

/-- Column-permutation equilibrium matrix `[e_{τ 0}, ..., e_{τ (n-1)}] = τ⁻¹.permMatrix ℝ =
(τ.permMatrix ℝ)ᵀ`. -/
def permColMatrix (τ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (τ⁻¹ : Equiv.Perm (Fin n)).permMatrix ℝ
theorem permColMatrix_def (τ : Equiv.Perm (Fin n)) :
    permColMatrix τ = (τ⁻¹ : Equiv.Perm (Fin n)).permMatrix ℝ := by rfl
@[simp] theorem permColMatrix_apply (τ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permColMatrix τ i j = if i = τ j then 1 else 0 := by
  simp [permColMatrix_def, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
    Equiv.symm_apply_eq]
theorem permColMatrix_eq_transpose (τ : Equiv.Perm (Fin n)) :
    permColMatrix τ = (τ.permMatrix ℝ)ᵀ := by rw [permColMatrix_def, Matrix.transpose_permMatrix]
theorem permColMatrix_mem_orthogonalGroup (τ : Equiv.Perm (Fin n)) :
    permColMatrix τ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  permColMatrix_def τ ▸ mem_orthogonalGroup_of_mem_signedPermSet
    (mem_signedPermSet_iff.mpr ⟨fun _ ↦ 1, τ⁻¹, fun _ ↦ Or.inl rfl, by simp⟩)

private lemma mul_permColMatrix_apply (M : Matrix (Fin n) (Fin n) ℝ) (τ : Equiv.Perm (Fin n))
    (r c : Fin n) : (M * permColMatrix τ) r c = M r (τ c) := by
  simp [Matrix.mul_apply, permColMatrix_apply]
private lemma permColMatrix_transpose_mul_apply (τ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) : ((permColMatrix τ)ᵀ * M) r c = M (τ r) c := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, permColMatrix_apply]
private lemma permColMatrix_mul_apply (τ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n) : (permColMatrix τ * M) r c = M (τ.symm r) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ.symm r) (fun _ _ hb ↦ by
    simp [permColMatrix_apply, show r ≠ _ from fun h ↦ hb (τ.symm_apply_eq.mpr h).symm])
    (by simp)]; simp [permColMatrix_apply, τ.apply_symm_apply]

/-- Diagonal linearization matrix
`B_j = diag(λ) - λ_{τ(j)} I - 2 λ_{τ(j)} E_{τ(j)} - 2 ∑_{i < j} λ_i E_i`. -/
def ojaLinearizationBlock (lmb : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal lmb - lmb (τ j) • 1 - (2 * lmb (τ j)) • diagUnit (τ j) -
    (2 : ℝ) • ∑ i ∈ Finset.Iio j, lmb i • diagUnit i
theorem ojaLinearizationBlock_def (lmb : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    ojaLinearizationBlock lmb τ j = Matrix.diagonal lmb - lmb (τ j) • 1 -
      (2 * lmb (τ j)) • diagUnit (τ j) - (2 : ℝ) • ∑ i ∈ Finset.Iio j, lmb i • diagUnit i := by
  rfl
theorem ojaLinearizationBlock_apply_ne (lmb : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (j : Fin n)
    {r c : Fin n} (hrc : r ≠ c) : ojaLinearizationBlock lmb τ j r c = 0 := by
  simp [ojaLinearizationBlock_def, Matrix.diagonal_apply_ne _ hrc, Matrix.one_apply_ne hrc,
    Matrix.sum_apply, diagUnit_apply,
    fun i ↦ show ¬(r = i ∧ c = i) from fun h ↦ hrc (h.1.trans h.2.symm)]
theorem ojaLinearizationBlock_diag_lt (lmb : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) {j i : Fin n}
    (hprefix : ∀ k < j, τ k = k) (hij : i < j) :
    ojaLinearizationBlock lmb τ j i i = -lmb (τ j) - lmb i := by
  have hne : i ≠ τ j := fun h ↦ hij.ne (τ.injective ((hprefix i hij).trans h))
  simp [ojaLinearizationBlock_def, hne, diagUnit_apply, Matrix.sum_apply, hij]; ring
theorem ojaLinearizationBlock_diag_ge_ne (lmb : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) {j i : Fin n}
    (hji : j ≤ i) (hne : i ≠ τ j) : ojaLinearizationBlock lmb τ j i i = lmb i - lmb (τ j) := by
  have hsum : (∑ k ∈ Finset.Iio j, (lmb k • diagUnit k) i i) = 0 := Finset.sum_eq_zero fun k hk ↦
    by simp [diagUnit_apply, (lt_of_lt_of_le (Finset.mem_Iio.mp hk) hji).ne']
  simp only [ojaLinearizationBlock_def, Matrix.sub_apply, Matrix.diagonal_apply_eq,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, diagUnit_apply, hne, and_self,
    ↓reduceIte, Matrix.sum_apply] at hsum ⊢; rw [hsum]; ring
theorem ojaLinearizationBlock_diag_eq (lmb : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (j : Fin n)
    (hprefix : ∀ k < j, τ k = k) :
    ojaLinearizationBlock lmb τ j (τ j) (τ j) = -2 * lmb (τ j) := by
  have hsum : (∑ k ∈ Finset.Iio j, (lmb k • diagUnit k) (τ j) (τ j)) = 0 := Finset.sum_eq_zero
    fun k hk ↦ by have h := Finset.mem_Iio.mp hk; simp [diagUnit_apply, show τ j ≠ k from
      fun e ↦ h.ne (τ.injective (e.trans (hprefix k h).symm)).symm]
  simp only [ojaLinearizationBlock_def, Matrix.sub_apply, Matrix.diagonal_apply_eq,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, diagUnit_apply, and_self, ↓reduceIte,
    Matrix.sum_apply] at hsum ⊢; rw [hsum]; ring

private lemma diagonal_signed_conj (lmb ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    Matrix.diagonal ε * Matrix.diagonal lmb * Matrix.diagonal ε = Matrix.diagonal lmb := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; ext i j
  rcases eq_or_ne i j with rfl | h <;> [rcases hε i with hi | hi <;> simp [hi]; simp [h]]
private lemma permColMatrix_conj_diagonal (lmb : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    (permColMatrix τ)ᵀ * Matrix.diagonal lmb * permColMatrix τ =
      Matrix.diagonal (fun k ↦ lmb (τ k)) := by
  ext r c; rw [mul_permColMatrix_apply, permColMatrix_transpose_mul_apply]
  rcases eq_or_ne r c with rfl | hrc <;> simp [*, τ.injective.ne]
private lemma ojaFieldFDeriv_signedPerm_eq (lmb ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (P H : Matrix (Fin n) (Fin n) ℝ) :
    ojaFieldFDeriv (Matrix.diagonal lmb) (Matrix.diagonal ε * P) H =
      Matrix.diagonal ε * ojaFieldFDeriv (Matrix.diagonal lmb) P (Matrix.diagonal ε * H) := by
  have hD2 : Matrix.diagonal ε * Matrix.diagonal ε = 1 := by
    simpa [Matrix.diagonal_one] using diagonal_signed_conj (fun _ ↦ 1) ε hε
  have hcomm :
      Matrix.diagonal lmb * Matrix.diagonal ε = Matrix.diagonal ε * Matrix.diagonal lmb := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
  have hT : ojaUpperTri (Matrix.diagonal lmb) (Matrix.diagonal ε * P) =
      ojaUpperTri (Matrix.diagonal lmb) P := by
    ext r c; simp only [ojaUpperTri_apply, Matrix.transpose_mul, Matrix.diagonal_transpose]
    rw [show Pᵀ * Matrix.diagonal ε * Matrix.diagonal lmb * (Matrix.diagonal ε * P) =
      Pᵀ * (Matrix.diagonal ε * Matrix.diagonal lmb * Matrix.diagonal ε) * P by
      simp only [Matrix.mul_assoc], diagonal_signed_conj lmb ε hε]
  rw [ojaFieldFDeriv_apply, ojaFieldFDeriv_apply, hT, show Hᵀ * Matrix.diagonal lmb *
      (Matrix.diagonal ε * P) = (Matrix.diagonal ε * H)ᵀ * Matrix.diagonal lmb * P by
      simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal lmb) (Matrix.diagonal ε) P, hcomm,
        Matrix.mul_assoc],
    show (Matrix.diagonal ε * P)ᵀ * Matrix.diagonal lmb * H =
      Pᵀ * Matrix.diagonal lmb * (Matrix.diagonal ε * H) by
      simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal ε) (Matrix.diagonal lmb) H, ← hcomm,
        Matrix.mul_assoc]]
  simp only [Matrix.mul_sub, ← Matrix.mul_assoc, diagonal_signed_conj lmb ε hε, hD2,
    Matrix.one_mul]
private lemma ojaFieldFDeriv_permColMatrix_col (lmb : Fin n → ℝ) (τ : Equiv.Perm (Fin n))
    (j : Fin n) (hprefix : ∀ i < j, τ i = i) (H : Matrix (Fin n) (Fin n) ℝ) :
    (ojaFieldFDeriv (Matrix.diagonal lmb) (permColMatrix τ) H).col j =
      ojaLinearizationBlock lmb τ j *ᵥ H.col j -
        (2 * lmb (τ j)) • ∑ i ∈ Finset.Iio j, Matrix.single i (τ j) (1 : ℝ) *ᵥ H.col i := by
  let P := permColMatrix τ
  have hT : ojaUpperTri (Matrix.diagonal lmb) P = Matrix.diagonal (fun k ↦ lmb (τ k)) := by
    ext r c; rw [ojaUpperTri_apply, permColMatrix_conj_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have hM (i : Fin n) : (Hᵀ * Matrix.diagonal lmb * P + Pᵀ * Matrix.diagonal lmb * H) i j =
      lmb (τ j) * H (τ j) i + lmb (τ i) * H (τ i) j := by
    rw [Matrix.add_apply, mul_permColMatrix_apply, Matrix.mul_assoc Pᵀ,
      permColMatrix_transpose_mul_apply]
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, mul_comm]
  have hsingle (r : Fin n) : (∑ i ∈ Finset.Iio j,
      (Matrix.single i (τ j) (1 : ℝ) *ᵥ H.col i) r) = if r < j then H (τ j) r else 0 := by
    have ht (i : Fin n) : (Matrix.single i (τ j) (1 : ℝ) *ᵥ H.col i) r =
        if i = r then H (τ j) i else 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.single, Matrix.of_apply, Matrix.col_apply]
      rw [Finset.sum_eq_single (τ j) (fun _ _ h ↦ by simp [h.symm]) (by simp)]
      by_cases h : i = r <;> simp [h]
    simp_rw [ht]; simp [Finset.mem_Iio]
  have hB (r : Fin n) : (ojaLinearizationBlock lmb τ j *ᵥ H.col j) r =
      ojaLinearizationBlock lmb τ j r r * H r j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.col_apply]
    exact Finset.sum_eq_single r
      (fun _ _ hxr ↦ by rw [ojaLinearizationBlock_apply_ne lmb τ j hxr.symm, zero_mul]) (by simp)
  rw [ojaFieldFDeriv_apply, hT]; ext r
  simp only [Matrix.col_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hB, hsingle,
    permColMatrix_mul_apply, Matrix.of_apply]
  rcases lt_trichotomy (τ.symm r) j with hlt | heq | hgt
  · have hr : τ.symm r = r := (hprefix _ hlt).symm.trans (Equiv.apply_symm_apply τ r)
    have hri : r < j := hr ▸ hlt
    rw [ojaLinearizationBlock_diag_lt lmb τ hprefix hri, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      ite_eq_left_iff.mpr fun h ↦ absurd hri h, hr, hM, hprefix r hri]; ring
  · have hrt : r = τ j := (Equiv.symm_apply_eq τ).mp heq
    have hnlt : ¬ r < j :=
      fun h ↦ h.ne (((Equiv.symm_apply_eq τ).mpr (hprefix r h).symm).symm.trans heq)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd heq h.ne, ite_eq_left_iff.mpr fun h ↦ absurd heq h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnlt, heq, hM, hrt,
      ojaLinearizationBlock_diag_eq lmb τ j hprefix]; ring
  · have hne : r ≠ τ j := fun h ↦ hgt.ne' (by rw [h, Equiv.symm_apply_apply])
    have hnlt : ¬ r < j := fun h ↦ hgt.not_gt
      (show τ.symm r < j by rw [(Equiv.symm_apply_eq τ).mpr (hprefix r h).symm]; exact h)
    rw [ojaLinearizationBlock_diag_ge_ne lmb τ (not_lt.mp hnlt) hne, ite_eq_right_iff.mpr
      fun h ↦ absurd h hgt.not_gt, ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne',
      ite_eq_right_iff.mpr fun h ↦ absurd h hnlt]; ring

/-- Exact column-wise Fréchet derivative at `Q_* = diag ε * permColMatrix τ`
(`\eqref{eq:linearization}` corrected): when `∀ i < j, τ i = i`, the cross-column coupling matrix
is `E_{i, τ(j)}` (`Matrix.single i (τ j) 1`), NOT `E_{τ(j), i}`. -/
theorem fderiv_ojaField_signedPermColMatrix_col (lmb : Fin n → ℝ) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (τ : Equiv.Perm (Fin n)) (j : Fin n)
    (hprefix : ∀ i < j, τ i = i) (H : Matrix (Fin n) (Fin n) ℝ) :
    (fderiv ℝ (ojaField (Matrix.diagonal lmb)) (Matrix.diagonal ε * permColMatrix τ) H).col j =
      ojaLinearizationBlock lmb τ j *ᵥ H.col j - (2 * lmb (τ j)) •
        ∑ i ∈ Finset.Iio j, (ε i * ε (τ j)) • (Matrix.single i (τ j) (1 : ℝ) *ᵥ H.col i) := by
  have hcol (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
      (Matrix.diagonal ε * M).col k = Matrix.diagonal ε *ᵥ M.col k := by
    ext r; simp [Matrix.col_apply, Matrix.diagonal_mul, Matrix.mulVec_diagonal]
  have hDB : Matrix.diagonal ε * ojaLinearizationBlock lmb τ j * Matrix.diagonal ε =
      ojaLinearizationBlock lmb τ j := by
    ext r c; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases eq_or_ne r c with rfl | hrc
    · rcases hε r with hr | hr <;> simp [hr]
    · simp [ojaLinearizationBlock_apply_ne lmb τ j hrc]
  have hDE (i : Fin n) : Matrix.diagonal ε * Matrix.single i (τ j) (1 : ℝ) * Matrix.diagonal ε =
      (ε i * ε (τ j)) • Matrix.single i (τ j) (1 : ℝ) := by
    ext r c; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      Matrix.single, Matrix.of_apply]
    split_ifs with h <;> [rcases h with ⟨rfl, rfl⟩; skip] <;> ring
  rw [fderiv_ojaField, ojaFieldFDeriv_signedPerm_eq lmb ε hε (permColMatrix τ) H, hcol,
    ojaFieldFDeriv_permColMatrix_col lmb τ j hprefix, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_sum, hcol H j, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hDB]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcol H i, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hDE i, Matrix.smul_mulVec]

/-- Unsigned equilibrium column-wise Fréchet derivative (`ε = fun _ ↦ 1`) at `permColMatrix τ`. -/
theorem fderiv_ojaField_permColMatrix_col (lmb : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (j : Fin n)
    (hprefix : ∀ i < j, τ i = i) (H : Matrix (Fin n) (Fin n) ℝ) :
    (fderiv ℝ (ojaField (Matrix.diagonal lmb)) (permColMatrix τ) H).col j =
      ojaLinearizationBlock lmb τ j *ᵥ H.col j -
        (2 * lmb (τ j)) • ∑ i ∈ Finset.Iio j, Matrix.single i (τ j) (1 : ℝ) *ᵥ H.col i := by
  simpa using
    fderiv_ojaField_signedPermColMatrix_col lmb (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) τ j hprefix H

/-- Column-0 linearization at `permColMatrix τ` for `[NeZero n]`. -/
theorem fderiv_ojaField_permColMatrix_col_zero [NeZero n] (lmb : Fin n → ℝ)
    (τ : Equiv.Perm (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ) :
    (fderiv ℝ (ojaField (Matrix.diagonal lmb)) (permColMatrix τ) H).col 0 =
      ojaLinearizationBlock lmb τ 0 *ᵥ H.col 0 := by
  simpa [show Finset.Iio (0 : Fin n) = ∅ from by ext; simp] using
    fderiv_ojaField_permColMatrix_col lmb τ 0 (fun i hi ↦ absurd hi (Fin.not_lt_zero i)) H

/-- Corollary at `τ.permMatrix ℝ = permColMatrix τ⁻¹`. -/
theorem fderiv_ojaField_permMatrix_col (lmb : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (j : Fin n)
    (hprefix : ∀ i < j, τ.symm i = i) (H : Matrix (Fin n) (Fin n) ℝ) :
    (fderiv ℝ (ojaField (Matrix.diagonal lmb)) (τ.permMatrix ℝ) H).col j =
      ojaLinearizationBlock lmb τ⁻¹ j *ᵥ H.col j -
        (2 * lmb (τ⁻¹ j)) • ∑ i ∈ Finset.Iio j, Matrix.single i (τ⁻¹ j) (1 : ℝ) *ᵥ H.col i := by
  rw [show τ.permMatrix ℝ = permColMatrix τ⁻¹ by simp [permColMatrix_def]]
  exact fderiv_ojaField_permColMatrix_col lmb τ⁻¹ j hprefix H

/-- **Erratum #4 witness (`\eqref{eq:linearization}`, line 1497)**: for `n = 2`,
`lmb = ![2, 1]`, `τ = 1`, and skew-symmetric tangent vector `H = !![0, -1; 1, 0] ∈ T_1 O(2)`,
the true Fréchet derivative column `(fderiv ℝ (ojaField (diag lmb)) 1 H).col 1 = ![1, 0]` agrees
with `E_{i, τ(j)}` (`Matrix.single 0 1 1`) and differs from the paper's printed `E_{τ(j), i}`
(`Matrix.single 1 0 1`, which evaluates to `![3, 0]`). -/
theorem erratum4_printed_linearization_ne_fderiv :
    let lmb : Fin 2 → ℝ := ![2, 1]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    Hᵀ = -H ∧
      (fderiv ℝ (ojaField (Matrix.diagonal lmb)) (1 : Matrix (Fin 2) (Fin 2) ℝ) H).col 1 =
        ![1, 0] ∧
      ojaLinearizationBlock lmb 1 1 *ᵥ H.col 1 -
          (2 * lmb ((1 : Equiv.Perm (Fin 2)) 1)) •
            (Matrix.single (0 : Fin 2) 1 (1 : ℝ) *ᵥ H.col 0) = ![1, 0] ∧
      ojaLinearizationBlock lmb 1 1 *ᵥ H.col 1 -
          (2 * lmb ((1 : Equiv.Perm (Fin 2)) 1)) •
            (Matrix.single (1 : Fin 2) 0 (1 : ℝ) *ᵥ H.col 0) ≠
        (fderiv ℝ (ojaField (Matrix.diagonal lmb)) (1 : Matrix (Fin 2) (Fin 2) ℝ) H).col 1 := by
  dsimp only; let lmb : Fin 2 → ℝ := ![2, 1]
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  have hIio : Finset.Iio (1 : Fin 2) = {0} := by decide
  have hperm1 : permColMatrix (1 : Equiv.Perm (Fin 2)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hf := fderiv_ojaField_permColMatrix_col lmb (1 : Equiv.Perm (Fin 2)) 1 (fun _ _ ↦ rfl) H
  rw [hperm1, hIio, Finset.sum_singleton] at hf
  have hfd : (fderiv ℝ (ojaField (Matrix.diagonal lmb)) 1 H).col 1 = ![1, 0] := by
    rw [hf]; ext r; fin_cases r <;> simp [ojaLinearizationBlock_def, lmb, H, hIio, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.single, diagUnit_apply]; norm_num
  have hpr : ojaLinearizationBlock lmb 1 1 *ᵥ H.col 1 - (2 * lmb ((1 : Equiv.Perm (Fin 2)) 1)) •
      (Matrix.single (1 : Fin 2) 0 (1 : ℝ) *ᵥ H.col 0) = ![3, 0] := by
    ext r; fin_cases r <;> simp [ojaLinearizationBlock_def, lmb, H, hIio, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.single, diagUnit_apply]; norm_num
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, hfd, hf.symm.trans hfd, ?_⟩
  rw [hfd, hpr]; intro h; have h0 := congrFun h 0; norm_num at h0

private lemma perm_eq_one_of_step {τ : Equiv.Perm (Fin n)}
    (hstep : ∀ j : Fin n, (∀ i < j, τ i = i) → j ≤ τ j → τ j = j) : τ = 1 := by
  have hfix : ∀ k (j : Fin n), j.1 = k → τ j = j := fun k ↦ Nat.strong_induction_on k
    fun k ih j hk ↦ have hp : ∀ i < j, τ i = i := fun i hi ↦ ih i.1 (hk ▸ hi) i rfl
      hstep j hp (by_contra fun h ↦ (lt_of_not_ge h).ne (τ.injective (hp _ (lt_of_not_ge h))))
  ext j; exact congrArg Fin.val (hfix j.1 j rfl)

/-- **Linear stability classification (`\eqref{eq:stable}`, ambient Jacobian)**:
for strictly decreasing positive eigenvalues `λ_0 > ... > λ_{n-1} > 0`, all diagonal eigenvalues
of the linearization blocks `B_j` are strictly negative iff `τ = 1`. -/
theorem forall_ojaLinearizationBlock_diag_neg_iff_eq_one {lmb : Fin n → ℝ}
    (hlmb : StrictAnti lmb) (hpos : ∀ i, 0 < lmb i) (τ : Equiv.Perm (Fin n)) :
    (∀ j : Fin n, (∀ i < j, τ i = i) → ∀ i : Fin n, ojaLinearizationBlock lmb τ j i i < 0) ↔
      τ = 1 := by
  constructor
  · exact fun hneg ↦ perm_eq_one_of_step fun j hp hge ↦ by_contra fun hne ↦ by
      have hbi := hneg j hp j
      rw [ojaLinearizationBlock_diag_ge_ne lmb τ le_rfl (Ne.symm hne)] at hbi
      linarith [hlmb (lt_of_le_of_ne hge (Ne.symm hne))]
  · rintro rfl j hprefix i; rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ojaLinearizationBlock_diag_lt lmb 1 hprefix hij]; simp; linarith [hpos j, hpos i]
    · have h := ojaLinearizationBlock_diag_eq lmb 1 i hprefix
      simp only [Equiv.Perm.one_apply] at h; rw [h]; linarith [hpos i]
    · rw [ojaLinearizationBlock_diag_ge_ne lmb 1 hji.le hji.ne']; exact sub_neg.mpr (hlmb hji)

/-- **Tangent-space linearization and quadratic form (`T_{Q_*} O(n)`)**:
at `Q_* = diag ε * permColMatrix τ`, for any skew-symmetric `Ω` (`Ωᵀ = -Ω`), the tangent-space
Rayleigh pairing `⟪Q_* * Ω, fderiv (ojaField (diag lmb)) Q_* (Q_* * Ω)⟫` equals
`2 * ∑_{r < c} (lmb (τ c) - lmb (τ r)) * (Ω r c)^2`. -/
theorem inner_fderiv_ojaField_signedPermColMatrix_mul_skew (lmb : Fin n → ℝ) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (τ : Equiv.Perm (Fin n)) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : Ωᵀ = -Ω) :
    let Q := Matrix.diagonal ε * permColMatrix τ
    ⟪Q * Ω, fderiv ℝ (ojaField (Matrix.diagonal lmb)) Q (Q * Ω)⟫_ℝ =
      2 * ∑ r : Fin n, ∑ c ∈ Finset.Ioi r, (lmb (τ c) - lmb (τ r)) * (Ω r c) ^ 2 := by
  intro Q
  have hQmem : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    mem_orthogonalGroup_of_mem_signedPermSet (mem_signedPermSet_iff.mpr ⟨ε, τ⁻¹, hε, rfl⟩)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ lmb (τ i))
  have hQAQ : Qᵀ * Matrix.diagonal lmb * Q = D := by
    simp only [Q, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal ε) (Matrix.diagonal lmb) (Matrix.diagonal ε * _),
      ← Matrix.mul_assoc (Matrix.diagonal ε * Matrix.diagonal lmb) (Matrix.diagonal ε),
      diagonal_signed_conj lmb ε hε, ← Matrix.mul_assoc, permColMatrix_conj_diagonal]
  have hT : ojaUpperTri (Matrix.diagonal lmb) Q = D := by
    ext r c; rw [ojaUpperTri_apply, hQAQ]; dsimp only [D]; rw [Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have hQuad : (Q * Ω)ᵀ * Matrix.diagonal lmb * Q + Qᵀ * Matrix.diagonal lmb * (Q * Ω) =
      D * Ω - Ω * D := by
    rw [Matrix.transpose_mul, hΩ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.neg_mul,
      ← Matrix.mul_assoc Qᵀ, hQAQ, ← Matrix.mul_assoc (Qᵀ * Matrix.diagonal lmb) Q Ω, hQAQ]; abel
  let M : Matrix (Fin n) (Fin n) ℝ := D * Ω - Ω * D - ojaUpperTriPart (D * Ω - Ω * D)
  have hconj : fderiv ℝ (ojaField (Matrix.diagonal lmb)) Q (Q * Ω) = Q * M := by
    rw [fderiv_ojaField, ojaFieldFDeriv_apply, hT,
      show Matrix.diagonal lmb * (Q * Ω) = Q * (D * Ω) by
        rw [← hQAQ]; simp only [← Matrix.mul_assoc,
          (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQmem, Matrix.one_mul]]
    change Q * (D * Ω) - (Q * Ω) * D - Q * ojaUpperTriPart _ = Q * M
    rw [hQuad]; simp only [M, Matrix.mul_assoc, Matrix.mul_sub]
  rw [hconj, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    show Ωᵀ * Qᵀ * (Q * M) = Ωᵀ * ((Qᵀ * Q) * M) by simp only [Matrix.mul_assoc],
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQmem, Matrix.one_mul,
    ← Matrix.conjTranspose_eq_transpose_of_trivial Ω,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  have hterm (r c : Fin n) : Ω r c * M r c =
      (if r < c then (lmb (τ c) - lmb (τ r)) * (Ω r c) ^ 2 else 0) +
        (if c < r then (lmb (τ r) - lmb (τ c)) * (Ω r c) ^ 2 else 0) := by
    have hD (a b : Fin n) : (D * Ω - Ω * D) a b = (lmb (τ a) - lmb (τ b)) * Ω a b := by
      simp [D, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
    simp only [M, Matrix.sub_apply, hD, ojaUpperTriPart, Matrix.of_apply]
    rcases lt_trichotomy r c with h1 | rfl | h2 <;> simp [*, ne_of_gt, not_lt_of_gt] <;> ring
  have hswap : (∑ r : Fin n, ∑ c : Fin n,
      if c < r then (lmb (τ r) - lmb (τ c)) * (Ω r c) ^ 2 else 0) =
      ∑ r : Fin n, ∑ c : Fin n, if r < c then (lmb (τ c) - lmb (τ r)) * (Ω r c) ^ 2 else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [show Ω c r = -Ω r c by simpa [Matrix.transpose_apply] using congrFun (congrFun hΩ r) c,
      neg_sq]
  simp_rw [hterm, Finset.sum_add_distrib, hswap, ← two_mul, Finset.sum_ite, Finset.sum_const_zero,
    add_zero]; congr 2; ext r; exact Finset.sum_congr (by ext c; simp) fun _ _ ↦ rfl

/-- Tangent-space Hurwitz stability classification on `T_{Q_*} O(n)` (`\eqref{eq:stable}`):
the quadratic form `Ω ↦ ⟪Q_* Ω, Df(Q_*)(Q_* Ω)⟫` is strictly negative on all nonzero skew
matrices `Ω ≠ 0` iff `τ = 1`. -/
theorem forall_inner_fderiv_ojaField_signedPermColMatrix_neg_iff_eq_one
    {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb) (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (τ : Equiv.Perm (Fin n)) :
    (∀ Ω : Matrix (Fin n) (Fin n) ℝ, Ωᵀ = -Ω → Ω ≠ 0 →
      ⟪(Matrix.diagonal ε * permColMatrix τ) * Ω,
        fderiv ℝ (ojaField (Matrix.diagonal lmb)) (Matrix.diagonal ε * permColMatrix τ)
          ((Matrix.diagonal ε * permColMatrix τ) * Ω)⟫_ℝ < 0) ↔
      τ = 1 := by
  constructor
  · intro hneg; by_contra hτ
    obtain ⟨r, c, hrc, hτrc⟩ : ∃ r c : Fin n, r < c ∧ τ c < τ r := by
      by_contra hno; push Not at hno
      exact hτ (perm_eq_one_of_step fun j hp hge ↦ le_antisymm (by
        obtain ⟨m, hm⟩ := τ.surjective j; by_cases hmj : m < j
        · exact absurd (hm.symm.trans (hp m hmj)) hmj.ne'
        · exact ((not_lt.mp hmj).eq_or_lt.elim (· ▸ le_rfl) (hno j m)).trans_eq hm) hge)
    let Ω : Matrix (Fin n) (Fin n) ℝ := Matrix.single r c 1 - Matrix.single c r 1
    have hΩskew : Ωᵀ = -Ω := by
      ext i j; simp only [Ω, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply,
        Matrix.single, Matrix.of_apply]
      rcases eq_or_ne r i with rfl | _ <;> rcases eq_or_ne c j with rfl | _ <;>
        simp_all [hrc.ne, hrc.ne', and_comm]
    have hneg0 := hneg Ω hΩskew fun h0 ↦ by
      have hrc0 := congrFun (congrFun h0 r) c; simp [Ω, Matrix.single, hrc.ne'] at hrc0
    rw [inner_fderiv_ojaField_signedPermColMatrix_mul_skew lmb ε hε τ hΩskew] at hneg0
    have hsum : (∑ a : Fin n, ∑ b ∈ Finset.Ioi a, (lmb (τ b) - lmb (τ a)) * (Ω a b) ^ 2) =
        lmb (τ c) - lmb (τ r) := by
      rw [Finset.sum_eq_single r (fun a _ ha ↦ Finset.sum_eq_zero fun b hb ↦ by
          have : ¬(c = a ∧ r = b) := fun h ↦ lt_irrefl r
            ((hrc.trans_eq h.1).trans ((Finset.mem_Ioi.mp hb).trans_eq h.2.symm))
          simp [Ω, Matrix.single, ha.symm, this]) (by simp),
        Finset.sum_eq_single c (fun b hb hbc ↦ by
          have : ¬(c = r ∧ r = b) := fun h ↦ hrc.ne' h.1
          simp [Ω, Matrix.single, hbc.symm, this]) (by simp [hrc])]
      simp [Ω, Matrix.single, hrc.ne']
    linarith [sub_pos.mpr (hlmb hτrc)]
  · rintro rfl Ω hΩskew hΩne
    rw [inner_fderiv_ojaField_signedPermColMatrix_mul_skew lmb ε hε 1 hΩskew]
    obtain ⟨r₀, c₀, hrc₀, hΩ₀⟩ : ∃ r c : Fin n, r < c ∧ Ω r c ≠ 0 := by
      by_contra h; push Not at h; refine hΩne (Matrix.ext fun r c ↦ ?_)
      rcases lt_trichotomy r c with h1 | rfl | h2
      · exact h r c h1
      · have := congrFun (congrFun hΩskew r) r; simp at this ⊢; linarith
      · have hs := congrFun (congrFun hΩskew c) r
        simp only [Matrix.transpose_apply, Matrix.neg_apply, h c r h2, neg_zero] at hs
        exact hs
    have hle : (∑ r : Fin n, ∑ c ∈ Finset.Ioi r, (lmb c - lmb r) * (Ω r c) ^ 2) ≤
        (lmb c₀ - lmb r₀) * (Ω r₀ c₀) ^ 2 := by
      rw [Finset.sum_sigma']; simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using
        Finset.single_le_sum (a := ⟨r₀, c₀⟩)
          (f := fun p : Σ _ : Fin n, Fin n ↦ -((lmb p.2 - lmb p.1) * (Ω p.1 p.2) ^ 2))
          (fun p hp ↦ neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
            (hlmb (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2)).le) (sq_nonneg _)))
          (Finset.mem_sigma.mpr ⟨Finset.mem_univ r₀, Finset.mem_Ioi.mpr hrc₀⟩)
    have hneg_term : (lmb c₀ - lmb r₀) * (Ω r₀ c₀) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr (hlmb hrc₀)) (sq_pos_of_ne_zero hΩ₀)
    change (2 * ∑ r : Fin n, ∑ c ∈ Finset.Ioi r, (lmb c - lmb r) * (Ω r c) ^ 2) < 0; linarith

end Linearization

end Papers.arxiv_2202_11308
