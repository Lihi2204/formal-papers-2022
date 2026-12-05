module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Antoine Maillard, Nikita
   Zhivotovskiy, "A remark on Kashin's discrepancy argument and partial coloring in the Komlós
   conjecture", arXiv:2206.08734, https://arxiv.org/abs/2206.08734. Original paper copyright (c)
   2022 Afonso S. Bandeira, Antoine Maillard, Nikita Zhivotovskiy (retained under CC BY 4.0),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.Vaaler

/-!
# Vaaler's Theorem

This module formalizes Vaaler's cube-slicing inequality from Afonso S.
Bandeira, Antoine Maillard, and Nikita Zhivotovskiy, *A remark on Kashin's discrepancy argument and
partial coloring in the Komlós conjecture* (`arXiv:2206.08734`), originally proved by J. D. Vaaler
(*Pacific J. Math.* 83 (1979), 543–553). For every real $d \times n$ matrix $A$ of full column rank
$\mathrm{rank}(A) = n$, pulling back the centered unit cube $Q_d = [-1/2, 1/2]^d$ along
$x \mapsto Ax$ yields a slice of $\mathbb{R}^n$ of Lebesgue volume at least
$(\det(A^\top A))^{-1/2}$.

## Main declarations

- `Papers.arxiv_2206_08734.vaaler_theorem`: indicator-integral formulation of Vaaler's
  cube-slicing inequality for
  $A : \mathrm{Matrix}\,(\mathrm{Fin}\,d)\,(\mathrm{Fin}\,n)\,\mathbb{R}$ with
  $\mathrm{rank}(A) = n$.
- `Papers.arxiv_2206_08734.vaaler_volume_theorem`: real Lebesgue volume formulation of Vaaler's
  cube-slicing inequality.
- `Papers.arxiv_2206_08734.tallWitnessMatrix`,
  `Papers.arxiv_2206_08734.tallWitnessMatrix_def`,
  `Papers.arxiv_2206_08734.tallWitnessMatrix_apply`: explicit non-diagonal $3 \times 2$ matrix
  with columns $(1, 1, 0)^\top$ and $(0, 1, 1)^\top$.
- `Papers.arxiv_2206_08734.vaaler_witness_tall_nonorthogonal`: concrete non-vacuity and
  computation witness verifying full column rank, non-orthogonal Gram off-diagonal entry $1$, Gram
  determinant $3$, and Vaaler's lower bound $1 / \sqrt{3}$.

## Source correspondence

Corresponds to `main.tex` (lines 151–157):
- `\label{thm:vaalera}`: `Papers.arxiv_2206_08734.vaaler_theorem`,
  `Papers.arxiv_2206_08734.vaaler_volume_theorem`.
- Concrete tall non-orthogonal witness for `\label{thm:vaalera}`:
  `Papers.arxiv_2206_08734.tallWitnessMatrix`,
  `Papers.arxiv_2206_08734.vaaler_witness_tall_nonorthogonal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_08734

open scoped Matrix

/-- **Vaaler's theorem** (Bandeira--Maillard--Zhivotovskiy, arXiv:2206.08734;
originally J. D. Vaaler, *Pacific J. Math.* 83 (1979)): for $d, n \in \mathbb{N}$,
$Q_d = [-1/2, 1/2]^d$, and $A \in \mathbb{R}^{d \times n}$ with $\mathrm{rank}(A) = n$,
$(\det(A^\top A))^{-1/2} \le \int_{\mathbb{R}^n} \mathbf{1}\{Ax \in Q_d\}\,dx$. -/
theorem vaaler_theorem {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (hA : A.rank = n) :
    1 / Real.sqrt (Aᵀ * A).det ≤
      ∫ x : Fin n → ℝ,
        Set.indicator {x : Fin n → ℝ | A *ᵥ x ∈ Matrix.halfUnitCube (Fin d)}
          (fun _ ↦ (1 : ℝ)) x :=
  Matrix.inv_sqrt_det_transpose_mul_le_integral_indicator_halfUnitCube_of_rank_eq
    (hA.trans (Fintype.card_fin n).symm)

/-- **Vaaler's theorem** in real Lebesgue volume form: for $d, n \in \mathbb{N}$,
$Q_d = [-1/2, 1/2]^d$, and $A \in \mathbb{R}^{d \times n}$ with $\mathrm{rank}(A) = n$,
$(\det(A^\top A))^{-1/2} \le \mathrm{vol}(\{x \in \mathbb{R}^n : Ax \in Q_d\})$. -/
theorem vaaler_volume_theorem {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (hA : A.rank = n) :
    1 / Real.sqrt (Aᵀ * A).det ≤
      MeasureTheory.volume.real {x : Fin n → ℝ | A *ᵥ x ∈ Matrix.halfUnitCube (Fin d)} :=
  Matrix.inv_sqrt_det_transpose_mul_le_volume_real_preimage_halfUnitCube_of_rank_eq
    (hA.trans (Fintype.card_fin n).symm)

/-- Non-diagonal $3 \times 2$ witness matrix with columns $(1, 1, 0)^\top$ and $(0, 1, 1)^\top$,
whose Gram matrix is $\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$. -/
def tallWitnessMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val ∨ i.val = j.val + 1 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2206_08734.tallWitnessMatrix`. -/
theorem tallWitnessMatrix_def :
    tallWitnessMatrix =
      Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
        if i.val = j.val ∨ i.val = j.val + 1 then 1 else 0 :=
  (rfl)

/-- Entry evaluation of `Papers.arxiv_2206_08734.tallWitnessMatrix`. -/
@[simp, grind =]
theorem tallWitnessMatrix_apply (i : Fin 3) (j : Fin 2) :
    tallWitnessMatrix i j = if i.val = j.val ∨ i.val = j.val + 1 then 1 else 0 :=
  (rfl)

/-- Intended-domain non-vacuity and computation witness for Vaaler's theorem on the tall
non-orthogonal $3 \times 2$ matrix `Papers.arxiv_2206_08734.tallWitnessMatrix`: its columns are
linearly independent ($\mathrm{rank} = 2$), its Gram matrix has off-diagonal entry $1$ and
determinant $3$, and `Papers.arxiv_2206_08734.vaaler_theorem` yields
$1 / \sqrt{3} \le \int_{\mathbb{R}^2} \mathbf{1}\{Ax \in Q_3\}\,dx$. -/
theorem vaaler_witness_tall_nonorthogonal :
    tallWitnessMatrix.rank = 2 ∧
      LinearIndependent ℝ tallWitnessMatrix.col ∧
      (tallWitnessMatrixᵀ * tallWitnessMatrix) 0 1 = 1 ∧
      (tallWitnessMatrixᵀ * tallWitnessMatrix).det = 3 ∧
      1 / Real.sqrt 3 ≤
        ∫ x : Fin 2 → ℝ,
          Set.indicator {x : Fin 2 → ℝ | tallWitnessMatrix *ᵥ x ∈ Matrix.halfUnitCube (Fin 3)}
            (fun _ ↦ (1 : ℝ)) x := by
  have hli : LinearIndependent ℝ tallWitnessMatrix.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 := congrFun hc 0
    have h2 := congrFun hc 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.col_apply,
      Fin.sum_univ_two, Fin.isValue, tallWitnessMatrix_apply] at h0 h2
    norm_num at h0 h2
    fin_cases j
    · exact h0
    · exact h2
  have hrank : tallWitnessMatrix.rank = 2 :=
    ((Matrix.rank_eq_card_iff_linearIndependent_col tallWitnessMatrix).mpr hli).trans
      (Fintype.card_fin 2)
  have hgram01 : (tallWitnessMatrixᵀ * tallWitnessMatrix) 0 1 = 1 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue,
      tallWitnessMatrix_apply]
    norm_num
  have hdet : (tallWitnessMatrixᵀ * tallWitnessMatrix).det = 3 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue,
      tallWitnessMatrix_apply]
    norm_num
  have hvaaler := vaaler_theorem tallWitnessMatrix hrank
  rw [hdet] at hvaaler
  exact ⟨hrank, hli, hgram01, hdet, hvaaler⟩

end Papers.arxiv_2206_08734
