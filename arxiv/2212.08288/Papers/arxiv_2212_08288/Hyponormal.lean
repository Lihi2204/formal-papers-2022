module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Moradi, Ibrahim Halil Gümüş,
   Mohammad Sababheh, "Further Properties of PPT and Hyponormal Matrices", arXiv:2212.08288,
   https://arxiv.org/abs/2212.08288v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08288.BlockPPT

import PaperLib.Analysis.Matrix.UnitaryPolar

/-!
# Semi-Hyponormal and Normal Matrix Inequalities for `arxiv-2212.08288`

Formalizes the Section 3 semi-hyponormal and normal matrix block, Loewner, and norm inequalities
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Block positivity characterization of semi-hyponormal matrices (`Theorem \ref{1}`):
  `fromBlocks |T| Tᴴ T |T| ≥ 0 ↔ IsSemiHyponormal T` (proved for all `T` without invertibility).
* Positive block matrix for sums of semi-hyponormal matrices (`\eqref{3}`).
* Geometric-mean modulus bound for sums of semi-hyponormal matrices (`Corollary` at
  `main.tex:594-597`) and its arithmetic-mean specialization for normal matrices (`\eqref{590}`).
* Triangle-type operator norm bound for sums of semi-hyponormal matrices (`Corollary \ref{14}`)
  and its normal specialization (`Remark` at `main.tex:618-620`).

## Main declarations

* `Papers.arxiv_2212_08288.theorem_1_fromBlocks_abs_posSemidef_iff_isSemiHyponormal`
* `Papers.arxiv_2212_08288.eq_3_fromBlocks_add_abs_posSemidef`
* `Papers.arxiv_2212_08288.corollary_add_semiHyponormal`
* `Papers.arxiv_2212_08288.eq_590_add_isStarNormal`
* `Papers.arxiv_2212_08288.corollary_14_norm_add_semiHyponormal`
* `Papers.arxiv_2212_08288.remark_norm_add_isStarNormal`
* `Papers.arxiv_2212_08288.nonvacuity_isSemiHyponormal`

## Source correspondence

Section 3 (`Theorem \ref{1}`, `\eqref{590}`, `Corollary` L594, `\eqref{3}`, `Corollary \ref{14}`,
`Remark` L618) of Hamid Reza Moradi, Ibrahim Halil Gümüş, and Mohammad Sababheh,
*Further Properties of PPT and Hyponormal Matrices* (`arXiv:2212.08288v1`, `main.tex:538-620`).

## Formalization notes

All compiled Section 3 semi-hyponormal and normal claims hold as stated. In `Theorem \ref{1}`,
the source proof writes `|T|^{-1/2}` as if `T` were invertible; the formalization avoids
invertibility by testing the polar-conjugated block matrix on `Sum.elim (-x) x`, so the
equivalence holds for all square complex matrices `T`.
-/

public section

noncomputable section

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2212_08288

section SemiHyponormal

private lemma le_of_fromBlocks_diag_same_posSemidef {n : Type*} [Finite n]
    {S B : Matrix n n ℂ} (hS : S.IsHermitian) (hB : B.IsHermitian)
    (hM : (Matrix.fromBlocks S S S B).PosSemidef) : S ≤ B := by
  classical
  have := Fintype.ofFinite n
  rw [Matrix.le_iff]
  refine posSemidef_of_re_dotProduct_nonneg (hB.sub hS) fun x ↦ ?_
  have hnn := hM.re_dotProduct_nonneg (Sum.elim (-x) x)
  have hinl : Sum.elim (-x) x ∘ Sum.inl = -x := rfl
  have hinr : Sum.elim (-x) x ∘ Sum.inr = x := rfl
  have hzero : S *ᵥ (-x) + S *ᵥ x = 0 := by
    rw [Matrix.mulVec_neg, neg_add_cancel]
  have hdiff : S *ᵥ (-x) + B *ᵥ x = (B - S) *ᵥ x := by
    rw [Matrix.mulVec_neg, Matrix.sub_mulVec, add_comm, sub_eq_add_neg]
  have hquad :
      star (Sum.elim (-x) x) ⬝ᵥ (Matrix.fromBlocks S S S B *ᵥ Sum.elim (-x) x) =
        star x ⬝ᵥ ((B - S) *ᵥ x) := by
    rw [Matrix.fromBlocks_mulVec, hinl, hinr, hzero, hdiff]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.star_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rwa [hquad] at hnn

private lemma posSemidef_fromBlocks_zero_left {n : Type*} [Finite n] {D : Matrix n n ℂ}
    (hD : D.PosSemidef) : (Matrix.fromBlocks (0 : Matrix n n ℂ) 0 0 D).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  have hHerm : (Matrix.fromBlocks (0 : Matrix n n ℂ) 0 0 D).IsHermitian :=
    Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero (by simp) hD.isHermitian
  refine posSemidef_of_re_dotProduct_nonneg hHerm fun v ↦ ?_
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (i | i) <;> rfl
  have hquad : star v ⬝ᵥ (Matrix.fromBlocks (0 : Matrix n n ℂ) 0 0 D *ᵥ v) =
      star (v ∘ Sum.inr) ⬝ᵥ (D *ᵥ (v ∘ Sum.inr)) := by
    conv_lhs => rw [hv, Matrix.fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hquad]
  exact hD.re_dotProduct_nonneg (v ∘ Sum.inr)

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma unitary_self_mul_conjTranspose' {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

/-- Block positivity characterization of semi-hyponormality: for any square complex matrix `T`,
the block matrix `fromBlocks |T| Tᴴ T |T|` is positive semidefinite if and only if `T` is
semi-hyponormal (`|T^*| ≤ |T|`). -/
theorem theorem_1_fromBlocks_abs_posSemidef_iff_isSemiHyponormal (T : Matrix n n ℂ) :
    (Matrix.fromBlocks (CFC.sqrt (Tᴴ * T)) Tᴴ T (CFC.sqrt (Tᴴ * T))).PosSemidef ↔
      IsSemiHyponormal T := by
  have hsqrt1 : CFC.sqrt (Tᴴ * T) = CFC.abs T :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).eq_abs_of_mul_self_eq
      (CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self T).nonneg)
  have hsqrt2 : CFC.sqrt (T * Tᴴ) = CFC.abs Tᴴ := by
    have hTT : (T * Tᴴ).PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose] using
        Matrix.posSemidef_conjTranspose_mul_self Tᴴ
    refine (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).eq_abs_of_mul_self_eq ?_
    rw [Matrix.conjTranspose_conjTranspose]
    exact CFC.sqrt_mul_sqrt_self _ hTT.nonneg
  constructor
  · intro hM
    obtain ⟨U, hU, hTU⟩ := exists_unitary_polar_decomp T
    let S : Matrix n n ℂ := CFC.sqrt (Tᴴ * T)
    have hS_herm : S.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Tᴴ * T))).isHermitian
    have hTabs : CFC.abs T = S := hsqrt1.symm
    have hM' : (Matrix.fromBlocks S S S (Uᴴ * S * U)).PosSemidef := by
      have hpolar := hM.fromBlocks_abs_of_polar hU (by rw [hTabs, ← hTU])
      simpa only [hTabs] using hpolar
    have hUSUherm : (Uᴴ * S * U).IsHermitian :=
      Matrix.isHermitian_conjTranspose_mul_mul U hS_herm
    have hle_conj : S ≤ Uᴴ * S * U :=
      le_of_fromBlocks_diag_same_posSemidef hS_herm hUSUherm hM'
    have hconj := conjugate_le_conjugate U hle_conj
    have hUU : U * Uᴴ = 1 := unitary_self_mul_conjTranspose' hU
    have hconj_eq : U * (Uᴴ * S * U) * Uᴴ = S := by
      rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hUU, Matrix.one_mul,
        Matrix.mul_assoc S, hUU, Matrix.mul_one]
    rw [hconj_eq, ← abs_conjTranspose_eq_unitary_conj hU hTU] at hconj
    exact (isSemiHyponormal_def T).mpr hconj
  · intro hT
    rw [isSemiHyponormal_def] at hT
    have hbase0 : (Matrix.fromBlocks (CFC.abs Tᴴ) T Tᴴ (CFC.abs T)).PosSemidef :=
      Matrix.posSemidef_fromBlocks_abs_conjTranspose_abs T
    have hbase : (Matrix.fromBlocks (CFC.sqrt (Tᴴ * T)) Tᴴ T
        (CFC.sqrt (T * Tᴴ))).PosSemidef := by
      rw [hsqrt1, hsqrt2]
      exact hbase0.fromBlocks_swap
    have hdiff_psd : (CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ)).PosSemidef :=
      Matrix.le_iff.mp hT
    have hdiag_psd : (Matrix.fromBlocks (0 : Matrix n n ℂ) 0 0
        (CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ))).PosSemidef :=
      posSemidef_fromBlocks_zero_left hdiff_psd
    have hsum : Matrix.fromBlocks (CFC.sqrt (Tᴴ * T)) Tᴴ T (CFC.sqrt (Tᴴ * T)) =
        Matrix.fromBlocks (CFC.sqrt (Tᴴ * T)) Tᴴ T (CFC.sqrt (T * Tᴴ)) +
          Matrix.fromBlocks 0 0 0 (CFC.sqrt (Tᴴ * T) - CFC.sqrt (T * Tᴴ)) := by
      rw [Matrix.fromBlocks_add]
      simp [add_sub_cancel]
    rw [hsum]
    exact hbase.add hdiag_psd

/-- Block positivity for sums of semi-hyponormal matrices: if `A` and `B` are semi-hyponormal,
then `fromBlocks (|A| + |B|) (A + B)ᴴ (A + B) (|A| + |B|)` is positive semidefinite. -/
theorem eq_3_fromBlocks_add_abs_posSemidef {A B : Matrix n n ℂ}
    (hA : IsSemiHyponormal A) (hB : IsSemiHyponormal B) :
    (Matrix.fromBlocks (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B))
      (A + B)ᴴ (A + B) (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B))).PosSemidef := by
  have h1 := (theorem_1_fromBlocks_abs_posSemidef_iff_isSemiHyponormal A).mpr hA
  have h2 := (theorem_1_fromBlocks_abs_posSemidef_iff_isSemiHyponormal B).mpr hB
  have hsum : Matrix.fromBlocks (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B))
      (A + B)ᴴ (A + B) (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)) =
      Matrix.fromBlocks (CFC.sqrt (Aᴴ * A)) Aᴴ A (CFC.sqrt (Aᴴ * A)) +
        Matrix.fromBlocks (CFC.sqrt (Bᴴ * B)) Bᴴ B (CFC.sqrt (Bᴴ * B)) := by
    rw [Matrix.fromBlocks_add, Matrix.conjTranspose_add]
  rw [hsum]
  exact h1.add h2

/-- Geometric-mean modulus inequality for sums of semi-hyponormal matrices: if `A` and `B` are
semi-hyponormal and `A + B = U * |A + B|` with `U` unitary, then
`|A + B| ≤ (|A| + |B|) # (Uᴴ * (|A| + |B|) * U)`. -/
theorem corollary_add_semiHyponormal {A B U : Matrix n n ℂ}
    (hA : IsSemiHyponormal A) (hB : IsSemiHyponormal B)
    (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (hAB : A + B = U * CFC.sqrt ((A + B)ᴴ * (A + B))) :
    CFC.sqrt ((A + B)ᴴ * (A + B)) ≤
      Matrix.posSemidefGeometricMean (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B))
        (Uᴴ * (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)) * U) :=
  (theorem_5_repaired_half (eq_3_fromBlocks_add_abs_posSemidef hA hB) hU hAB).1

private lemma abs_add_le_half_add_of_isSemiHyponormal {A B U : Matrix n n ℂ}
    (hA : IsSemiHyponormal A) (hB : IsSemiHyponormal B)
    (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (hAB : A + B = U * CFC.sqrt ((A + B)ᴴ * (A + B))) :
    CFC.sqrt ((A + B)ᴴ * (A + B)) ≤
      (1 / 2 : ℝ) • ((CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)) +
        Uᴴ * (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)) * U) := by
  have hS : (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)).PosSemidef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))).add
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B)))
  have hUSU : (Uᴴ * (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)) * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hS.conjTranspose_mul_mul_same U
  exact (corollary_add_semiHyponormal hA hB hU hAB).trans
    (hS.posSemidefGeometricMean_le_half_add hUSU)

/-- Arithmetic-mean modulus inequality for sums of normal matrices: if `A` and `B` are normal and
`A + B = U * |A + B|` with `U` unitary, then
`|A + B| ≤ (1 / 2) • ((|A| + |B|) + Uᴴ * (|A| + |B|) * U)`. -/
theorem eq_590_add_isStarNormal {A B U : Matrix n n ℂ}
    (hA : IsStarNormal A) (hB : IsStarNormal B)
    (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (hAB : A + B = U * CFC.sqrt ((A + B)ᴴ * (A + B))) :
    CFC.sqrt ((A + B)ᴴ * (A + B)) ≤
      (1 / 2 : ℝ) • ((CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)) +
        Uᴴ * (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)) * U) :=
  abs_add_le_half_add_of_isSemiHyponormal
    (isSemiHyponormal_of_isStarNormal hA) (isSemiHyponormal_of_isStarNormal hB) hU hAB

/-- Operator norm bound for sums of semi-hyponormal matrices: if `A` and `B` are
semi-hyponormal, then `‖A + B‖ ≤ ‖|A| + |B|‖`. -/
theorem corollary_14_norm_add_semiHyponormal {A B : Matrix n n ℂ}
    (hA : IsSemiHyponormal A) (hB : IsSemiHyponormal B) :
    ‖A + B‖ ≤ ‖CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)‖ := by
  obtain ⟨U, hU, hAB⟩ := exists_unitary_polar_decomp (A + B)
  have hle := abs_add_le_half_add_of_isSemiHyponormal hA hB hU hAB
  have habs_psd : (CFC.sqrt ((A + B)ᴴ * (A + B))).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ((A + B)ᴴ * (A + B)))
  have hnorm_le := l2_opNorm_le_of_le habs_psd hle
  have hUh : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (star ⟨U, hU⟩ : Matrix.unitaryGroup n ℂ).2
  have hnorm_abs : ‖CFC.sqrt ((A + B)ᴴ * (A + B))‖ = ‖A + B‖ := by
    rw [← conjTranspose_unitary_mul_polar hU hAB, l2_opNorm_unitary_mul hUh]
  have hnorm_conj :
      ‖Uᴴ * (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)) * U‖ =
        ‖CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)‖ := by
    rw [l2_opNorm_mul_unitary hU, l2_opNorm_unitary_mul hUh]
  rw [hnorm_abs, norm_smul, Real.norm_of_nonneg (by norm_num)] at hnorm_le
  have htri : ‖(CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)) +
      Uᴴ * (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)) * U‖ ≤
      2 * ‖CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)‖ := by
    calc ‖(CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)) +
            Uᴴ * (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)) * U‖
        ≤ ‖CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)‖ +
            ‖Uᴴ * (CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)) * U‖ := norm_add_le _ _
      _ = 2 * ‖CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)‖ := by rw [hnorm_conj, two_mul]
  linarith

/-- Operator norm bound for sums of normal matrices: if `A` and `B` are normal, then
`‖A + B‖ ≤ ‖|A| + |B|‖`. -/
theorem remark_norm_add_isStarNormal {A B : Matrix n n ℂ}
    (hA : IsStarNormal A) (hB : IsStarNormal B) :
    ‖A + B‖ ≤ ‖CFC.sqrt (Aᴴ * A) + CFC.sqrt (Bᴴ * B)‖ :=
  corollary_14_norm_add_semiHyponormal
    (isSemiHyponormal_of_isStarNormal hA) (isSemiHyponormal_of_isStarNormal hB)

/-- Non-vacuity witness for `IsHyponormal` and `IsSemiHyponormal`: on `Fin 2`,
`A = diag(1, 2)` and `B = [[0, 1], [1, 0]]` are non-zero, non-commuting Hermitian (hence normal,
hyponormal, and semi-hyponormal) matrices with non-zero sum `A + B`. -/
theorem nonvacuity_isSemiHyponormal :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    IsHyponormal A ∧ IsHyponormal B ∧ IsSemiHyponormal A ∧ IsSemiHyponormal B ∧
      A * B ≠ B * A ∧ A + B ≠ 0 := by
  intro A B
  have hA_norm : IsStarNormal A := by
    refine ⟨?_⟩
    change Aᴴ * A = A * Aᴴ
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hB_norm : IsStarNormal B := by
    refine ⟨?_⟩
    change Bᴴ * B = B * Bᴴ
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hA_hypo : IsHyponormal A := by
    rw [isHyponormal_iff]
    have hcomm : A * Aᴴ = Aᴴ * A := by
      simpa [Matrix.star_eq_conjTranspose] using hA_norm.star_comm_self.symm.eq
    rw [hcomm]
  have hB_hypo : IsHyponormal B := by
    rw [isHyponormal_iff]
    have hcomm : B * Bᴴ = Bᴴ * B := by
      simpa [Matrix.star_eq_conjTranspose] using hB_norm.star_comm_self.symm.eq
    rw [hcomm]
  refine ⟨hA_hypo, hB_hypo, hA_hypo.isSemiHyponormal, hB_hypo.isSemiHyponormal, ?_, ?_⟩
  · intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro hsum
    have h00 := congrFun (congrFun hsum 0) 0
    simp [A, B] at h00

end SemiHyponormal

end Papers.arxiv_2212_08288
