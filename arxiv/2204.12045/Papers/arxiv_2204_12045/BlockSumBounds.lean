module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Cristian Conde, Hamid
   Reza Moradi, "Further numerical radius inequalities", arXiv:2204.12045,
   https://arxiv.org/abs/2204.12045. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12045.Preliminaries

/-!
# Block-Operator Numerical Radius Bounds for Sums of Products (`arXiv:2204.12045`)

Formalization of Theorem 2.1, Corollary 2.2 (`\eqref{17}`, `\eqref{19}`),
Corollary 2.3, and Remark 2.1 from Section 2 of Sababheh, Conde, and Moradi (`arXiv:2204.12045`).

## Main declarations

- `Papers.arxiv_2204_12045.numericalRadius_mul_add_mul_le_sup_opNorm_sq`: intermediate supremum
  form of Theorem 2.1, bounding `w(A B + C D)` by `w([[0, A B], [C D, 0]])` plus
  half the square root of `sup_θ ‖(e^{iθ} A B + e^{-iθ} D† C†)^2‖`.
- `Papers.arxiv_2204_12045.numericalRadius_mul_add_mul_le_opNorm_sq`,
  `Papers.arxiv_2204_12045.numericalRadius_mul_add_mul_le_two_numericalRadius_sq`: operator-norm
  and `2 * w(·)` repaired forms of Theorem 2.1, correcting the proof step replacing
  `‖(A B)^2‖` by `w((A B)^2)`.
- `Papers.arxiv_2204_12045.numericalRadius_add_le_blockOp`,
  `Papers.arxiv_2204_12045.numericalRadius_sub_le_blockOp`: specialization of Theorem 2.1 to
  `A ± C`.
- `Papers.arxiv_2204_12045.numericalRadius_add_le_sub_add_sqrt`,
  `Papers.arxiv_2204_12045.numericalRadius_sub_le_add_add_sqrt`,
  `Papers.arxiv_2204_12045.abs_opNorm_realPart_sub_imaginaryPart_sq_le`: Corollary 2.2
  (`\eqref{17}` repaired and `\eqref{19}` unconditional).
- `Papers.arxiv_2204_12045.opNorm_realPart_eq_imaginaryPart_of_sq_eq_zero`: Corollary 2.3
  (`A^2 = 0 → ‖ℜ A‖ = ‖ℑ A‖`).
- `Papers.arxiv_2204_12045.numericalRadius_le_inv_sqrt_two_mul_sqrt_sq_add`: Remark 2.1
  (`C = A` specialization recovering `w(A) ≤ (1 / √2) √(‖A‖^2 + ‖A^2‖)`).

## Source correspondence

- `main.tex` (`arXiv:2204.12045`, Section 2):
  - `\label{8}`: `numericalRadius_mul_add_mul_le_sup_opNorm_sq`,
    `numericalRadius_mul_add_mul_le_opNorm_sq`,
    `numericalRadius_mul_add_mul_le_two_numericalRadius_sq`,
    `numericalRadius_add_le_blockOp`, `numericalRadius_sub_le_blockOp`.
  - `\eqref{17}`: `numericalRadius_add_le_sub_add_sqrt`, `numericalRadius_sub_le_add_add_sqrt`.
  - `\eqref{19}`: `abs_opNorm_realPart_sub_imaginaryPart_sq_le`.
  - Corollary 2.3: `opNorm_realPart_eq_imaginaryPart_of_sq_eq_zero`.
  - Remark 2.1: `numericalRadius_le_inv_sqrt_two_mul_sqrt_sq_add`.

## Formalization Notes

In the proof of Theorem 2.1 (`\label{8}`, line 248 of `main.tex`),
`‖e^{2iθ} (A B)^2 + e^{-2iθ} (D^* C^*)^2 + A B D^* C^* + D^* C^* A B‖` is bounded above by
`w((A B)^2) + w((D^* C^*)^2) + ‖A B D^* C^* + D^* C^* A B‖`, whereas the triangle inequality gives
`‖(A B)^2‖ + ‖(D^* C^*)^2‖ + ‖A B D^* C^* + D^* C^* A B‖` (and `‖X‖ ≤ 2 w(X)` rather than
`‖X‖ ≤ w(X)`). Both repaired bounds and the exact intermediate supremum bound are proved here.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

namespace Papers.arxiv_2204_12045

open ContinuousLinearMap
open PaperLib.ContinuousLinearMap

section BlockSumBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma two_smul_realPart_exp_smul_blockOp_offDiag (X Y : E →L[ℂ] E) (θ : ℝ) :
    (2 : ℂ) • (ℜ (Complex.exp (θ * Complex.I) •
      blockOp (0 : E →L[ℂ] E) X Y (0 : E →L[ℂ] E)) :
      WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) =
      blockOp (0 : E →L[ℂ] E)
        (Complex.exp (θ * Complex.I) • X + Complex.exp (-(θ * Complex.I)) • Y†)
        (Complex.exp (θ * Complex.I) • Y + Complex.exp (-(θ * Complex.I)) • X†) 0 := by
  have hconj : star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  have h2inv : (2 : ℂ) * ((2⁻¹ : ℝ) : ℂ) = 1 := by push_cast; norm_num
  rw [realPart_apply_coe, ← Complex.coe_smul, smul_smul, h2inv, one_smul, ← star_eq_adjoint,
    star_smul, star_eq_adjoint, hconj, adjoint_blockOp]
  rw [← star_eq_adjoint, star_zero, ← blockOp_smul, ← blockOp_smul, ← blockOp_add]
  simp [star_eq_adjoint]

/-- Intermediate supremum bound from the proof of Theorem 2.1:
`w(A B + C D) ≤ w([[0, A B], [C D, 0]]) + (1 / 2) √(sup_θ ‖(e^{iθ} A B + e^{-iθ} D† C†)^2‖)`. -/
theorem numericalRadius_mul_add_mul_le_sup_opNorm_sq (A B C D : E →L[ℂ] E) :
    (A ∘L B + C ∘L D).numericalRadius ≤
      (blockOp (0 : E →L[ℂ] E) (A ∘L B) (C ∘L D) 0).numericalRadius +
        (1 / 2) * √(sSup (Set.range fun θ : ℝ ↦
          ‖((Complex.exp (θ * Complex.I) • (A ∘L B) +
            Complex.exp (-(θ * Complex.I)) • (D† ∘L C†))) ^ 2‖)) := by
  set X : E →L[ℂ] E := A ∘L B
  set Y : E →L[ℂ] E := C ∘L D
  set M₁ : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) := blockOp 0 X Y 0
  set M₂ : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) := blockOp 0 Y X 0
  have hM_sum : blockOp (0 : E →L[ℂ] E) (X + Y) (X + Y) 0 = M₁ + M₂ := by
    rw [← blockOp_add]; simp [add_comm]
  have hw_M₂ : M₂.numericalRadius = M₁.numericalRadius :=
    numericalRadius_blockOp_offDiag_swap Y X
  have hprod_eq : ∀ θ : ℝ,
      4 * ‖(ℜ (Complex.exp (θ * Complex.I) • M₁) :
          WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) ∘L
        (ℜ (Complex.exp (θ * Complex.I) • M₂) :
          WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E))‖ =
        ‖(Complex.exp (θ * Complex.I) • X +
          Complex.exp (-(θ * Complex.I)) • (D† ∘L C†)) ^ 2‖ := by
    intro θ
    set H₁ := (ℜ (Complex.exp (θ * Complex.I) • M₁) :
      WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E))
    set H₂ := (ℜ (Complex.exp (θ * Complex.I) • M₂) :
      WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E))
    set Z : E →L[ℂ] E :=
      Complex.exp (θ * Complex.I) • X + Complex.exp (-(θ * Complex.I)) • (D† ∘L C†)
    have hY_adj : Y† = D† ∘L C† := adjoint_comp C D
    have hX_adj : X† = B† ∘L A† := adjoint_comp A B
    have hZ_adj : Z† =
        Complex.exp (θ * Complex.I) • Y + Complex.exp (-(θ * Complex.I)) • X† := by
      have hconj1 : star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring_nf
      have hconj2 : star (Complex.exp (-(θ * Complex.I))) = Complex.exp (θ * Complex.I) := by
        rw [← hconj1, star_star]
      have hDC_adj : (D† ∘L C†)† = Y := by
        rw [← star_eq_adjoint, ← mul_def, star_mul, star_eq_adjoint, star_eq_adjoint,
          adjoint_adjoint, adjoint_adjoint, mul_def]
      dsimp [Z]
      rw [← star_eq_adjoint, star_add, star_smul, star_smul, star_eq_adjoint, star_eq_adjoint,
        hconj1, hconj2, hDC_adj, add_comm]
    have h2H₁ : (2 : ℂ) • H₁ = blockOp 0 Z (Z†) 0 := by
      simpa [H₁, M₁, Z, hY_adj, hZ_adj] using two_smul_realPart_exp_smul_blockOp_offDiag X Y θ
    have h2H₂ : (2 : ℂ) • H₂ = blockOp 0 (Z†) Z 0 := by
      simpa [H₂, M₂, Z, hY_adj, hZ_adj] using two_smul_realPart_exp_smul_blockOp_offDiag Y X θ
    have hcomp4 : (4 : ℂ) • (H₁ ∘L H₂) = blockOp (Z ^ 2) 0 0 ((Z ^ 2)†) := by
      have h4 : (4 : ℂ) • (H₁ ∘L H₂) = ((2 : ℂ) • H₁) ∘L ((2 : ℂ) • H₂) := by
        rw [smul_comp, comp_smul, smul_smul]; norm_num
      rw [h4, h2H₁, h2H₂, blockOp_comp_blockOp]
      simp [sq, mul_def, adjoint_comp]
    have hnorm4 : 4 * ‖H₁ ∘L H₂‖ = ‖blockOp (Z ^ 2) 0 0 ((Z ^ 2)†)‖ := by
      have hn := congrArg norm hcomp4
      rw [norm_smul, Complex.norm_ofNat] at hn
      exact hn
    rw [hnorm4, opNorm_blockOp_diag_eq_max, LinearIsometryEquiv.norm_map, max_self]
  have hrange : (Set.range fun θ : ℝ ↦
      4 * ‖(ℜ (Complex.exp (θ * Complex.I) • M₁) :
          WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) ∘L
        (ℜ (Complex.exp (θ * Complex.I) • M₂) :
          WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E))‖) =
      (Set.range fun θ : ℝ ↦
        ‖(Complex.exp (θ * Complex.I) • X +
          Complex.exp (-(θ * Complex.I)) • (D† ∘L C†)) ^ 2‖) := by
    ext y; simp [hprod_eq]
  have hmul_sup : 4 * sSup (Set.range fun θ : ℝ ↦
      ‖(ℜ (Complex.exp (θ * Complex.I) • M₁) :
          WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) ∘L
        (ℜ (Complex.exp (θ * Complex.I) • M₂) :
          WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E))‖) =
      sSup (Set.range fun θ : ℝ ↦
        ‖(Complex.exp (θ * Complex.I) • X +
          Complex.exp (-(θ * Complex.I)) • (D† ∘L C†)) ^ 2‖) := by
    rw [← hrange, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg (by positivity : (0 : ℝ) ≤ 4)]
    congr 1
    ext y
    simp only [Set.mem_smul_set, Set.mem_range, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩; exact ⟨θ, rfl⟩
    · rintro ⟨θ, rfl⟩; exact ⟨_, ⟨θ, rfl⟩, rfl⟩
  calc (X + Y).numericalRadius
      = (blockOp (0 : E →L[ℂ] E) (X + Y) (X + Y) 0).numericalRadius :=
        (numericalRadius_blockOp_offDiag_self_eq (X + Y)).symm
    _ = (M₁ + M₂).numericalRadius := by rw [hM_sum]
    _ ≤ (1 / 2) * ((M₁.numericalRadius + M₂.numericalRadius) +
          √((M₁.numericalRadius - M₂.numericalRadius) ^ 2 +
            4 * sSup (Set.range fun θ : ℝ ↦
              ‖(ℜ (Complex.exp (θ * Complex.I) • M₁) :
                  WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) ∘L
                (ℜ (Complex.exp (θ * Complex.I) • M₂) :
                  WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E))‖))) :=
        numericalRadius_add_le_abuOmar_kittaneh M₁ M₂
    _ = M₁.numericalRadius +
          (1 / 2) * √(sSup (Set.range fun θ : ℝ ↦
            ‖(Complex.exp (θ * Complex.I) • X +
              Complex.exp (-(θ * Complex.I)) • (D† ∘L C†)) ^ 2‖)) := by
        rw [hw_M₂, hmul_sup]
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        ring

/-- Operator-norm repaired form of Theorem 2.1:
`w(A B + C D) ≤ w([[0, A B], [C D, 0]]) +`
`(1 / 2) √(‖(A B)^2‖ + ‖(D† C†)^2‖ + ‖A B D† C† + D† C† A B‖)`. -/
theorem numericalRadius_mul_add_mul_le_opNorm_sq (A B C D : E →L[ℂ] E) :
    (A ∘L B + C ∘L D).numericalRadius ≤
      (blockOp (0 : E →L[ℂ] E) (A ∘L B) (C ∘L D) 0).numericalRadius +
        (1 / 2) * √(‖(A ∘L B) ^ 2‖ + ‖(D† ∘L C†) ^ 2‖ +
          ‖(A ∘L B) ∘L (D† ∘L C†) + (D† ∘L C†) ∘L (A ∘L B)‖) := by
  set X : E →L[ℂ] E := A ∘L B
  set W : E →L[ℂ] E := D† ∘L C†
  set M : ℝ := ‖X ^ 2‖ + ‖W ^ 2‖ + ‖X ∘L W + W ∘L X‖
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hsup_le : sSup (Set.range fun θ : ℝ ↦
      ‖(Complex.exp (θ * Complex.I) • X + Complex.exp (-(θ * Complex.I)) • W) ^ 2‖) ≤ M := by
    refine Real.sSup_le ?_ hM_nn
    rintro _ ⟨θ, rfl⟩
    set e₁ : ℂ := Complex.exp (θ * Complex.I)
    set e₂ : ℂ := Complex.exp (-(θ * Complex.I))
    have he₁_norm : ‖e₁‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have he₂_norm : ‖e₂‖ = 1 := by
      have h : -(↑θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      dsimp [e₂]; rw [h]; exact Complex.norm_exp_ofReal_mul_I (-θ)
    have he₁₂ : e₁ * e₂ = 1 := by
      dsimp [e₁, e₂]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hexp : (e₁ • X + e₂ • W) ^ 2 =
        (e₁ ^ 2) • (X ^ 2) + (e₂ ^ 2) • (W ^ 2) + (X ∘L W + W ∘L X) := by
      rw [sq, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
        smul_mul_smul_comm, smul_mul_smul_comm, sq, sq, sq, sq, he₁₂, mul_comm e₂ e₁, he₁₂,
        one_smul, one_smul, ← mul_def, ← mul_def]
      abel
    calc ‖(e₁ • X + e₂ • W) ^ 2‖
        = ‖(e₁ ^ 2) • (X ^ 2) + (e₂ ^ 2) • (W ^ 2) + (X ∘L W + W ∘L X)‖ := by rw [hexp]
      _ ≤ ‖(e₁ ^ 2) • (X ^ 2) + (e₂ ^ 2) • (W ^ 2)‖ + ‖X ∘L W + W ∘L X‖ := norm_add_le _ _
      _ ≤ ‖(e₁ ^ 2) • (X ^ 2)‖ + ‖(e₂ ^ 2) • (W ^ 2)‖ + ‖X ∘L W + W ∘L X‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖X ^ 2‖ + ‖W ^ 2‖ + ‖X ∘L W + W ∘L X‖ := by
          norm_num [norm_smul, norm_pow e₁ 2, norm_pow e₂ 2, he₁_norm, he₂_norm]
  calc (X + C ∘L D).numericalRadius
      ≤ (blockOp (0 : E →L[ℂ] E) X (C ∘L D) 0).numericalRadius +
          (1 / 2) * √(sSup (Set.range fun θ : ℝ ↦
            ‖(Complex.exp (θ * Complex.I) • X +
              Complex.exp (-(θ * Complex.I)) • W) ^ 2‖)) :=
        numericalRadius_mul_add_mul_le_sup_opNorm_sq A B C D
    _ ≤ (blockOp (0 : E →L[ℂ] E) X (C ∘L D) 0).numericalRadius + (1 / 2) * √M := by
        gcongr

/-- Numerical-radius (`2 * w(·)`) repaired form of Theorem 2.1:
`w(A B + C D) ≤ w([[0, A B], [C D, 0]]) +`
`(1 / 2) √(2 w((A B)^2) + 2 w((D† C†)^2) + ‖A B D† C† + D† C† A B‖)`. -/
theorem numericalRadius_mul_add_mul_le_two_numericalRadius_sq (A B C D : E →L[ℂ] E) :
    (A ∘L B + C ∘L D).numericalRadius ≤
      (blockOp (0 : E →L[ℂ] E) (A ∘L B) (C ∘L D) 0).numericalRadius +
        (1 / 2) * √(2 * ((A ∘L B) ^ 2).numericalRadius + 2 * ((D† ∘L C†) ^ 2).numericalRadius +
          ‖(A ∘L B) ∘L (D† ∘L C†) + (D† ∘L C†) ∘L (A ∘L B)‖) := by
  have h1 := ((A ∘L B) ^ 2).opNorm_le_two_mul_numericalRadius
  have h2 := ((D† ∘L C†) ^ 2).opNorm_le_two_mul_numericalRadius
  exact (numericalRadius_mul_add_mul_le_opNorm_sq A B C D).trans (by gcongr)

/-- Specialization of Theorem 2.1 (`\label{8}`, second display) to `A + C`:
`w(A + C) ≤ w([[0, A], [C, 0]]) + (1 / 2) √(‖A^2‖ + ‖C^2‖ + ‖A C† + C† A‖)`. -/
theorem numericalRadius_add_le_blockOp (A C : E →L[ℂ] E) :
    (A + C).numericalRadius ≤
      (blockOp (0 : E →L[ℂ] E) A C 0).numericalRadius +
        (1 / 2) * √(‖A ^ 2‖ + ‖C ^ 2‖ + ‖A ∘L C† + C† ∘L A‖) := by
  have h := numericalRadius_mul_add_mul_le_opNorm_sq A 1 C 1
  have hC_adj : ‖(C†) ^ 2‖ = ‖C ^ 2‖ := by
    rw [← star_eq_adjoint, ← star_pow, norm_star]
  rw [adjoint_one, one_def, comp_id, id_comp, comp_id, hC_adj] at h
  exact h

/-- Specialization of Theorem 2.1 (`\label{8}`, second display) to `A - C`:
`w(A - C) ≤ w([[0, A], [C, 0]]) + (1 / 2) √(‖A^2‖ + ‖C^2‖ + ‖A C† + C† A‖)`. -/
theorem numericalRadius_sub_le_blockOp (A C : E →L[ℂ] E) :
    (A - C).numericalRadius ≤
      (blockOp (0 : E →L[ℂ] E) A C 0).numericalRadius +
        (1 / 2) * √(‖A ^ 2‖ + ‖C ^ 2‖ + ‖A ∘L C† + C† ∘L A‖) := by
  have h := numericalRadius_add_le_blockOp A (-C)
  rw [← sub_eq_add_neg, numericalRadius_blockOp_offDiag_neg] at h
  have hanti : A ∘L (-C)† + (-C)† ∘L A = -(A ∘L C† + C† ∘L A) := by
    rw [map_neg, comp_neg, neg_comp, neg_add]
  rw [neg_sq, hanti, norm_neg] at h
  exact h

/-- Corollary 2.2 (`\eqref{17}`, plus sign, norm-squared form):
`w(A + C) ≤ w(A - C) + √(‖A^2‖ + ‖C^2‖ + ‖A C† + C† A‖)`. -/
theorem numericalRadius_add_le_sub_add_sqrt (A C : E →L[ℂ] E) :
    (A + C).numericalRadius ≤
      (A - C).numericalRadius + √(‖A ^ 2‖ + ‖C ^ 2‖ + ‖A ∘L C† + C† ∘L A‖) := by
  have h1 := numericalRadius_add_le_blockOp A C
  have h2 := numericalRadius_blockOp_offDiag_le_half_add A C
  linarith

/-- Corollary 2.2 (`\eqref{17}`, minus sign, norm-squared form):
`w(A - C) ≤ w(A + C) + √(‖A^2‖ + ‖C^2‖ + ‖A C† + C† A‖)`. -/
theorem numericalRadius_sub_le_add_add_sqrt (A C : E →L[ℂ] E) :
    (A - C).numericalRadius ≤
      (A + C).numericalRadius + √(‖A ^ 2‖ + ‖C ^ 2‖ + ‖A ∘L C† + C† ∘L A‖) := by
  have h1 := numericalRadius_sub_le_blockOp A C
  have h2 := numericalRadius_blockOp_offDiag_le_half_add A C
  linarith

private lemma realPart_sq_sub_imaginaryPart_sq (A : E →L[ℂ] E) :
    (ℜ A : E →L[ℂ] E) ^ 2 - (ℑ A : E →L[ℂ] E) ^ 2 = (ℜ (A ^ 2) : E →L[ℂ] E) := by
  have hA : A = (ℜ A : E →L[ℂ] E) + Complex.I • (ℑ A : E →L[ℂ] E) :=
    (realPart_add_I_smul_imaginaryPart A).symm
  have hA_sq : A ^ 2 =
      ((ℜ A : E →L[ℂ] E) ^ 2 - (ℑ A : E →L[ℂ] E) ^ 2) +
        Complex.I • ((ℜ A : E →L[ℂ] E) * (ℑ A : E →L[ℂ] E) +
          (ℑ A : E →L[ℂ] E) * (ℜ A : E →L[ℂ] E)) := by
    conv_lhs => rw [hA]
    rw [sq, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm,
      Complex.I_mul_I, neg_one_smul, sq, sq, smul_add]
    abel
  have hA_star_sq : (A ^ 2)† =
      ((ℜ A : E →L[ℂ] E) ^ 2 - (ℑ A : E →L[ℂ] E) ^ 2) -
        Complex.I • ((ℜ A : E →L[ℂ] E) * (ℑ A : E →L[ℂ] E) +
          (ℑ A : E →L[ℂ] E) * (ℜ A : E →L[ℂ] E)) := by
    rw [hA_sq, ← star_eq_adjoint, star_add, star_smul, star_sub, star_pow, star_pow,
      Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg,
      (ℜ A).2.star_eq, (ℑ A).2.star_eq, star_add, star_mul, star_mul,
      (ℜ A).2.star_eq, (ℑ A).2.star_eq, add_comm]
  rw [realPart_apply_coe (A ^ 2), star_eq_adjoint, hA_star_sq, hA_sq]
  set X := (ℜ A : E →L[ℂ] E) ^ 2 - (ℑ A : E →L[ℂ] E) ^ 2
  set Y := Complex.I • ((ℜ A : E →L[ℂ] E) * (ℑ A : E →L[ℂ] E) +
    (ℑ A : E →L[ℂ] E) * (ℜ A : E →L[ℂ] E))
  have hsum : (X + Y) + (X - Y) = (2 : ℝ) • X := by
    rw [two_smul]; abel
  ext x
  simp [hsum]

/-- Corollary 2.2 (`\eqref{19}`):
`|‖ℜ A‖ - ‖ℑ A‖|^2 ≤ (1 / 2) * (w(A^2) + ‖A^2‖)`. -/
theorem abs_opNorm_realPart_sub_imaginaryPart_sq_le (A : E →L[ℂ] E) :
    |‖(ℜ A : E →L[ℂ] E)‖ - ‖(ℑ A : E →L[ℂ] E)‖| ^ 2 ≤
      (1 / 2) * ((A ^ 2).numericalRadius + ‖A ^ 2‖) := by
  set r := ‖(ℜ A : E →L[ℂ] E)‖
  set m := ‖(ℑ A : E →L[ℂ] E)‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  have hm_nn : 0 ≤ m := norm_nonneg _
  have habs_le : |r - m| ^ 2 ≤ |r ^ 2 - m ^ 2| := by
    calc |r - m| ^ 2 = |r - m| * |r - m| := sq _
      _ ≤ |r - m| * (|r| + |m|) := mul_le_mul_of_nonneg_left (abs_sub r m) (abs_nonneg _)
      _ = |r - m| * |r + m| := by
          rw [abs_of_nonneg hr_nn, abs_of_nonneg hm_nn, abs_of_nonneg (add_nonneg hr_nn hm_nn)]
      _ = |(r - m) * (r + m)| := (abs_mul _ _).symm
      _ = |r ^ 2 - m ^ 2| := by ring_nf
  have hsq_diff : |r ^ 2 - m ^ 2| ≤ ‖(ℜ (A ^ 2) : E →L[ℂ] E)‖ := by
    have hr2 : r ^ 2 = ‖(ℜ A : E →L[ℂ] E) ^ 2‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, (ℜ A).2.star_eq, sq]
    have hm2 : m ^ 2 = ‖(ℑ A : E →L[ℂ] E) ^ 2‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, (ℑ A).2.star_eq, sq]
    rw [hr2, hm2, ← realPart_sq_sub_imaginaryPart_sq A]
    exact abs_norm_sub_norm_le _ _
  have hre_le : ‖(ℜ (A ^ 2) : E →L[ℂ] E)‖ ≤ (A ^ 2).numericalRadius := by
    have h0 := norm_cartesianSlice_le_numericalRadius (A ^ 2) 0
    rw [cartesianSlice_def, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at h0
    exact h0
  have hw_le : (A ^ 2).numericalRadius ≤ ‖A ^ 2‖ := (A ^ 2).numericalRadius_le_opNorm
  linarith

/-- Corollary 2.3: if `A ^ 2 = 0`, then `‖ℜ A‖ = ‖ℑ A‖`. -/
theorem opNorm_realPart_eq_imaginaryPart_of_sq_eq_zero {A : E →L[ℂ] E} (hA : A ^ 2 = 0) :
    ‖(ℜ A : E →L[ℂ] E)‖ = ‖(ℑ A : E →L[ℂ] E)‖ := by
  have h := abs_opNorm_realPart_sub_imaginaryPart_sq_le A
  rw [hA, numericalRadius_zero, norm_zero] at h
  norm_num at h
  exact sub_eq_zero.mp h

/-- Remark 2.1 (specialization `C = A` of Corollary 2.2, recovering Abu-Omar–Kittaneh):
`w(A) ≤ (1 / √2) * √(‖A‖ ^ 2 + ‖A ^ 2‖)`. -/
theorem numericalRadius_le_inv_sqrt_two_mul_sqrt_sq_add (A : E →L[ℂ] E) :
    A.numericalRadius ≤ (1 / Real.sqrt 2) * √(‖A‖ ^ 2 + ‖A ^ 2‖) := by
  have h := numericalRadius_add_le_sub_add_sqrt A A
  rw [sub_self, numericalRadius_zero, zero_add, ← two_smul ℂ A, numericalRadius_smul,
    Complex.norm_ofNat] at h
  have hcomm : A ∘L A† + A† ∘L A = (2 : ℝ) • ((ℜ A : E →L[ℂ] E) ^ 2 + (ℑ A : E →L[ℂ] E) ^ 2) := by
    rw [realPart_sq_add_imaginaryPart_sq, smul_smul, add_comm]
    norm_num
  have hnorm_anti : ‖A ∘L A† + A† ∘L A‖ ≤ 2 * ‖A‖ ^ 2 := by
    have h1 : ‖A * star A‖ = ‖A‖ ^ 2 := by
      simpa [sq] using CStarRing.norm_star_mul_self (x := star A)
    have h2 : ‖star A * A‖ = ‖A‖ ^ 2 := by
      simpa [sq] using CStarRing.norm_star_mul_self (x := A)
    calc ‖A ∘L A† + A† ∘L A‖
        ≤ ‖A ∘L A†‖ + ‖A† ∘L A‖ := norm_add_le _ _
      _ = ‖A‖ ^ 2 + ‖A‖ ^ 2 := by rw [← mul_def, ← mul_def, ← star_eq_adjoint, h1, h2]
      _ = 2 * ‖A‖ ^ 2 := by ring
  have hinside : ‖A ^ 2‖ + ‖A ^ 2‖ + ‖A ∘L A† + A† ∘L A‖ ≤ 2 * (‖A‖ ^ 2 + ‖A ^ 2‖) := by
    linarith
  have hsqrt : √(‖A ^ 2‖ + ‖A ^ 2‖ + ‖A ∘L A† + A† ∘L A‖) ≤
      Real.sqrt 2 * √(‖A‖ ^ 2 + ‖A ^ 2‖) := by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt hinside
  have h2 : 2 * A.numericalRadius ≤ Real.sqrt 2 * √(‖A‖ ^ 2 + ‖A ^ 2‖) := h.trans hsqrt
  have h2_eq : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
  have h3 : (A.numericalRadius * Real.sqrt 2) * Real.sqrt 2 ≤
      √(‖A‖ ^ 2 + ‖A ^ 2‖) * Real.sqrt 2 := by
    calc (A.numericalRadius * Real.sqrt 2) * Real.sqrt 2
        = (Real.sqrt 2 * Real.sqrt 2) * A.numericalRadius := by ring
      _ = 2 * A.numericalRadius := by rw [← h2_eq]
      _ ≤ Real.sqrt 2 * √(‖A‖ ^ 2 + ‖A ^ 2‖) := h2
      _ = √(‖A‖ ^ 2 + ‖A ^ 2‖) * Real.sqrt 2 := by ring
  exact le_of_mul_le_mul_right h3 (Real.sqrt_pos.mpr zero_lt_two)

end BlockSumBounds

end Papers.arxiv_2204_12045
