module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alakhrass, "Numerical Radius of
   Products of Special Matrices", arXiv:2207.08721 (v1), https://arxiv.org/abs/2207.08721.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardNumericalRadius
public import PaperLib.Analysis.Matrix.Sectorial

/-!
# Numerical Radius Bounds for Hadamard Products of Sectorial Matrices

For complex square matrices $X, Y \in M_{n \times n}(\mathbb{C})$ that are sectorial,
rotationally sectorial, accretive-dissipative, strictly accretive ($\mathrm{Re}(X) > 0$), or
strictly dissipative ($\mathrm{Im}(X) > 0$), this module formalizes the block-positivity and
secant Hadamard-product numerical-radius inequalities of Mohammad Alakhrass,
*Numerical Radius of Products of Special Matrices* (`arXiv:2207.08721v1`, Section 2):

1. **Block Hadamard positivity and intermediate bound**: $2 \times 2$ block positive
   semidefiniteness for sectorial matrices (Lemma 2.2) and rotated sectorial Hadamard products,
   plus the Cartesian-real-part bound
   $w(X \odot Y) \le \sec\alpha_1 \sec\alpha_2 \, w(\mathrm{Re}(zX) \odot \mathrm{Re}(wY))$.
2. **Pairwise secant bounds and specializations**: $w(X \odot Y) \le \sec\alpha_1 \sec\alpha_2 \,
   w(X) w(Y)$, equal-angle specialization (refining Ando–Okubo for $\alpha \in [0, \pi / 4)$),
   accretive-dissipative bound $2 w(X) w(Y)$, Arlinskii–Popov spectral-radius bounds for
   strictly accretive and strictly dissipative matrices, and a non-commuting $2 \times 2$
   accretive-dissipative joint witness.
3. **$m$-fold Hadamard product bounds**: $w(\bigodot_{j} X_j) \le \prod_j \sec\alpha_j \, w(X_j)$
   for nonempty finite families ($m \ge 1$), with accretive-dissipative ($2^{m/2}$) and
   Arlinskii–Popov ($(1 + a^2)^{m/2}$) specializations.

Diagonal-entry and tangent-angle Hadamard numerical-radius inequalities (and the $2 \times 2$
unrotated $\mathrm{Re}(X)$ separation witness) are formalized in the companion module
`Papers.arxiv_2207_08721.HadamardDiagonalTangentBounds`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2207_08721`:

- `IsSectorialIn.posSemidef_fromBlocks_sec`,
  `IsSectorialIn.posSemidef_fromBlocks_hadamard_sec`, and
  `IsSectorialIn.numericalRadius_hadamard_le_sec_mul_cartesianRe`
  (block positivity and intermediate Cartesian-real-part bound).
- `IsRotSectorial.numericalRadius_hadamard_le_sec_mul`,
  `IsRotSectorial.numericalRadius_hadamard_le_sec_sq_mul`,
  `IsRotSectorial.numericalRadius_hadamard_le_sec_sq_and_lt_two_of_lt_pi_div_four`,
  `IsAccretiveDissipative.numericalRadius_hadamard_le_two_mul`,
  `PosDef.numericalRadius_hadamard_le_one_add_max_sq`,
  `IsStrictlyDissipativeIm.numericalRadius_hadamard_le_one_add_max_sq`, and
  `exists_noncommuting_isAccretiveDissipative_hadamard_fin_two`
  (pairwise secant Hadamard inequalities, specializations, and joint `Fin 2` witness).
- `numericalRadius_hadamardFinProd_le_prod_sec_mul`,
  `numericalRadius_hadamardFinProd_le_two_rpow_of_isAccretiveDissipative`,
  `numericalRadius_hadamardFinProd_le_one_add_sup'_sq_rpow_of_posDef_cartesianRe`, and
  `numericalRadius_hadamardFinProd_le_one_add_sup'_sq_rpow_of_isStrictlyDissipativeIm`
  ($m$-fold Hadamard product inequalities for `NeZero m`).

## Source correspondence

- Lemma 2.2: `IsSectorialIn.posSemidef_fromBlocks_sec`.
- Pairwise block Hadamard positivity and Eq. `(11)` (`main.tex:445`):
  `IsSectorialIn.posSemidef_fromBlocks_hadamard_sec` and
  `IsSectorialIn.numericalRadius_hadamard_le_sec_mul_cartesianRe`.
- Pairwise secant bound (Theorem 2.3, `main.tex:400`):
  `IsRotSectorial.numericalRadius_hadamard_le_sec_mul`.
- Equal-angle specialization (Eq. `(12)`, `main.tex:456`) and accretive-dissipative /
  Arlinskii–Popov remarks:
  `IsRotSectorial.numericalRadius_hadamard_le_sec_sq_mul`,
  `IsRotSectorial.numericalRadius_hadamard_le_sec_sq_and_lt_two_of_lt_pi_div_four`,
  `IsAccretiveDissipative.numericalRadius_hadamard_le_two_mul`,
  `PosDef.numericalRadius_hadamard_le_one_add_max_sq`, and
  `IsStrictlyDissipativeIm.numericalRadius_hadamard_le_one_add_max_sq`.
- $m$-fold Hadamard product theorem and corollaries:
  `numericalRadius_hadamardFinProd_le_prod_sec_mul`,
  `numericalRadius_hadamardFinProd_le_two_rpow_of_isAccretiveDissipative`,
  `numericalRadius_hadamardFinProd_le_one_add_sup'_sq_rpow_of_posDef_cartesianRe`, and
  `numericalRadius_hadamardFinProd_le_one_add_sup'_sq_rpow_of_isStrictlyDissipativeIm`.

## Formalization notes

- In the source statement Theorem 2.3 (`main.tex:403`), the RHS prints
  `\sec(\alpha_1)\sec(\alpha_1)` instead of `\sec(\alpha_1)\sec(\alpha_2)` (the proof uses
  `\sec(\alpha_1)\sec(\alpha_2)`).
- In the dissipative cases of the Arlinskii–Popov corollaries, the source reuses the accretive
  formula `|\lambda_1(\mathrm{Re}(X)^{-1}\mathrm{Im}(X))|`; for strictly dissipative matrices
  ($\mathrm{Im}(X) > 0$), rotating by $-i$ requires
  `|\lambda_1(\mathrm{Im}(X)^{-1}\mathrm{Re}(X))|` (which is formalized here).
- In the $m$-fold Hadamard theorem, the source prints $X_j \in \mathbb{M}^s_{n,\alpha_1}$
  instead of $\mathbb{M}^s_{n,\alpha_j}$.
-/

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Papers.arxiv_2207_08721

section Helpers

private lemma fromBlocks_hadamard_fromBlocks {n : Type*} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix n n ℂ) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ ⊙ Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ ⊙ A₂) (B₁ ⊙ B₂) (C₁ ⊙ C₂) (D₁ ⊙ D₂) := by
  ext (i | i) (j | j) <;> simp

private lemma l2_opNorm_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℝ) (A : Matrix n n ℂ) : ‖r • A‖ = |r| * ‖A‖ := by
  have h : r • A = (r : ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [h, norm_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma l2_opNorm_complex_smul_of_norm_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {z : ℂ} (hz : ‖z‖ = 1) (A : Matrix n n ℂ) : ‖z • A‖ = ‖A‖ := by
  rw [norm_smul, hz, one_mul]

private lemma sqrt_one_add_sq_mul_le_one_add_max_sq {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    Real.sqrt (1 + r₁ ^ 2) * Real.sqrt (1 + r₂ ^ 2) ≤ 1 + (max r₁ r₂) ^ 2 := by
  have hle₁ : Real.sqrt (1 + r₁ ^ 2) ≤ Real.sqrt (1 + (max r₁ r₂) ^ 2) :=
    Real.sqrt_le_sqrt (by gcongr; exact le_max_left r₁ r₂)
  have hle₂ : Real.sqrt (1 + r₂ ^ 2) ≤ Real.sqrt (1 + (max r₁ r₂) ^ 2) :=
    Real.sqrt_le_sqrt (by gcongr; exact le_max_right r₁ r₂)
  calc Real.sqrt (1 + r₁ ^ 2) * Real.sqrt (1 + r₂ ^ 2)
      ≤ Real.sqrt (1 + (max r₁ r₂) ^ 2) * Real.sqrt (1 + (max r₁ r₂) ^ 2) :=
        mul_le_mul hle₁ hle₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 1 + (max r₁ r₂) ^ 2 := Real.mul_self_sqrt (by positivity)

private lemma hadamardFinProd_real_smul {m : ℕ} {n : Type*}
    (c : Fin m → ℝ) (A : Fin m → Matrix n n ℂ) :
    hadamardFinProd (fun j ↦ c j • A j) = (∏ j : Fin m, c j) • hadamardFinProd A := by
  have hsmul (j : Fin m) : c j • A j = (c j : ℂ) • A j := by ext i k; simp [Complex.real_smul]
  simp_rw [hsmul, hadamardFinProd_smul, ← Complex.ofReal_prod]
  ext i k; simp [Complex.real_smul]

private lemma posSemidef_hadamardFinProd {n : Type*} :
    ∀ {d : ℕ} {M : Fin (d + 1) → Matrix n n ℂ},
      (∀ j, (M j).PosSemidef) → (hadamardFinProd M).PosSemidef
  | 0, M, hM => by
    rw [hadamardFinProd_one]
    exact hM 0
  | d + 1, M, hM => by
    rw [hadamardFinProd_succ]
    exact (hM 0).hadamard (posSemidef_hadamardFinProd (d := d) fun j ↦ hM j.succ)

private lemma hadamardFinProd_fromBlocks {m : ℕ} {n : Type*}
    (A B C D : Fin m → Matrix n n ℂ) :
    hadamardFinProd (fun j ↦ Matrix.fromBlocks (A j) (B j) (C j) (D j)) =
      Matrix.fromBlocks (hadamardFinProd A) (hadamardFinProd B)
        (hadamardFinProd C) (hadamardFinProd D) := by
  ext (i | i) (j | j) <;> simp

end Helpers

/-! ### Block Hadamard Positivity and Intermediate Bound -/

section BlockHadamard

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Block positivity characterization for sectorial matrices (Lemma 2.2): if
`0 ≤ α < Real.pi / 2` and `T.IsSectorialIn α`, then the `2 × 2` block matrix with diagonal blocks
`((Real.cos α)⁻¹ : ℝ) • T.cartesianRe` and off-diagonal blocks `T`, `Tᴴ` is positive semidefinite.
-/
theorem IsSectorialIn.posSemidef_fromBlocks_sec {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    {T : Matrix n n ℂ} (hT : T.IsSectorialIn α) :
    (Matrix.fromBlocks (((Real.cos α)⁻¹ : ℝ) • T.cartesianRe) T
      Tᴴ (((Real.cos α)⁻¹ : ℝ) • T.cartesianRe)).PosSemidef :=
  Matrix.IsSectorialIn.posSemidef_fromBlocks_sec hα₀ hα hT

/-- Block Hadamard positivity for two rotated sectorial matrices: if `0 ≤ α₁, α₂ < Real.pi / 2`,
`(z • X).IsSectorialIn α₁`, and `(w • Y).IsSectorialIn α₂`, then the `2 × 2` block matrix with
diagonal blocks `((Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ : ℝ) • ((z • X).cartesianRe ⊙
(w • Y).cartesianRe)` and off-diagonal blocks `(z * w) • (X ⊙ Y)`, `star (z * w) • (X ⊙ Y)ᴴ`
is positive semidefinite. -/
theorem IsSectorialIn.posSemidef_fromBlocks_hadamard_sec {α₁ α₂ : ℝ}
    (hα₁₀ : 0 ≤ α₁) (hα₁ : α₁ < Real.pi / 2) (hα₂₀ : 0 ≤ α₂) (hα₂ : α₂ < Real.pi / 2)
    {z w : ℂ} {X Y : Matrix n n ℂ}
    (hX : (z • X).IsSectorialIn α₁) (hY : (w • Y).IsSectorialIn α₂) :
    (Matrix.fromBlocks
      (((Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ : ℝ) • ((z • X).cartesianRe ⊙ (w • Y).cartesianRe))
      ((z * w) • (X ⊙ Y))
      (star (z * w) • (X ⊙ Y)ᴴ)
      (((Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ : ℝ) •
        ((z • X).cartesianRe ⊙ (w • Y).cartesianRe))).PosSemidef := by
  have hblk := (hX.posSemidef_fromBlocks_sec hα₁₀ hα₁).hadamard
    (hY.posSemidef_fromBlocks_sec hα₂₀ hα₂)
  have hdiag :
      (((Real.cos α₁)⁻¹ : ℝ) • (z • X).cartesianRe) ⊙
        (((Real.cos α₂)⁻¹ : ℝ) • (w • Y).cartesianRe) =
      ((Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ : ℝ) • ((z • X).cartesianRe ⊙ (w • Y).cartesianRe) := by
    rw [smul_hadamard, hadamard_smul, smul_smul]
  have hoff₁ : (z • X) ⊙ (w • Y) = (z * w) • (X ⊙ Y) := by
    rw [smul_hadamard, hadamard_smul, smul_smul]
  have hoff₂ : (z • X)ᴴ ⊙ (w • Y)ᴴ = star (z * w) • (X ⊙ Y)ᴴ := by
    rw [conjTranspose_smul, conjTranspose_smul, smul_hadamard, hadamard_smul, smul_smul,
      ← conjTranspose_hadamard, hadamard_comm Y X, star_mul', mul_comm (star z) (star w)]
  rwa [fromBlocks_hadamard_fromBlocks, hdiag, hoff₁, hoff₂] at hblk

/-- Intermediate Cartesian-real-part bound for Hadamard products of rotated sectorial matrices:
under `0 ≤ α₁, α₂ < Real.pi / 2`, `‖z‖ = ‖w‖ = 1`, `(z • X).IsSectorialIn α₁`, and
`(w • Y).IsSectorialIn α₂`,
`(X ⊙ Y).numericalRadius ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
((z • X).cartesianRe ⊙ (w • Y).cartesianRe).numericalRadius`. -/
theorem IsSectorialIn.numericalRadius_hadamard_le_sec_mul_cartesianRe {α₁ α₂ : ℝ}
    (hα₁₀ : 0 ≤ α₁) (hα₁ : α₁ < Real.pi / 2) (hα₂₀ : 0 ≤ α₂) (hα₂ : α₂ < Real.pi / 2)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {X Y : Matrix n n ℂ}
    (hX : (z • X).IsSectorialIn α₁) (hY : (w • Y).IsSectorialIn α₂) :
    (X ⊙ Y).numericalRadius ≤
      (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
        ((z • X).cartesianRe ⊙ (w • Y).cartesianRe).numericalRadius := by
  have hcos₁ : 0 < Real.cos α₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁⟩
  have hcos₂ : 0 < Real.cos α₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₂⟩
  have hsec_pos : 0 ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ := by positivity
  have hzw : ‖z * w‖ = 1 := by rw [norm_mul, hz, hw, mul_one]
  have hpsd := IsSectorialIn.posSemidef_fromBlocks_hadamard_sec hα₁₀ hα₁ hα₂₀ hα₂ hX hY
  rw [← conjTranspose_smul] at hpsd
  have hnorm_le := l2_opNorm_le_of_posSemidef_fromBlocks hpsd
  rw [l2_opNorm_complex_smul_of_norm_eq_one hzw, l2_opNorm_real_smul,
    abs_of_nonneg hsec_pos] at hnorm_le
  have hherm : ((z • X).cartesianRe ⊙ (w • Y).cartesianRe).IsHermitian :=
    (isHermitian_cartesianRe _).hadamard (isHermitian_cartesianRe _)
  calc (X ⊙ Y).numericalRadius
      ≤ ‖X ⊙ Y‖ := (X ⊙ Y).numericalRadius_le_l2_opNorm
    _ ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ * ‖(z • X).cartesianRe ⊙ (w • Y).cartesianRe‖ :=
        hnorm_le
    _ = (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
          ((z • X).cartesianRe ⊙ (w • Y).cartesianRe).numericalRadius := by
        rw [hherm.numericalRadius_eq_l2_opNorm]

end BlockHadamard

/-! ### Pairwise Secant Hadamard Inequalities and Specializations -/

section PairwiseSecant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Secant Hadamard numerical-radius bound for rotationally sectorial matrices: if
`0 ≤ α₁, α₂ < Real.pi / 2`, `X.IsRotSectorial α₁`, and `Y.IsRotSectorial α₂`, then
`(X ⊙ Y).numericalRadius ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ * X.numericalRadius *
Y.numericalRadius`. -/
theorem IsRotSectorial.numericalRadius_hadamard_le_sec_mul {α₁ α₂ : ℝ}
    (hα₁₀ : 0 ≤ α₁) (hα₁ : α₁ < Real.pi / 2) (hα₂₀ : 0 ≤ α₂) (hα₂ : α₂ < Real.pi / 2)
    {X Y : Matrix n n ℂ} (hX : X.IsRotSectorial α₁) (hY : Y.IsRotSectorial α₂) :
    (X ⊙ Y).numericalRadius ≤
      (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ * X.numericalRadius * Y.numericalRadius := by
  obtain ⟨z, hz, hXz⟩ := (isRotSectorial_iff).mp hX
  obtain ⟨w, hw, hYw⟩ := (isRotSectorial_iff).mp hY
  have hcos₁ : 0 < Real.cos α₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁⟩
  have hcos₂ : 0 < Real.cos α₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₂⟩
  have hsec_nn : 0 ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ := by positivity
  have hherm : (z • X).cartesianRe.IsHermitian := isHermitian_cartesianRe _
  have : IsStarNormal (z • X).cartesianRe :=
    ⟨by rw [commute_iff_eq, star_eq_conjTranspose, hherm.eq]⟩
  have hReX : (z • X).cartesianRe.numericalRadius ≤ X.numericalRadius :=
    (numericalRadius_cartesianRe_le (z • X)).trans_eq (by rw [numericalRadius_smul, hz, one_mul])
  have hReY : (w • Y).cartesianRe.numericalRadius ≤ Y.numericalRadius :=
    (numericalRadius_cartesianRe_le (w • Y)).trans_eq (by rw [numericalRadius_smul, hw, one_mul])
  calc (X ⊙ Y).numericalRadius
      ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
          ((z • X).cartesianRe ⊙ (w • Y).cartesianRe).numericalRadius :=
        IsSectorialIn.numericalRadius_hadamard_le_sec_mul_cartesianRe
          hα₁₀ hα₁ hα₂₀ hα₂ hz hw hXz hYw
    _ ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
          ((z • X).cartesianRe.numericalRadius * (w • Y).cartesianRe.numericalRadius) :=
        mul_le_mul_of_nonneg_left
          (numericalRadius_hadamard_le_of_isStarNormal_left (z • X).cartesianRe (w • Y).cartesianRe)
          hsec_nn
    _ ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ * (X.numericalRadius * Y.numericalRadius) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hReX hReY (numericalRadius_nonneg _) X.numericalRadius_nonneg) hsec_nn
    _ = (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ * X.numericalRadius * Y.numericalRadius := by ring

/-- Equal-angle specialization of the secant Hadamard bound: for `0 ≤ α < Real.pi / 2` and
`X, Y` rotationally sectorial of half-angle `α`,
`(X ⊙ Y).numericalRadius ≤ (Real.cos α)⁻¹ ^ 2 * X.numericalRadius * Y.numericalRadius`. -/
theorem IsRotSectorial.numericalRadius_hadamard_le_sec_sq_mul {α : ℝ}
    (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2) {X Y : Matrix n n ℂ}
    (hX : X.IsRotSectorial α) (hY : Y.IsRotSectorial α) :
    (X ⊙ Y).numericalRadius ≤ (Real.cos α)⁻¹ ^ 2 * X.numericalRadius * Y.numericalRadius := by
  simpa only [sq] using IsRotSectorial.numericalRadius_hadamard_le_sec_mul hα₀ hα hα₀ hα hX hY

/-- Strict refinement of Ando–Okubo's factor `2` for `0 ≤ α < Real.pi / 4`: when `X` and `Y` are
rotationally sectorial of half-angle `α`, `(X ⊙ Y).numericalRadius ≤ (Real.cos α)⁻¹ ^ 2 *
X.numericalRadius * Y.numericalRadius` with `(Real.cos α)⁻¹ ^ 2 < 2`. -/
theorem IsRotSectorial.numericalRadius_hadamard_le_sec_sq_and_lt_two_of_lt_pi_div_four {α : ℝ}
    (hα₀ : 0 ≤ α) (hα : α < Real.pi / 4) {X Y : Matrix n n ℂ}
    (hX : X.IsRotSectorial α) (hY : Y.IsRotSectorial α) :
    (X ⊙ Y).numericalRadius ≤ (Real.cos α)⁻¹ ^ 2 * X.numericalRadius * Y.numericalRadius ∧
      (Real.cos α)⁻¹ ^ 2 < 2 := by
  refine ⟨IsRotSectorial.numericalRadius_hadamard_le_sec_sq_mul
    hα₀ (by linarith [Real.pi_pos]) hX hY, ?_⟩
  have hcos_lt : Real.cos (Real.pi / 4) < Real.cos α :=
    Real.strictAntiOn_cos ⟨hα₀, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; positivity
  have hinv_lt : (Real.cos α)⁻¹ < (Real.cos (Real.pi / 4))⁻¹ :=
    inv_strictAnti₀ hcos_pos hcos_lt
  have hsq_lt : (Real.cos α)⁻¹ ^ 2 < (Real.cos (Real.pi / 4))⁻¹ ^ 2 :=
    pow_lt_pow_left₀ hinv_lt (inv_pos.mpr (hcos_pos.trans hcos_lt)).le two_ne_zero
  have hpi4 : (Real.cos (Real.pi / 4))⁻¹ ^ 2 = 2 := by
    rw [Real.cos_pi_div_four, inv_div, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  exact hsq_lt.trans_eq hpi4

/-- Accretive-dissipative specialization of the secant Hadamard bound (`α = Real.pi / 4`):
if `X` and `Y` are accretive-dissipative, then
`(X ⊙ Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius`. -/
theorem IsAccretiveDissipative.numericalRadius_hadamard_le_two_mul {X Y : Matrix n n ℂ}
    (hX : X.IsAccretiveDissipative) (hY : Y.IsAccretiveDissipative) :
    (X ⊙ Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius := by
  have hle := IsRotSectorial.numericalRadius_hadamard_le_sec_sq_mul
    (by positivity) (by linarith [Real.pi_pos])
    hX.isRotSectorial_pi_div_four hY.isRotSectorial_pi_div_four
  have hpi4 : (Real.cos (Real.pi / 4))⁻¹ ^ 2 = 2 := by
    rw [Real.cos_pi_div_four, inv_div, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  rwa [hpi4] at hle

/-- Arlinskii–Popov Hadamard bound for strictly accretive matrices: if `X.cartesianRe.PosDef` and
`Y.cartesianRe.PosDef`, then `(X ⊙ Y).numericalRadius ≤ (1 + a ^ 2) * X.numericalRadius *
Y.numericalRadius` where `a = max (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius
(Y.cartesianRe⁻¹ * Y.cartesianIm).matSpectralRadius`. -/
theorem PosDef.numericalRadius_hadamard_le_one_add_max_sq {X Y : Matrix n n ℂ}
    (hX : X.cartesianRe.PosDef) (hY : Y.cartesianRe.PosDef) :
    (X ⊙ Y).numericalRadius ≤
      (1 + (max (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius
        (Y.cartesianRe⁻¹ * Y.cartesianIm).matSpectralRadius) ^ 2) *
        X.numericalRadius * Y.numericalRadius := by
  have hIcoX := X.accretiveSectorialAngle_mem_Ico
  have hIcoY := Y.accretiveSectorialAngle_mem_Ico
  have hle := IsRotSectorial.numericalRadius_hadamard_le_sec_mul
    hIcoX.1 hIcoX.2 hIcoY.1 hIcoY.2
    hX.isRotSectorial_accretiveSectorialAngle hY.isRotSectorial_accretiveSectorialAngle
  rw [cos_inv_accretiveSectorialAngle, cos_inv_accretiveSectorialAngle] at hle
  have ha := sqrt_one_add_sq_mul_le_one_add_max_sq
    (matSpectralRadius_nonneg (X.cartesianRe⁻¹ * X.cartesianIm))
    (matSpectralRadius_nonneg (Y.cartesianRe⁻¹ * Y.cartesianIm))
  exact hle.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha X.numericalRadius_nonneg) Y.numericalRadius_nonneg)

/-- Arlinskii–Popov Hadamard bound for strictly dissipative matrices (`X.IsStrictlyDissipativeIm`
and `Y.IsStrictlyDissipativeIm`): `(X ⊙ Y).numericalRadius ≤ (1 + a ^ 2) * X.numericalRadius *
Y.numericalRadius` where `a = max (X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius
(Y.cartesianIm⁻¹ * Y.cartesianRe).matSpectralRadius`. -/
theorem IsStrictlyDissipativeIm.numericalRadius_hadamard_le_one_add_max_sq {X Y : Matrix n n ℂ}
    (hX : X.IsStrictlyDissipativeIm) (hY : Y.IsStrictlyDissipativeIm) :
    (X ⊙ Y).numericalRadius ≤
      (1 + (max (X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius
        (Y.cartesianIm⁻¹ * Y.cartesianRe).matSpectralRadius) ^ 2) *
        X.numericalRadius * Y.numericalRadius := by
  have hIcoX := X.dissipativeSectorialAngle_mem_Ico
  have hIcoY := Y.dissipativeSectorialAngle_mem_Ico
  have hle := IsRotSectorial.numericalRadius_hadamard_le_sec_mul
    hIcoX.1 hIcoX.2 hIcoY.1 hIcoY.2
    hX.isRotSectorial_dissipativeSectorialAngle hY.isRotSectorial_dissipativeSectorialAngle
  rw [cos_inv_dissipativeSectorialAngle, cos_inv_dissipativeSectorialAngle] at hle
  have ha := sqrt_one_add_sq_mul_le_one_add_max_sq
    (matSpectralRadius_nonneg (X.cartesianIm⁻¹ * X.cartesianRe))
    (matSpectralRadius_nonneg (Y.cartesianIm⁻¹ * Y.cartesianRe))
  exact hle.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha X.numericalRadius_nonneg) Y.numericalRadius_nonneg)

/-- Joint intended-domain witness on `Fin 2` for Hadamard products: there exist non-commuting
accretive-dissipative `2 × 2` matrices `X` and `Y` satisfying `0 < (X ⊙ Y).numericalRadius` and
`(X ⊙ Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius`. -/
theorem exists_noncommuting_isAccretiveDissipative_hadamard_fin_two :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      X.IsAccretiveDissipative ∧ Y.IsAccretiveDissipative ∧ X * Y ≠ Y * X ∧
        0 < (X ⊙ Y).numericalRadius ∧
        (X ⊙ Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1 + Complex.I, 0], ![0, 2 + Complex.I]]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2 + 2 * Complex.I, 1], ![1, 2 + 2 * Complex.I]]
  have hXRe_eq : X.cartesianRe = Matrix.diagonal ![1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [X] <;> norm_num
  have hXIm_eq : X.cartesianIm = Matrix.diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [X] <;> norm_num
  have hX_ad : X.IsAccretiveDissipative := by
    rw [isAccretiveDissipative_iff]
    refine ⟨?_, ?_⟩
    · rw [hXRe_eq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> simp
    · rw [hXIm_eq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hYRe_eq : Y.cartesianRe = Matrix.of ![![2, 1], ![1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Y] <;> norm_num
  have hYIm_eq : Y.cartesianIm = Matrix.diagonal ![2, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Y] <;> norm_num
  have hYRe_pd : Y.cartesianRe.PosDef := by
    rw [hYRe_eq, posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v hv ↦ ?_⟩
    have hsum : (star v ⬝ᵥ Matrix.of ![![2, 1], ![1, (2 : ℂ)]] *ᵥ v) =
        ((‖v 0 + v 1‖ ^ 2 + ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
      apply Complex.ext <;> simp <;> ring
    rw [hsum, Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    rcases Function.ne_iff.mp hv with ⟨i, hi⟩
    fin_cases i
    · have h0 : 0 < ‖v 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
      nlinarith [sq_nonneg ‖v 0 + v 1‖, sq_nonneg ‖v 1‖]
    · have h1 : 0 < ‖v 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
      nlinarith [sq_nonneg ‖v 0 + v 1‖, sq_nonneg ‖v 0‖]
  have hY_ad : Y.IsAccretiveDissipative := by
    rw [isAccretiveDissipative_iff]
    refine ⟨hYRe_pd, ?_⟩
    rw [hYIm_eq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hnc : X * Y ≠ Y * X := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp only [X, Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h01
    have hre := congrArg Complex.re h01
    norm_num at hre
  have hpos : 0 < (X ⊙ Y).numericalRadius := by
    have h00 : (X ⊙ Y) 0 0 = 4 * Complex.I := by
      simp only [X, Y, Matrix.hadamard_apply, Matrix.of_apply, Matrix.cons_val_zero]
      ring_nf
      simp [Complex.I_sq]
    have hdiag := (X ⊙ Y).norm_diag_le_numericalRadius 0
    rw [h00, norm_mul, Complex.norm_I, mul_one, show ‖(4 : ℂ)‖ = 4 by norm_num] at hdiag
    linarith
  exact ⟨X, Y, hX_ad, hY_ad, hnc, hpos,
    IsAccretiveDissipative.numericalRadius_hadamard_le_two_mul hX_ad hY_ad⟩

end PairwiseSecant

/-! ### Multi-Factor (`m`-Fold) Hadamard Product Bounds -/

section MultiFactorSecant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- $m$-fold secant Hadamard numerical-radius bound: for `m ≥ 1` (`[NeZero m]`), angles
`α : Fin m → ℝ` in `[0, Real.pi / 2)`, and rotationally sectorial matrices
`(X j).IsRotSectorial (α j)`,
`(hadamardFinProd X).numericalRadius ≤ ∏ j : Fin m, (Real.cos (α j))⁻¹ * (X j).numericalRadius`.
-/
theorem numericalRadius_hadamardFinProd_le_prod_sec_mul {m : ℕ} [NeZero m] {α : Fin m → ℝ}
    (hα₀ : ∀ j, 0 ≤ α j) (hα : ∀ j, α j < Real.pi / 2) {X : Fin m → Matrix n n ℂ}
    (hX : ∀ j, (X j).IsRotSectorial (α j)) :
    (hadamardFinProd X).numericalRadius ≤
      ∏ j : Fin m, (Real.cos (α j))⁻¹ * (X j).numericalRadius := by
  classical
  obtain ⟨d, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  subst hm
  let z : Fin (d + 1) → ℂ := fun j ↦ (isRotSectorial_iff.mp (hX j)).choose
  have hz : ∀ j, ‖z j‖ = 1 := fun j ↦ ((isRotSectorial_iff.mp (hX j)).choose_spec).1
  have hXz : ∀ j, (z j • X j).IsSectorialIn (α j) :=
    fun j ↦ ((isRotSectorial_iff.mp (hX j)).choose_spec).2
  have hcos_pos (j : Fin (d + 1)) : 0 < Real.cos (α j) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα₀ j], hα j⟩
  have hM_psd (j : Fin (d + 1)) :
      (Matrix.fromBlocks (((Real.cos (α j))⁻¹ : ℝ) • (z j • X j).cartesianRe) (z j • X j)
        (z j • X j)ᴴ (((Real.cos (α j))⁻¹ : ℝ) • (z j • X j).cartesianRe)).PosSemidef :=
    (hXz j).posSemidef_fromBlocks_sec (hα₀ j) (hα j)
  have hprod_psd := posSemidef_hadamardFinProd hM_psd
  rw [hadamardFinProd_fromBlocks, hadamardFinProd_real_smul, ← conjTranspose_hadamardFinProd,
    hadamardFinProd_smul] at hprod_psd
  have hnorm_le := l2_opNorm_le_of_posSemidef_fromBlocks hprod_psd
  have hprod_z : ‖∏ j : Fin (d + 1), z j‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun j _ ↦ hz j
  have hprod_sec_nn : 0 ≤ ∏ j : Fin (d + 1), (Real.cos (α j))⁻¹ :=
    Finset.prod_nonneg fun j _ ↦ (inv_pos.mpr (hcos_pos j)).le
  rw [l2_opNorm_complex_smul_of_norm_eq_one hprod_z, l2_opNorm_real_smul,
    abs_of_nonneg hprod_sec_nn] at hnorm_le
  have hherm : (hadamardFinProd fun j : Fin (d + 1) ↦ (z j • X j).cartesianRe).IsHermitian :=
    isHermitian_hadamardFinProd fun j ↦ isHermitian_cartesianRe _
  have hre_le : (hadamardFinProd fun j : Fin (d + 1) ↦ (z j • X j).cartesianRe).numericalRadius ≤
      ∏ j : Fin (d + 1), (X j).numericalRadius := by
    refine (numericalRadius_hadamardFinProd_le_of_isHermitian (Nat.succ_pos d) fun j ↦
      isHermitian_cartesianRe _).trans (Finset.prod_le_prod₀ (fun j _ ↦ numericalRadius_nonneg _)
      fun j _ ↦ (numericalRadius_cartesianRe_le _).trans_eq ?_)
    rw [numericalRadius_smul, hz j, one_mul]
  calc (hadamardFinProd X).numericalRadius
      ≤ ‖hadamardFinProd X‖ := (hadamardFinProd X).numericalRadius_le_l2_opNorm
    _ ≤ (∏ j : Fin (d + 1), (Real.cos (α j))⁻¹) *
          ‖hadamardFinProd fun j : Fin (d + 1) ↦ (z j • X j).cartesianRe‖ := hnorm_le
    _ = (∏ j : Fin (d + 1), (Real.cos (α j))⁻¹) *
          (hadamardFinProd fun j : Fin (d + 1) ↦ (z j • X j).cartesianRe).numericalRadius := by
        rw [hherm.numericalRadius_eq_l2_opNorm]
    _ ≤ (∏ j : Fin (d + 1), (Real.cos (α j))⁻¹) * ∏ j : Fin (d + 1), (X j).numericalRadius :=
        mul_le_mul_of_nonneg_left hre_le hprod_sec_nn
    _ = ∏ j : Fin (d + 1), (Real.cos (α j))⁻¹ * (X j).numericalRadius :=
        Finset.prod_mul_distrib.symm

/-- $m$-fold accretive-dissipative Hadamard numerical-radius bound: for `m ≥ 1` (`[NeZero m]`),
if every `X j` is accretive-dissipative, then
`(hadamardFinProd X).numericalRadius ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * ∏ j, (X j).numericalRadius`. -/
theorem numericalRadius_hadamardFinProd_le_two_rpow_of_isAccretiveDissipative
    {m : ℕ} [NeZero m] {X : Fin m → Matrix n n ℂ} (hX : ∀ j, (X j).IsAccretiveDissipative) :
    (hadamardFinProd X).numericalRadius ≤
      (2 : ℝ) ^ ((m : ℝ) / 2) * ∏ j : Fin m, (X j).numericalRadius := by
  have hle := numericalRadius_hadamardFinProd_le_prod_sec_mul (α := fun _ ↦ Real.pi / 4)
    (fun _ ↦ by positivity) (fun _ ↦ by linarith [Real.pi_pos])
    fun j ↦ (hX j).isRotSectorial_pi_div_four
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at hle
  have hpi4 : (Real.cos (Real.pi / 4))⁻¹ = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.cos_pi_div_four, inv_div, ← Real.sqrt_eq_rpow]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hpow : ((Real.cos (Real.pi / 4))⁻¹) ^ m = (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [hpi4, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    ring_nf
  rwa [hpow] at hle

/-- $m$-fold Arlinskii–Popov Hadamard bound for strictly accretive matrices (`m ≥ 1`, `[NeZero m]`):
`(hadamardFinProd X).numericalRadius ≤ (1 + a ^ 2) ^ ((m : ℝ) / 2) * ∏ j, (X j).numericalRadius`
where `a = Finset.univ.sup' Finset.univ_nonempty fun j ↦ ((X j).cartesianRe⁻¹ *
(X j).cartesianIm).matSpectralRadius`. -/
theorem numericalRadius_hadamardFinProd_le_one_add_sup'_sq_rpow_of_posDef_cartesianRe
    {m : ℕ} [NeZero m] {X : Fin m → Matrix n n ℂ} (hX : ∀ j, (X j).cartesianRe.PosDef) :
    (hadamardFinProd X).numericalRadius ≤
      (1 + (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        ((X j).cartesianRe⁻¹ * (X j).cartesianIm).matSpectralRadius) ^ 2) ^ ((m : ℝ) / 2) *
        ∏ j : Fin m, (X j).numericalRadius := by
  let a : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦
    ((X j).cartesianRe⁻¹ * (X j).cartesianIm).matSpectralRadius
  have ha_nn : 0 ≤ a :=
    (matSpectralRadius_nonneg _).trans (Finset.le_sup' (fun j : Fin m ↦
      ((X j).cartesianRe⁻¹ * (X j).cartesianIm).matSpectralRadius) (Finset.mem_univ 0))
  have hle := numericalRadius_hadamardFinProd_le_prod_sec_mul
    (fun j ↦ ((X j).accretiveSectorialAngle_mem_Ico).1)
    (fun j ↦ ((X j).accretiveSectorialAngle_mem_Ico).2)
    fun j ↦ (hX j).isRotSectorial_accretiveSectorialAngle
  rw [Finset.prod_mul_distrib] at hle
  have hsec_le : ∏ j : Fin m, (Real.cos (X j).accretiveSectorialAngle)⁻¹ ≤
      (1 + a ^ 2) ^ ((m : ℝ) / 2) := by
    have hterm (j : Fin m) :
        (Real.cos (X j).accretiveSectorialAngle)⁻¹ ≤ Real.sqrt (1 + a ^ 2) := by
      rw [cos_inv_accretiveSectorialAngle]
      refine Real.sqrt_le_sqrt
        (add_le_add le_rfl (pow_le_pow_left₀ (matSpectralRadius_nonneg _) ?_ 2))
      exact Finset.le_sup' (fun k : Fin m ↦
        ((X k).cartesianRe⁻¹ * (X k).cartesianIm).matSpectralRadius) (Finset.mem_univ j)
    calc ∏ j : Fin m, (Real.cos (X j).accretiveSectorialAngle)⁻¹
        ≤ ∏ _j : Fin m, Real.sqrt (1 + a ^ 2) :=
          Finset.prod_le_prod₀ (fun j _ ↦ by
            rw [cos_inv_accretiveSectorialAngle]; exact Real.sqrt_nonneg _) fun j _ ↦ hterm j
      _ = (Real.sqrt (1 + a ^ 2)) ^ m := by rw [Finset.prod_const, Finset.card_fin]
      _ = (1 + a ^ 2) ^ ((m : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          ring_nf
  exact hle.trans (mul_le_mul_of_nonneg_right hsec_le
    (Finset.prod_nonneg fun j _ ↦ (X j).numericalRadius_nonneg))

/-- $m$-fold Arlinskii–Popov Hadamard bound for strictly dissipative matrices (`m ≥ 1`,
`[NeZero m]`): `(hadamardFinProd X).numericalRadius ≤ (1 + a ^ 2) ^ ((m : ℝ) / 2) *
∏ j, (X j).numericalRadius` where `a = Finset.univ.sup' Finset.univ_nonempty fun j ↦
((X j).cartesianIm⁻¹ * (X j).cartesianRe).matSpectralRadius`. -/
theorem numericalRadius_hadamardFinProd_le_one_add_sup'_sq_rpow_of_isStrictlyDissipativeIm
    {m : ℕ} [NeZero m] {X : Fin m → Matrix n n ℂ} (hX : ∀ j, (X j).IsStrictlyDissipativeIm) :
    (hadamardFinProd X).numericalRadius ≤
      (1 + (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        ((X j).cartesianIm⁻¹ * (X j).cartesianRe).matSpectralRadius) ^ 2) ^ ((m : ℝ) / 2) *
        ∏ j : Fin m, (X j).numericalRadius := by
  let a : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦
    ((X j).cartesianIm⁻¹ * (X j).cartesianRe).matSpectralRadius
  have ha_nn : 0 ≤ a :=
    (matSpectralRadius_nonneg _).trans (Finset.le_sup' (fun j : Fin m ↦
      ((X j).cartesianIm⁻¹ * (X j).cartesianRe).matSpectralRadius) (Finset.mem_univ 0))
  have hle := numericalRadius_hadamardFinProd_le_prod_sec_mul
    (fun j ↦ ((X j).dissipativeSectorialAngle_mem_Ico).1)
    (fun j ↦ ((X j).dissipativeSectorialAngle_mem_Ico).2)
    fun j ↦ (hX j).isRotSectorial_dissipativeSectorialAngle
  rw [Finset.prod_mul_distrib] at hle
  have hsec_le : ∏ j : Fin m, (Real.cos (X j).dissipativeSectorialAngle)⁻¹ ≤
      (1 + a ^ 2) ^ ((m : ℝ) / 2) := by
    have hterm (j : Fin m) :
        (Real.cos (X j).dissipativeSectorialAngle)⁻¹ ≤ Real.sqrt (1 + a ^ 2) := by
      rw [cos_inv_dissipativeSectorialAngle]
      refine Real.sqrt_le_sqrt
        (add_le_add le_rfl (pow_le_pow_left₀ (matSpectralRadius_nonneg _) ?_ 2))
      exact Finset.le_sup' (fun k : Fin m ↦
        ((X k).cartesianIm⁻¹ * (X k).cartesianRe).matSpectralRadius) (Finset.mem_univ j)
    calc ∏ j : Fin m, (Real.cos (X j).dissipativeSectorialAngle)⁻¹
        ≤ ∏ _j : Fin m, Real.sqrt (1 + a ^ 2) :=
          Finset.prod_le_prod₀ (fun j _ ↦ by
            rw [cos_inv_dissipativeSectorialAngle]; exact Real.sqrt_nonneg _) fun j _ ↦ hterm j
      _ = (Real.sqrt (1 + a ^ 2)) ^ m := by rw [Finset.prod_const, Finset.card_fin]
      _ = (1 + a ^ 2) ^ ((m : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          ring_nf
  exact hle.trans (mul_le_mul_of_nonneg_right hsec_le
    (Finset.prod_nonneg fun j _ ↦ (X j).numericalRadius_nonneg))

end MultiFactorSecant

end Papers.arxiv_2207_08721

end
