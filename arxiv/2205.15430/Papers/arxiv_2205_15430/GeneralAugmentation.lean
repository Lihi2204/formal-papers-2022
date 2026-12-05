module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley and Chen Greif, "Eigenvalue
   Bounds for Saddle-Point Systems with Singular Leading Blocks", arXiv:2205.15430 (v1),
   https://arxiv.org/abs/2205.15430. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2205_15430.SpectralDefs

import Mathlib.Topology.Order.IntermediateValue

/-!
# General Augmentation Eigenvalue Bounds for Saddle-Point Systems

Formalization of Section 2 (`\label{sec:bnd_general}`) of Susanne Bradley and Chen Greif,
*Eigenvalue Bounds for Saddle-Point Systems with Singular Leading Blocks* (`arXiv:2205.15430v1`):

1. **Rusten–Winther eigenvalue enclosure (`Matrix.rwNegLower`, `Matrix.rwNegUpper`,
   `Matrix.rwPosLower`, `Matrix.rwPosUpper`)**: two-interval spectral enclosure
   `spectrum ℝ (saddleBlockMatrix A B) ⊆ I⁻ ∪ I⁺` for any positive-semidefinite leading block `A`
   and full-row-rank constraint block `B`, together with interval nonemptiness inequalities and
   simplification of the lower endpoints `-‖B‖` and `0` when `A` is singular.
2. **Motivating singular-block example (`Matrix.motivatingA`, `Matrix.motivatingB`,
   `Matrix.motivatingK`, `Matrix.motivatingCubic`)**: rank-1 singular `2 × 2` leading block and
   unit-norm `1 × 2` constraint block with `b₁ ^ 2 + b₂ ^ 2 = 1` and `b₁, b₂ > 0`, exact cubic
   spectral characterization, existence and uniqueness of the negative eigenvalue and the two
   positive eigenvalues (`lam₀ < 0 < 1 - b₁ < lam₁ < b₂ ^ 2 < 1 < lam₂`), and convergence limits of
   the smaller positive eigenvalue `Matrix.motivatingMinPosEig` to `0` as `b₂ → 0⁺` and to `1` as
   `b₂ → 1⁻`.
3. **Augmented inverse difference identity**: algebraic identity
   `(saddleBlockMatrix A B)⁻¹ = (augSaddleBlockMatrix A B W)⁻¹ + fromBlocks 0 0 0 W` whenever both
   saddle-point matrices are invertible.
4. **General augmentation lower bound on positive eigenvalues**: block Schur-complement
   factorization of `(saddleBlockMatrix A B)⁻¹`, quadratic-form domination
   `z ⬝ᵥ (saddleBlockMatrix A B)⁻¹ *ᵥ z ≤ z ⬝ᵥ fromBlocks A_W⁻¹ 0 0 W *ᵥ z`, and the resulting
   lower bound `min (μ_min(A_W)) (μ_max(W)⁻¹) ≤ lam` for positive eigenvalues of
   `saddleBlockMatrix A B`, in both the augmented-`PosDef` form (for singular `A`), the general
   `PosSemidef` form (`W ≠ 0`), and the scalar specialization `W = γ • 1` (`0 < γ`).

## Main declarations

- Rusten–Winther enclosure: `Matrix.rwNegLower`, `Matrix.rwNegLower_def`, `Matrix.rwNegUpper`,
  `Matrix.rwNegUpper_def`, `Matrix.rwPosLower`, `Matrix.rwPosLower_def`, `Matrix.rwPosUpper`,
  `Matrix.rwPosUpper_def`, `Matrix.rwNegLower_le_rwNegUpper`, `Matrix.rwPosLower_le_rwPosUpper`,
  `Matrix.PosSemidef.mem_spectrum_saddleBlockMatrix_neg_Icc`,
  `Matrix.PosSemidef.mem_spectrum_saddleBlockMatrix_nonneg_Icc`,
  `Matrix.PosSemidef.mem_spectrum_saddleBlockMatrix_union`,
  `Matrix.PosSemidef.minEigenvalue_eq_zero_of_not_isUnit`,
  `Matrix.PosSemidef.rwNegLower_eq_neg_l2OpNorm_of_not_isUnit`,
  `Matrix.PosSemidef.rwPosLower_eq_zero_of_not_isUnit`.
- Motivating example: `Matrix.motivatingA`, `Matrix.motivatingA_def`,
  `Matrix.motivatingA_eq_diagonal`, `Matrix.motivatingA_apply`, `Matrix.motivatingB`,
  `Matrix.motivatingB_def`, `Matrix.motivatingB_apply`, `Matrix.motivatingK`,
  `Matrix.motivatingK_def`, `Matrix.motivatingK_apply`, `Matrix.motivatingCubic`,
  `Matrix.motivatingCubic_def`,
  `Matrix.posSemidef_motivatingA`, `Matrix.not_isUnit_motivatingA`, `Matrix.rank_motivatingA`,
  `Matrix.minEigenvalue_motivatingA`, `Matrix.maxEigenvalue_motivatingA`,
  `Matrix.minPosEigenvalue_motivatingA`, `Matrix.hasFullRowRank_motivatingB`,
  `Matrix.l2OpNorm_motivatingB`, `Matrix.transpose_minSingularValue_motivatingB`,
  `Matrix.isUnit_motivatingK`, `Matrix.mem_spectrum_motivatingK_iff`,
  `Matrix.exists_roots_motivatingK`, `Matrix.existsUnique_mem_spectrum_motivatingK_Ioo`,
  `Matrix.existsUnique_mem_spectrum_motivatingK_neg`,
  `Matrix.existsUnique_mem_spectrum_motivatingK_Ioi_one`, `Matrix.card_neg_spectrum_motivatingK`,
  `Matrix.card_pos_spectrum_motivatingK`, `Matrix.motivatingMinPosEig`,
  `Matrix.motivatingMinPosEig_def`, `Matrix.motivatingMinPosEig_bounds`,
  `Matrix.motivatingMinPosEig_mem_spectrum`, `Matrix.tendsto_motivatingMinPosEig_nhdsGT_zero`,
  `Matrix.tendsto_motivatingMinPosEig_nhdsLT_one`.
- Augmented inverse identity: `Matrix.inv_saddleBlockMatrix_eq_inv_augSaddleBlockMatrix_add`.
- Augmentation lower bound: `Matrix.inv_saddleBlockMatrix_eq_schur_blocks`,
  `Matrix.inv_saddleBlockMatrix_eq_schur_sub`, `Matrix.dotProduct_inv_saddleBlockMatrix_le`,
  `Matrix.PosSemidef.add_transpose_mul_mul`, `Matrix.PosSemidef.posDef_add_smul_transpose_mul`,
  `Matrix.PosSemidef.pos_eigenvalue_ge_min_of_aug_posDef`,
  `Matrix.PosSemidef.pos_eigenvalue_ge_min_of_posSemidef_aug`,
  `Matrix.PosSemidef.pos_eigenvalue_ge_min_smul_one`.

## Source correspondence

Corresponds to `eig22-arxiv.tex` (`arXiv:2205.15430v1`), Section 2
(`\label{sec:bnd_general}`, lines 113–212):
- `\label{lem:rw}`: `Matrix.rwNegLower`, `Matrix.rwNegUpper`, `Matrix.rwPosLower`,
  `Matrix.rwPosUpper`, `Matrix.rwNegLower_le_rwNegUpper`, `Matrix.rwPosLower_le_rwPosUpper`,
  `Matrix.PosSemidef.mem_spectrum_saddleBlockMatrix_neg_Icc`,
  `Matrix.PosSemidef.mem_spectrum_saddleBlockMatrix_nonneg_Icc`,
  `Matrix.PosSemidef.mem_spectrum_saddleBlockMatrix_union`,
  `Matrix.PosSemidef.rwNegLower_eq_neg_l2OpNorm_of_not_isUnit`,
  `Matrix.PosSemidef.rwPosLower_eq_zero_of_not_isUnit`.
- `\label{eq:example}`: `Matrix.motivatingA`, `Matrix.motivatingB`, `Matrix.motivatingK`,
  `Matrix.motivatingCubic`, `Matrix.mem_spectrum_motivatingK_iff`,
  `Matrix.exists_roots_motivatingK`, `Matrix.existsUnique_mem_spectrum_motivatingK_Ioo`,
  `Matrix.motivatingMinPosEig`, `Matrix.tendsto_motivatingMinPosEig_nhdsGT_zero`,
  `Matrix.tendsto_motivatingMinPosEig_nhdsLT_one`.
- `\label{lem:kw}`, `\label{eq:inv_diff}`:
  `Matrix.inv_saddleBlockMatrix_eq_inv_augSaddleBlockMatrix_add`.
- `\label{thm:Wbound}`, `\label{eqn:sKinv}`: `Matrix.inv_saddleBlockMatrix_eq_schur_blocks`,
  `Matrix.inv_saddleBlockMatrix_eq_schur_sub`, `Matrix.dotProduct_inv_saddleBlockMatrix_le`,
  `Matrix.PosSemidef.pos_eigenvalue_ge_min_of_aug_posDef`,
  `Matrix.PosSemidef.pos_eigenvalue_ge_min_of_posSemidef_aug`,
  `Matrix.PosSemidef.pos_eigenvalue_ge_min_smul_one`.
-/

public section

namespace Papers.arxiv_2205_15430

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

/-! ### 1. Rusten–Winther Eigenvalue Enclosure -/

section RustenWinther

/-- Lower endpoint of the negative Rusten–Winther spectral interval $I^-$:
$\frac{1}{2}(\mu_{\min}(A) - \sqrt{\mu_{\min}(A)^2 + 4 \|B\|^2})$. -/
noncomputable def rwNegLower {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHermitian) (B : Matrix m n ℝ) : ℝ :=
  (hA.minEigenvalue - Real.sqrt (hA.minEigenvalue ^ 2 + 4 * ‖B‖ ^ 2)) / 2

/-- Definitional unfolding of `Matrix.rwNegLower`. -/
theorem rwNegLower_def {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHermitian) (B : Matrix m n ℝ) :
    rwNegLower hA B =
      (hA.minEigenvalue - Real.sqrt (hA.minEigenvalue ^ 2 + 4 * ‖B‖ ^ 2)) / 2 := by
  rfl

/-- Upper endpoint of the negative Rusten–Winther spectral interval $I^-$:
$\frac{1}{2}(\mu_{\max}(A) - \sqrt{\mu_{\max}(A)^2 + 4 \sigma_{\min}(B)^2})$. -/
noncomputable def rwNegUpper {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} (hA : A.IsHermitian) (B : Matrix m n ℝ) :
    ℝ :=
  (hA.maxEigenvalue - Real.sqrt (hA.maxEigenvalue ^ 2 + 4 * Bᵀ.minSingularValue ^ 2)) / 2

/-- Definitional unfolding of `Matrix.rwNegUpper`. -/
theorem rwNegUpper_def {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} (hA : A.IsHermitian) (B : Matrix m n ℝ) :
    rwNegUpper hA B =
      (hA.maxEigenvalue - Real.sqrt (hA.maxEigenvalue ^ 2 + 4 * Bᵀ.minSingularValue ^ 2)) /
        2 := by
  rfl

/-- Lower endpoint of the positive Rusten–Winther spectral interval $I^+$: $\mu_{\min}(A)$. -/
noncomputable def rwPosLower {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : ℝ :=
  hA.minEigenvalue

/-- Definitional unfolding of `Matrix.rwPosLower`. -/
theorem rwPosLower_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    rwPosLower hA = hA.minEigenvalue := by
  rfl

/-- Upper endpoint of the positive Rusten–Winther spectral interval $I^+$:
$\frac{1}{2}(\mu_{\max}(A) + \sqrt{\mu_{\max}(A)^2 + 4 \|B\|^2})$. -/
noncomputable def rwPosUpper {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHermitian) (B : Matrix m n ℝ) : ℝ :=
  (hA.maxEigenvalue + Real.sqrt (hA.maxEigenvalue ^ 2 + 4 * ‖B‖ ^ 2)) / 2

/-- Definitional unfolding of `Matrix.rwPosUpper`. -/
theorem rwPosUpper_def {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHermitian) (B : Matrix m n ℝ) :
    rwPosUpper hA B =
      (hA.maxEigenvalue + Real.sqrt (hA.maxEigenvalue ^ 2 + 4 * ‖B‖ ^ 2)) / 2 := by
  rfl

/-- The negative Rusten–Winther interval $I^-$ is nonempty when `A` is positive semidefinite:
`rwNegLower hA.isHermitian B ≤ rwNegUpper hA.isHermitian B`. -/
theorem rwNegLower_le_rwNegUpper {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (B : Matrix m n ℝ) :
    rwNegLower hA.isHermitian B ≤ rwNegUpper hA.isHermitian B := by
  rw [rwNegLower_def, rwNegUpper_def]
  set μ₁ := hA.isHermitian.minEigenvalue
  set μ₂ := hA.isHermitian.maxEigenvalue
  set s₁ := Bᵀ.minSingularValue
  set s₂ := ‖B‖
  have hμ₁_nn : 0 ≤ μ₁ := hA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA
  have hμ_le : μ₁ ≤ μ₂ := hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hμ₂_nn : 0 ≤ μ₂ := hμ₁_nn.trans hμ_le
  have hs₁_nn : 0 ≤ s₁ := Bᵀ.minSingularValue_nonneg
  have hs_le : s₁ ≤ s₂ := by
    calc Bᵀ.minSingularValue ≤ ‖Bᵀ‖ := Bᵀ.minSingularValue_le_opNorm
      _ = ‖B‖ := l2OpNorm_transpose B
  have hstep1 : μ₁ - Real.sqrt (μ₁ ^ 2 + 4 * s₂ ^ 2) ≤ μ₁ - Real.sqrt (μ₁ ^ 2 + 4 * s₁ ^ 2) := by
    have hsq : μ₁ ^ 2 + 4 * s₁ ^ 2 ≤ μ₁ ^ 2 + 4 * s₂ ^ 2 := by nlinarith
    linarith [Real.sqrt_le_sqrt hsq]
  have hstep2 : μ₁ - Real.sqrt (μ₁ ^ 2 + 4 * s₁ ^ 2) ≤ μ₂ - Real.sqrt (μ₂ ^ 2 + 4 * s₁ ^ 2) := by
    set a := Real.sqrt (μ₁ ^ 2 + 4 * s₁ ^ 2)
    set b := Real.sqrt (μ₂ ^ 2 + 4 * s₁ ^ 2)
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
    have hμ₁_le_a : μ₁ ≤ a := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg s₁])
    have hμ₂_le_b : μ₂ ≤ b := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg s₁])
    have ha_sq : a ^ 2 = μ₁ ^ 2 + 4 * s₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = μ₂ ^ 2 + 4 * s₁ ^ 2 := Real.sq_sqrt (by positivity)
    by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      linarith
    · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha_nn hb_nn) (Ne.symm hab)
      have hmul : (b - a) * (a + b) ≤ (μ₂ - μ₁) * (a + b) := by
        calc (b - a) * (a + b) = b ^ 2 - a ^ 2 := by ring
          _ = (μ₂ - μ₁) * (μ₁ + μ₂) := by rw [hb_sq, ha_sq]; ring
          _ ≤ (μ₂ - μ₁) * (a + b) :=
              mul_le_mul_of_nonneg_left (add_le_add hμ₁_le_a hμ₂_le_b) (sub_nonneg.mpr hμ_le)
      linarith [(le_of_mul_le_mul_right hmul hab_pos)]
  linarith

/-- The positive Rusten–Winther interval $I^+$ is nonempty when `A` is positive semidefinite:
`rwPosLower hA.isHermitian ≤ rwPosUpper hA.isHermitian B`. -/
theorem rwPosLower_le_rwPosUpper {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] {A : Matrix n n ℝ} (hA : A.PosSemidef) (B : Matrix m n ℝ) :
    rwPosLower hA.isHermitian ≤ rwPosUpper hA.isHermitian B := by
  rw [rwPosLower_def, rwPosUpper_def]
  have hμ_le := hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hsqrt : hA.isHermitian.maxEigenvalue ≤
      Real.sqrt (hA.isHermitian.maxEigenvalue ^ 2 + 4 * ‖B‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖B‖])
  linarith

private lemma dotProduct_self_nn {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dotProduct_self_nn v)
    (Ne.symm fun h ↦ hv (dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using h)))

private lemma maxEigenvalue_congr {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A₁ A₂ : Matrix m m ℝ} (h : A₁ = A₂) (h₁ : A₁.IsHermitian) (h₂ : A₂.IsHermitian) :
    h₁.maxEigenvalue = h₂.maxEigenvalue := by
  subst h; rfl

private lemma dotProduct_sumElim {n m : Type*} [Fintype n] [Fintype m]
    (x₁ x₂ : n → ℝ) (y₁ y₂ : m → ℝ) :
    Sum.elim x₁ y₁ ⬝ᵥ Sum.elim x₂ y₂ = x₁ ⬝ᵥ x₂ + y₁ ⬝ᵥ y₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma saddleBlockMatrix_eigenvector_decomp {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} (hB : B.HasFullRowRank) {lam : ℝ}
    {z : n ⊕ m → ℝ} (hz_ne : z ≠ 0) (hz_eig : saddleBlockMatrix A B *ᵥ z = lam • z) :
    let x : n → ℝ := z ∘ Sum.inl
    let y : m → ℝ := z ∘ Sum.inr
    x ≠ 0 ∧ A *ᵥ x + Bᵀ *ᵥ y = lam • x ∧ B *ᵥ x = lam • y ∧
      x ⬝ᵥ (A *ᵥ x) + lam * (y ⬝ᵥ y) = lam * (x ⬝ᵥ x) := by
  let x : n → ℝ := z ∘ Sum.inl
  let y : m → ℝ := z ∘ Sum.inr
  have hz_eq : Sum.elim x y = z := Sum.elim_comp_inl_inr z
  rw [← hz_eq, saddleBlockMatrix_mulVec_sumElim] at hz_eig
  have h1 : A *ᵥ x + Bᵀ *ᵥ y = lam • x := by
    ext i
    exact congrFun hz_eig (Sum.inl i)
  have h2 : B *ᵥ x = lam • y := by
    ext j
    exact congrFun hz_eig (Sum.inr j)
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, mulVec_zero, zero_add, smul_zero] at h1
    have hy0 : y = 0 := hB.transpose_mulVec_eq_zero_iff.mp h1
    apply hz_ne
    rw [← hz_eq, hx0, hy0]
    ext (_ | _) <;> rfl
  have hquad : x ⬝ᵥ (A *ᵥ x) + lam * (y ⬝ᵥ y) = lam * (x ⬝ᵥ x) := by
    have hdot := congrArg (x ⬝ᵥ ·) h1
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_mulVec x Bᵀ y, vecMul_transpose,
      h2, smul_dotProduct, smul_eq_mul] at hdot
    exact hdot
  exact ⟨hx_ne, h1, h2, hquad⟩

private lemma maxEigenvalue_sub_smul_one_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (lam : ℝ)
    (hM : (A - lam • (1 : Matrix n n ℝ)).IsHermitian) :
    hM.maxEigenvalue ≤ hA.maxEigenvalue - lam := by
  obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hmem : hM.maxEigenvalue ∈ spectrum ℝ (A - lam • (1 : Matrix n n ℝ)) := by
    rw [← hi]
    exact hM.eigenvalues_mem_spectrum_real i
  obtain ⟨v, hv_ne, hv_eig⟩ :=
    (IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul hM).mp hmem
  have hv_A : A *ᵥ v = (hM.maxEigenvalue + lam) • v := by
    rw [sub_mulVec, smul_mulVec, one_mulVec] at hv_eig
    rw [add_smul, ← hv_eig, sub_add_cancel]
  have hmemA : hM.maxEigenvalue + lam ∈ spectrum ℝ A :=
    (IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul hA).mpr ⟨v, hv_ne, hv_A⟩
  linarith [IsHermitian.le_maxEigenvalue_of_mem_spectrum hA hmemA]

private lemma dotProduct_mulVec_sq_le_opNorm_sq {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (B : Matrix m n ℝ) (x : n → ℝ) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ ‖B‖ ^ 2 * (x ⬝ᵥ x) := by
  have hop : ‖WithLp.toLp 2 (B *ᵥ x)‖ ≤ ‖B‖ * ‖WithLp.toLp 2 x‖ :=
    B.l2_opNorm_mulVec (WithLp.toLp 2 x)
  have hsq : ‖WithLp.toLp 2 (B *ᵥ x)‖ ^ 2 ≤ (‖B‖ * ‖WithLp.toLp 2 x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hop 2
  have hnorm_x : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hnorm_Bx : ‖WithLp.toLp 2 (B *ᵥ x)‖ ^ 2 = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hnorm_Bx, mul_pow, hnorm_x] at hsq
  exact hsq

/-- **Rusten–Winther negative eigenvalue enclosure**: when `A` is positive semidefinite and `B` has
full row rank, every negative eigenvalue `lam` of `saddleBlockMatrix A B` lies in
`Set.Icc (rwNegLower hA.isHermitian B) (rwNegUpper hA.isHermitian B)`. -/
theorem PosSemidef.mem_spectrum_saddleBlockMatrix_neg_Icc {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (saddleBlockMatrix A B)) (hneg : lam < 0) :
    lam ∈ Set.Icc (rwNegLower hA.isHermitian B) (rwNegUpper hA.isHermitian B) := by
  have hK := isHermitian_saddleBlockMatrix hA.isHermitian B
  obtain ⟨z, hz_ne, hz_eig⟩ :=
    (IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul hK).mp hlam
  obtain ⟨hx_ne, h1, h2, hquad⟩ := saddleBlockMatrix_eigenvector_decomp hB hz_ne hz_eig
  set x : n → ℝ := z ∘ Sum.inl
  set y : m → ℝ := z ∘ Sum.inr
  have hxx_pos : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx_ne
  have hμmin_nn : 0 ≤ hA.isHermitian.minEigenvalue :=
    hA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA
  have hμmax_nn : 0 ≤ hA.isHermitian.maxEigenvalue :=
    hμmin_nn.trans hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, dotProduct_zero, mul_zero, add_zero] at hquad
    have hAx_nn : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x
    have hlxx_neg : lam * (x ⬝ᵥ x) < 0 := mul_neg_of_neg_of_pos hneg hxx_pos
    linarith
  have hyy_pos : 0 < y ⬝ᵥ y := dotProduct_self_pos_of_ne_zero hy_ne
  refine ⟨?_, ?_⟩
  · -- Lower bound: `rwNegLower hA.isHermitian B ≤ lam`
    rw [rwNegLower_def]
    have hAx_ge := hA.isHermitian.minEigenvalue_mul_dotProduct_le x
    have hstep : (hA.isHermitian.minEigenvalue - lam) * (x ⬝ᵥ x) ≤ (-lam) * (y ⬝ᵥ y) := by
      linarith
    have hmul : (-lam) * (hA.isHermitian.minEigenvalue - lam) * (x ⬝ᵥ x) ≤
        (-lam) * ((-lam) * (y ⬝ᵥ y)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hstep (neg_pos.mpr hneg).le
    have hBxx : (-lam) * ((-lam) * (y ⬝ᵥ y)) ≤ ‖B‖ ^ 2 * (x ⬝ᵥ x) := by
      have hdot : (-lam) * ((-lam) * (y ⬝ᵥ y)) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
        rw [h2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hdot]
      exact dotProduct_mulVec_sq_le_opNorm_sq B x
    have hquad_ineq : (-lam) * (hA.isHermitian.minEigenvalue - lam) ≤ ‖B‖ ^ 2 := by
      have hle := hmul.trans hBxx
      exact le_of_mul_le_mul_right hle hxx_pos
    have hsq : (hA.isHermitian.minEigenvalue - 2 * lam) ^ 2 ≤
        hA.isHermitian.minEigenvalue ^ 2 + 4 * ‖B‖ ^ 2 := by
      nlinarith
    have hsqrt : hA.isHermitian.minEigenvalue - 2 * lam ≤
        Real.sqrt (hA.isHermitian.minEigenvalue ^ 2 + 4 * ‖B‖ ^ 2) :=
      Real.le_sqrt_of_sq_le hsq
    linarith
  · -- Upper bound: `lam ≤ rwNegUpper hA.isHermitian B`
    rw [rwNegUpper_def]
    set M : Matrix n n ℝ := A - lam • (1 : Matrix n n ℝ)
    have hM_eq : M = A + (-lam) • (1 : Matrix n n ℝ) := by
      dsimp only [M]
      rw [sub_eq_add_neg, neg_smul]
    have hM : M.PosDef := by
      rw [hM_eq]
      exact PosDef.posSemidef_add hA (PosDef.one.smul (neg_pos.mpr hneg))
    have hMx : M *ᵥ x = -(Bᵀ *ᵥ y) := by
      rw [show M *ᵥ x = A *ᵥ x - lam • x by
        simp only [M, sub_mulVec, smul_mulVec, one_mulVec]]
      rw [← h1]
      ext i
      simp
    have hM_det : IsUnit M.det := (M.isUnit_iff_isUnit_det).mp hM.isUnit
    have hx_eq : x = -(M⁻¹ *ᵥ (Bᵀ *ᵥ y)) := by
      calc x = (M⁻¹ * M) *ᵥ x := by rw [nonsing_inv_mul M hM_det, one_mulVec]
        _ = M⁻¹ *ᵥ (M *ᵥ x) := (mulVec_mulVec x M⁻¹ M).symm
        _ = M⁻¹ *ᵥ (-(Bᵀ *ᵥ y)) := by rw [hMx]
        _ = M⁻¹ *ᵥ ((-1 : ℝ) • (Bᵀ *ᵥ y)) := by rw [neg_one_smul]
        _ = -(M⁻¹ *ᵥ (Bᵀ *ᵥ y)) := by rw [mulVec_smul, neg_one_smul]
    have hform : (-lam) * (y ⬝ᵥ y) = (Bᵀ *ᵥ y) ⬝ᵥ (M⁻¹ *ᵥ (Bᵀ *ᵥ y)) := by
      have hyBx : y ⬝ᵥ (B *ᵥ x) = lam * (y ⬝ᵥ y) := by
        rw [h2, dotProduct_smul, smul_eq_mul]
      have hleft : y ⬝ᵥ (B *ᵥ x) = -((Bᵀ *ᵥ y) ⬝ᵥ (M⁻¹ *ᵥ (Bᵀ *ᵥ y))) := by
        rw [dotProduct_mulVec y B x, ← mulVec_transpose B y, hx_eq, dotProduct_neg]
      linarith
    have hinv_low := (hM.inv_dotProduct_bounds (Bᵀ *ᵥ y)).1
    have hM_max := maxEigenvalue_sub_smul_one_le hA.isHermitian lam hM.isHermitian
    have hM_norm_pos : 0 < ‖M‖ := by
      rw [hM.posSemidef.l2_opNorm_eq_maxEigenvalue]
      exact hM.minEigenvalue_pos.trans_le hM.isHermitian.minEigenvalue_le_maxEigenvalue
    have hM_norm_le : ‖M‖ ≤ hA.isHermitian.maxEigenvalue - lam := by
      rw [hM.posSemidef.l2_opNorm_eq_maxEigenvalue]
      exact hM_max
    have hinv_le : (hA.isHermitian.maxEigenvalue - lam)⁻¹ ≤ ‖M‖⁻¹ :=
      inv_anti₀ hM_norm_pos hM_norm_le
    have hsing : Bᵀ.minSingularValue ^ 2 * (y ⬝ᵥ y) ≤ (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) := by
      have hsq := sq_minSingularValue_mul_norm_sq_le Bᵀ (WithLp.toLp 2 y)
      have hnorm_y : ‖WithLp.toLp 2 y‖ ^ 2 = y ⬝ᵥ y := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, Real.norm_eq_abs, sq]
      have hnorm_Bty : ‖Bᵀ.toEuclideanLin (WithLp.toLp 2 y)‖ ^ 2 = (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, Real.norm_eq_abs, sq, toEuclideanLin, toLpLin_apply]
      rwa [hnorm_y, hnorm_Bty] at hsq
    have hcomb : (hA.isHermitian.maxEigenvalue - lam)⁻¹ * Bᵀ.minSingularValue ^ 2 * (y ⬝ᵥ y) ≤
        (-lam) * (y ⬝ᵥ y) := by
      calc (hA.isHermitian.maxEigenvalue - lam)⁻¹ * Bᵀ.minSingularValue ^ 2 * (y ⬝ᵥ y)
          = (hA.isHermitian.maxEigenvalue - lam)⁻¹ * (Bᵀ.minSingularValue ^ 2 * (y ⬝ᵥ y)) := by
              ring
        _ ≤ ‖M‖⁻¹ * ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)) :=
            mul_le_mul hinv_le hsing (by positivity) (inv_nonneg.mpr hM_norm_pos.le)
        _ ≤ (Bᵀ *ᵥ y) ⬝ᵥ (M⁻¹ *ᵥ (Bᵀ *ᵥ y)) := hinv_low
        _ = (-lam) * (y ⬝ᵥ y) := hform.symm
    have hcancel : (hA.isHermitian.maxEigenvalue - lam)⁻¹ * Bᵀ.minSingularValue ^ 2 ≤ -lam :=
      le_of_mul_le_mul_right hcomb hyy_pos
    have hdenom_pos : 0 < hA.isHermitian.maxEigenvalue - lam := by linarith
    have hmul_denom : Bᵀ.minSingularValue ^ 2 ≤
        (-lam) * (hA.isHermitian.maxEigenvalue - lam) := by
      have h := mul_le_mul_of_nonneg_right hcancel hdenom_pos.le
      rwa [mul_assoc, mul_comm (Bᵀ.minSingularValue ^ 2), ← mul_assoc,
        inv_mul_cancel₀ hdenom_pos.ne', one_mul] at h
    have hsq_ge : hA.isHermitian.maxEigenvalue ^ 2 + 4 * Bᵀ.minSingularValue ^ 2 ≤
        (hA.isHermitian.maxEigenvalue - 2 * lam) ^ 2 := by
      nlinarith
    have hsqrt_le : Real.sqrt (hA.isHermitian.maxEigenvalue ^ 2 + 4 * Bᵀ.minSingularValue ^ 2) ≤
        hA.isHermitian.maxEigenvalue - 2 * lam := by
      calc Real.sqrt (hA.isHermitian.maxEigenvalue ^ 2 + 4 * Bᵀ.minSingularValue ^ 2)
          ≤ Real.sqrt ((hA.isHermitian.maxEigenvalue - 2 * lam) ^ 2) := Real.sqrt_le_sqrt hsq_ge
        _ = hA.isHermitian.maxEigenvalue - 2 * lam := Real.sqrt_sq (by linarith)
    linarith

/-- **Rusten–Winther nonnegative eigenvalue enclosure**: when `A` is positive semidefinite and `B`
has full row rank, every nonnegative eigenvalue `lam` of `saddleBlockMatrix A B` lies in
`Set.Icc (rwPosLower hA.isHermitian) (rwPosUpper hA.isHermitian B)`. -/
theorem PosSemidef.mem_spectrum_saddleBlockMatrix_nonneg_Icc {n m : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (saddleBlockMatrix A B)) (hnonneg : 0 ≤ lam) :
    lam ∈ Set.Icc (rwPosLower hA.isHermitian) (rwPosUpper hA.isHermitian B) := by
  have hK := isHermitian_saddleBlockMatrix hA.isHermitian B
  obtain ⟨z, hz_ne, hz_eig⟩ :=
    (IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul hK).mp hlam
  obtain ⟨hx_ne, _, h2, hquad⟩ := saddleBlockMatrix_eigenvector_decomp hB hz_ne hz_eig
  set x : n → ℝ := z ∘ Sum.inl
  set y : m → ℝ := z ∘ Sum.inr
  have hxx_pos : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx_ne
  have hyy_nn : 0 ≤ y ⬝ᵥ y := dotProduct_self_nn y
  refine ⟨?_, ?_⟩
  · -- Lower bound: `rwPosLower hA.isHermitian ≤ lam`
    rw [rwPosLower_def]
    have hAx_ge := hA.isHermitian.minEigenvalue_mul_dotProduct_le x
    have hle : hA.isHermitian.minEigenvalue * (x ⬝ᵥ x) ≤ lam * (x ⬝ᵥ x) := by
      nlinarith
    exact le_of_mul_le_mul_right hle hxx_pos
  · -- Upper bound: `lam ≤ rwPosUpper hA.isHermitian B`
    rw [rwPosUpper_def]
    have hAx_le := hA.isHermitian.dotProduct_le_maxEigenvalue_mul x
    have hstep : (lam - hA.isHermitian.maxEigenvalue) * (x ⬝ᵥ x) ≤ lam * (y ⬝ᵥ y) := by
      linarith
    have hmul : lam * (lam - hA.isHermitian.maxEigenvalue) * (x ⬝ᵥ x) ≤
        lam * (lam * (y ⬝ᵥ y)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hstep hnonneg
    have hBxx : lam * (lam * (y ⬝ᵥ y)) ≤ ‖B‖ ^ 2 * (x ⬝ᵥ x) := by
      have hdot : lam * (lam * (y ⬝ᵥ y)) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
        rw [h2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      rw [hdot]
      exact dotProduct_mulVec_sq_le_opNorm_sq B x
    have hquad_ineq : lam * (lam - hA.isHermitian.maxEigenvalue) ≤ ‖B‖ ^ 2 :=
      le_of_mul_le_mul_right (hmul.trans hBxx) hxx_pos
    have hsq : (2 * lam - hA.isHermitian.maxEigenvalue) ^ 2 ≤
        hA.isHermitian.maxEigenvalue ^ 2 + 4 * ‖B‖ ^ 2 := by
      nlinarith
    have hsqrt : 2 * lam - hA.isHermitian.maxEigenvalue ≤
        Real.sqrt (hA.isHermitian.maxEigenvalue ^ 2 + 4 * ‖B‖ ^ 2) :=
      Real.le_sqrt_of_sq_le hsq
    linarith

/-- **Rusten–Winther spectral union theorem**: when `A` is positive semidefinite and `B` has full
row rank, every real eigenvalue `lam ∈ spectrum ℝ (saddleBlockMatrix A B)` lies in
`I⁻ ∪ I⁺`. -/
theorem PosSemidef.mem_spectrum_saddleBlockMatrix_union {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (saddleBlockMatrix A B)) :
    lam ∈ Set.Icc (rwNegLower hA.isHermitian B) (rwNegUpper hA.isHermitian B) ∪
      Set.Icc (rwPosLower hA.isHermitian) (rwPosUpper hA.isHermitian B) := by
  rcases lt_or_ge lam 0 with hneg | hnonneg
  · exact Or.inl (PosSemidef.mem_spectrum_saddleBlockMatrix_neg_Icc hA hB hlam hneg)
  · exact Or.inr (PosSemidef.mem_spectrum_saddleBlockMatrix_nonneg_Icc hA hB hlam hnonneg)

/-- For a singular positive-semidefinite matrix `A`, `hA.isHermitian.minEigenvalue = 0`. -/
theorem PosSemidef.minEigenvalue_eq_zero_of_not_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosSemidef) (hA_sing : ¬ IsUnit A) :
    hA.isHermitian.minEigenvalue = 0 := by
  refine le_antisymm ?_ (hA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA)
  by_contra! hpos
  exact hA_sing (hA.isHermitian.posDef_iff_minEigenvalue_pos.mpr hpos).isUnit

/-- When `A` is singular and positive semidefinite, the negative lower Rusten–Winther bound
simplifies to `-‖B‖`. -/
theorem PosSemidef.rwNegLower_eq_neg_l2OpNorm_of_not_isUnit {n m : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] [Fintype m] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (hA_sing : ¬ IsUnit A) (B : Matrix m n ℝ) :
    rwNegLower hA.isHermitian B = -‖B‖ := by
  rw [rwNegLower_def, PosSemidef.minEigenvalue_eq_zero_of_not_isUnit hA hA_sing]
  have hsq : (0 : ℝ) ^ 2 + 4 * ‖B‖ ^ 2 = (2 * ‖B‖) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  ring

/-- When `A` is singular and positive semidefinite, the positive lower Rusten–Winther bound
reduces to `0`. -/
theorem PosSemidef.rwPosLower_eq_zero_of_not_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosSemidef) (hA_sing : ¬ IsUnit A) :
    rwPosLower hA.isHermitian = 0 := by
  rw [rwPosLower_def, PosSemidef.minEigenvalue_eq_zero_of_not_isUnit hA hA_sing]

end RustenWinther

/-! ### 2. Motivating Singular-Block Example -/

section MotivatingExample

/-- Leading `2 × 2` singular positive-semidefinite block `diag(1, 0)` of the motivating
example. -/
def motivatingA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 0]]

/-- Definitional unfolding of `Matrix.motivatingA`. -/
theorem motivatingA_def : motivatingA = Matrix.of ![![1, 0], ![0, 0]] := by rfl

/-- Diagonal representation `motivatingA = diagonal ![1, 0]`. -/
theorem motivatingA_eq_diagonal : motivatingA = diagonal ![1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [motivatingA_def]

@[simp, grind =]
theorem motivatingA_apply (i j : Fin 2) :
    motivatingA i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [motivatingA_def]

/-- Full-row-rank `1 × 2` constraint block `[b₁, b₂]` of the motivating example. -/
def motivatingB (b₁ b₂ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![b₁, b₂]]

/-- Definitional unfolding of `Matrix.motivatingB`. -/
theorem motivatingB_def (b₁ b₂ : ℝ) : motivatingB b₁ b₂ = Matrix.of ![![b₁, b₂]] := by rfl

@[simp, grind =]
theorem motivatingB_apply (b₁ b₂ : ℝ) (i : Fin 1) (j : Fin 2) :
    motivatingB b₁ b₂ i j = if j = 0 then b₁ else b₂ := by
  fin_cases i; fin_cases j <;> simp [motivatingB_def]

/-- Saddle-point block matrix of the motivating example with leading block `motivatingA` and
constraint block `motivatingB b₁ b₂`. -/
def motivatingK (b₁ b₂ : ℝ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  saddleBlockMatrix motivatingA (motivatingB b₁ b₂)

/-- Definitional unfolding of `Matrix.motivatingK`. -/
theorem motivatingK_def (b₁ b₂ : ℝ) :
    motivatingK b₁ b₂ = saddleBlockMatrix motivatingA (motivatingB b₁ b₂) := by rfl

@[simp, grind =]
theorem motivatingK_apply (b₁ b₂ : ℝ) (x y : Fin 2 ⊕ Fin 1) :
    motivatingK b₁ b₂ x y = saddleBlockMatrix motivatingA (motivatingB b₁ b₂) x y := by rfl

/-- Characteristic cubic polynomial `lam ^ 3 - lam ^ 2 - lam + b₂ ^ 2` of `motivatingK b₁ b₂`
when `b₁ ^ 2 + b₂ ^ 2 = 1`. -/
def motivatingCubic (b₂ lam : ℝ) : ℝ :=
  lam ^ 3 - lam ^ 2 - lam + b₂ ^ 2

/-- Definitional unfolding of `Matrix.motivatingCubic`. -/
theorem motivatingCubic_def (b₂ lam : ℝ) :
    motivatingCubic b₂ lam = lam ^ 3 - lam ^ 2 - lam + b₂ ^ 2 := by rfl

/-- `motivatingA` is positive semidefinite. -/
theorem posSemidef_motivatingA : motivatingA.PosSemidef := by
  rw [motivatingA_eq_diagonal, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- `motivatingA` is singular (`¬ IsUnit motivatingA`). -/
theorem not_isUnit_motivatingA : ¬ IsUnit motivatingA := by
  rw [isUnit_iff_isUnit_det, det_fin_two]
  simp

/-- `motivatingA` has rank `1`. -/
theorem rank_motivatingA : motivatingA.rank = 1 := by
  rw [motivatingA_eq_diagonal, Matrix.rank_diagonal]
  have hcard : Fintype.card {i : Fin 2 // (![1, 0] : Fin 2 → ℝ) i ≠ 0} = 1 := by
    rw [Fintype.card_subtype]
    have hs : Finset.univ.filter (fun i : Fin 2 ↦ (![1, 0] : Fin 2 → ℝ) i ≠ 0) = {0} := by
      ext i
      fin_cases i <;> simp
    rw [hs, Finset.card_singleton]
  exact hcard

/-- The minimum eigenvalue of `motivatingA` is `0`. -/
theorem minEigenvalue_motivatingA : posSemidef_motivatingA.isHermitian.minEigenvalue = 0 := by
  have hsymm : motivatingA.IsSymm := isHermitian_iff_isSymm.mp posSemidef_motivatingA.isHermitian
  have hmin := minEigenvalue_fin_two_of_isSymm hsymm
  have htr : motivatingA.trace = 1 := by
    simp [Matrix.trace]
  have hdet : motivatingA.det = 0 := by
    rw [det_fin_two]; simp
  rw [hmin, htr, hdet]
  norm_num

/-- The maximum eigenvalue of `motivatingA` is `1`. -/
theorem maxEigenvalue_motivatingA : posSemidef_motivatingA.isHermitian.maxEigenvalue = 1 := by
  have hsymm : motivatingA.IsSymm := isHermitian_iff_isSymm.mp posSemidef_motivatingA.isHermitian
  have hmax := maxEigenvalue_fin_two_of_isSymm hsymm
  have htr : motivatingA.trace = 1 := by
    simp [Matrix.trace]
  have hdet : motivatingA.det = 0 := by
    rw [det_fin_two]; simp
  rw [hmax, htr, hdet]
  norm_num

/-- The smallest positive eigenvalue of `motivatingA` is `1`. -/
theorem minPosEigenvalue_motivatingA (hAr : 0 < motivatingA.rank) :
    PosSemidef.minPosEigenvalue posSemidef_motivatingA hAr = 1 := by
  rw [PosSemidef.minPosEigenvalue_def]
  have hidx : (⟨motivatingA.rank - 1,
      (Nat.sub_lt hAr Nat.one_pos).trans_le (PosSemidef.rank_le_card posSemidef_motivatingA)⟩ :
      Fin (Fintype.card (Fin 2))) = ⟨0, Fintype.card_pos⟩ := by
    ext
    simp [rank_motivatingA]
  rw [hidx, ← IsHermitian.maxEigenvalue_def]
  exact maxEigenvalue_motivatingA

private lemma motivatingB_mul_transpose {b₁ b₂ : ℝ} (hb : b₁ ^ 2 + b₂ ^ 2 = 1) :
    motivatingB b₁ b₂ * (motivatingB b₁ b₂)ᵀ = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, motivatingB_apply,
    Matrix.one_apply_eq]
  norm_num
  linarith [sq b₁, sq b₂]

/-- When `b₁ ^ 2 + b₂ ^ 2 = 1`, `motivatingB b₁ b₂` has full row rank. -/
theorem hasFullRowRank_motivatingB {b₁ b₂ : ℝ} (hb : b₁ ^ 2 + b₂ ^ 2 = 1) :
    (motivatingB b₁ b₂).HasFullRowRank := by
  rw [hasFullRowRank_iff_surjective_mulVec]
  intro y
  refine ⟨(motivatingB b₁ b₂)ᵀ *ᵥ y, ?_⟩
  rw [mulVec_mulVec, motivatingB_mul_transpose hb, one_mulVec]

/-- When `b₁ ^ 2 + b₂ ^ 2 = 1`, `‖motivatingB b₁ b₂‖ = 1`. -/
theorem l2OpNorm_motivatingB {b₁ b₂ : ℝ} (hb : b₁ ^ 2 + b₂ ^ 2 = 1) :
    ‖motivatingB b₁ b₂‖ = 1 := by
  have hsq := sq_l2OpNorm_eq_maxEigenvalue (motivatingB b₁ b₂)
  have hgram : motivatingB b₁ b₂ * (motivatingB b₁ b₂)ᴴ = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial, motivatingB_mul_transpose hb]
  rw [maxEigenvalue_congr hgram _ isHermitian_one, IsHermitian.maxEigenvalue_one] at hsq
  nlinarith [norm_nonneg (motivatingB b₁ b₂)]

/-- When `b₁ ^ 2 + b₂ ^ 2 = 1`, `(motivatingB b₁ b₂)ᵀ.minSingularValue = 1`. -/
theorem transpose_minSingularValue_motivatingB {b₁ b₂ : ℝ} (hb : b₁ ^ 2 + b₂ ^ 2 = 1) :
    (motivatingB b₁ b₂)ᵀ.minSingularValue = 1 := by
  have hsq := sq_transpose_minSingularValue_eq_minEigenvalue (motivatingB b₁ b₂)
  have hgram : motivatingB b₁ b₂ * (motivatingB b₁ b₂)ᴴ = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial, motivatingB_mul_transpose hb]
  rw [IsHermitian.minEigenvalue_congr hgram _ isHermitian_one, IsHermitian.minEigenvalue_one] at hsq
  nlinarith [(motivatingB b₁ b₂)ᵀ.minSingularValue_nonneg]

private lemma finSumFinEquiv_symm_zero :
    finSumFinEquiv.symm (0 : Fin 3) = (Sum.inl 0 : Fin 2 ⊕ Fin 1) := by decide

private lemma finSumFinEquiv_symm_one :
    finSumFinEquiv.symm (1 : Fin 3) = (Sum.inl 1 : Fin 2 ⊕ Fin 1) := by decide

private lemma finSumFinEquiv_symm_two :
    finSumFinEquiv.symm (2 : Fin 3) = (Sum.inr 0 : Fin 2 ⊕ Fin 1) := by decide

/-- When `b₂ ≠ 0`, `motivatingK b₁ b₂` is invertible. -/
theorem isUnit_motivatingK {b₁ b₂ : ℝ} (hb₂ : b₂ ≠ 0) : IsUnit (motivatingK b₁ b₂) := by
  rw [motivatingK_def, isUnit_iff_isUnit_det]
  have hdet : (saddleBlockMatrix motivatingA (motivatingB b₁ b₂)).det = -b₂ ^ 2 := by
    rw [← det_reindex_self finSumFinEquiv, det_fin_three]
    simp only [reindex_apply, submatrix_apply, finSumFinEquiv_symm_zero,
      finSumFinEquiv_symm_one, finSumFinEquiv_symm_two, saddleBlockMatrix_apply₁₁,
      saddleBlockMatrix_apply₁₂, saddleBlockMatrix_apply₂₁, saddleBlockMatrix_apply₂₂,
      motivatingA_apply, motivatingB_apply]
    norm_num
    ring
  rw [hdet, isUnit_iff_ne_zero]
  exact neg_ne_zero.mpr (pow_ne_zero 2 hb₂)

/-- When `b₁ ^ 2 + b₂ ^ 2 = 1`, `lam ∈ spectrum ℝ (motivatingK b₁ b₂)` if and only if
`lam ^ 3 - lam ^ 2 - lam + b₂ ^ 2 = 0`. -/
theorem mem_spectrum_motivatingK_iff {b₁ b₂ lam : ℝ} (hb : b₁ ^ 2 + b₂ ^ 2 = 1) :
    lam ∈ spectrum ℝ (motivatingK b₁ b₂) ↔ lam ^ 3 - lam ^ 2 - lam + b₂ ^ 2 = 0 := by
  rw [motivatingK_def, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hdet : (lam • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) -
      saddleBlockMatrix motivatingA (motivatingB b₁ b₂)).det =
      lam ^ 3 - lam ^ 2 - lam + b₂ ^ 2 := by
    rw [← det_reindex_self finSumFinEquiv, det_fin_three]
    simp only [reindex_apply, submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, finSumFinEquiv_symm_zero, finSumFinEquiv_symm_one,
      finSumFinEquiv_symm_two, saddleBlockMatrix_apply₁₁, saddleBlockMatrix_apply₁₂,
      saddleBlockMatrix_apply₂₁, saddleBlockMatrix_apply₂₂, motivatingA_apply,
      motivatingB_apply]
    norm_num
    linear_combination -lam * hb
  rw [hdet]

private lemma motivatingCubic_continuous (b₂ : ℝ) : Continuous (motivatingCubic b₂) := by
  rw [show motivatingCubic b₂ = fun lam ↦ lam ^ 3 - lam ^ 2 - lam + b₂ ^ 2 from
    funext (motivatingCubic_def b₂)]
  fun_prop

private lemma motivatingCubic_eq_zero_four_roots {b₂ a b c x : ℝ} (hab : a ≠ b)
    (ha : motivatingCubic b₂ a = 0) (hb : motivatingCubic b₂ b = 0)
    (hc : motivatingCubic b₂ c = 0) (hx : motivatingCubic b₂ x = 0)
    (hxa : x ≠ a) (hxb : x ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    x = c := by
  simp only [motivatingCubic_def] at ha hb hc hx
  have hquad_of : ∀ r y : ℝ, r ≠ y →
      r ^ 3 - r ^ 2 - r + b₂ ^ 2 = 0 → y ^ 3 - y ^ 2 - y + b₂ ^ 2 = 0 →
      r ^ 2 + (y - 1) * r + (y ^ 2 - y - 1) = 0 := by
    intro r y hry hr hy
    have hfac : (r - y) * (r ^ 2 + (y - 1) * r + (y ^ 2 - y - 1)) = 0 := by
      linear_combination hr - hy
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hry)
  have h1 := hquad_of x a hxa hx ha
  have h2 := hquad_of x b hxb hx hb
  have hx_eq : x = 1 - a - b := by
    have hsub : (a - b) * (x + a + b - 1) = 0 := by linear_combination h1 - h2
    have h0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hab)
    linarith
  have h3 := hquad_of c a hca hc ha
  have h4 := hquad_of c b hcb hc hb
  have hc_eq : c = 1 - a - b := by
    have hsub : (a - b) * (c + a + b - 1) = 0 := by linear_combination h3 - h4
    have h0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hab)
    linarith
  exact hx_eq.trans hc_eq.symm

/-- **Existence and ordering of the three motivating eigenvalues**: when `b₁ ^ 2 + b₂ ^ 2 = 1` and
`0 < b₁`, `0 < b₂`, `motivatingK b₁ b₂` has exactly three eigenvalues `lam₀ < 0 < lam₁ < b₂ ^ 2`
with `1 - b₁ < lam₁ < 1 < lam₂`. -/
theorem exists_roots_motivatingK {b₁ b₂ : ℝ} (hb : b₁ ^ 2 + b₂ ^ 2 = 1) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) :
    ∃ lam₀ lam₁ lam₂ : ℝ,
      lam₀ < 0 ∧ 0 < lam₁ ∧ lam₁ < b₂ ^ 2 ∧ 1 - b₁ < lam₁ ∧ lam₁ < 1 ∧ 1 < lam₂ ∧
      lam₀ ∈ spectrum ℝ (motivatingK b₁ b₂) ∧
      lam₁ ∈ spectrum ℝ (motivatingK b₁ b₂) ∧
      lam₂ ∈ spectrum ℝ (motivatingK b₁ b₂) ∧
      spectrum ℝ (motivatingK b₁ b₂) = {lam₀, lam₁, lam₂} := by
  have hb₁_lt : b₁ < 1 := by nlinarith
  have hb₂_lt : b₂ < 1 := by nlinarith
  have hb₂_sq_lt : b₂ ^ 2 < 1 := by nlinarith
  have hlow_lt : 1 - b₁ < b₂ ^ 2 := by nlinarith
  have hp_neg1 : motivatingCubic b₂ (-1) < 0 := by
    rw [motivatingCubic_def]
    nlinarith
  have hp_zero : 0 < motivatingCubic b₂ 0 := by
    rw [motivatingCubic_def]
    nlinarith
  have hp_low : 0 < motivatingCubic b₂ (1 - b₁) := by
    rw [motivatingCubic_def]
    have hid : (1 - b₁) ^ 3 - (1 - b₁) ^ 2 - (1 - b₁) + b₂ ^ 2 = b₁ ^ 2 * (1 - b₁) := by
      linear_combination hb
    rw [hid]
    exact mul_pos (sq_pos_of_pos hb₁) (sub_pos.mpr hb₁_lt)
  have hp_b2sq : motivatingCubic b₂ (b₂ ^ 2) < 0 := by
    rw [motivatingCubic_def]
    have hid : (b₂ ^ 2) ^ 3 - (b₂ ^ 2) ^ 2 - b₂ ^ 2 + b₂ ^ 2 = -(b₂ ^ 4 * b₁ ^ 2) := by
      linear_combination b₂ ^ 4 * hb
    rw [hid]
    exact neg_neg_of_pos (mul_pos (pow_pos hb₂ 4) (sq_pos_of_pos hb₁))
  have hp_one : motivatingCubic b₂ 1 < 0 := by
    rw [motivatingCubic_def]
    nlinarith
  have hp_two : 0 < motivatingCubic b₂ 2 := by
    rw [motivatingCubic_def]
    nlinarith
  have hcont : Continuous (motivatingCubic b₂) := motivatingCubic_continuous b₂
  obtain ⟨lam₀, hlam₀_mem, hlam₀_eq⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 0 by norm_num)
    hcont.continuousOn (⟨hp_neg1.le, hp_zero.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  obtain ⟨lam₁, hlam₁_mem, hlam₁_eq⟩ := intermediate_value_Icc' hlow_lt.le
    hcont.continuousOn (⟨hp_b2sq.le, hp_low.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  obtain ⟨lam₂, hlam₂_mem, hlam₂_eq⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num)
    hcont.continuousOn (⟨hp_one.le, hp_two.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  have hlam₀_lt : lam₀ < 0 := lt_of_le_of_ne hlam₀_mem.2 fun h0 ↦ by
    rw [h0] at hlam₀_eq
    linarith
  have hlam₁_gt : 1 - b₁ < lam₁ := lt_of_le_of_ne hlam₁_mem.1 fun h0 ↦ by
    rw [← h0] at hlam₁_eq
    linarith
  have hlam₁_lt : lam₁ < b₂ ^ 2 := lt_of_le_of_ne hlam₁_mem.2 fun h0 ↦ by
    rw [h0] at hlam₁_eq
    linarith
  have hlam₁_pos : 0 < lam₁ := by linarith
  have hlam₁_lt_one : lam₁ < 1 := hlam₁_lt.trans hb₂_sq_lt
  have hlam₂_gt : 1 < lam₂ := lt_of_le_of_ne hlam₂_mem.1 fun h0 ↦ by
    rw [← h0] at hlam₂_eq
    linarith
  have hspec₀ : lam₀ ∈ spectrum ℝ (motivatingK b₁ b₂) :=
    (mem_spectrum_motivatingK_iff hb).mpr (by simpa [motivatingCubic_def] using hlam₀_eq)
  have hspec₁ : lam₁ ∈ spectrum ℝ (motivatingK b₁ b₂) :=
    (mem_spectrum_motivatingK_iff hb).mpr (by simpa [motivatingCubic_def] using hlam₁_eq)
  have hspec₂ : lam₂ ∈ spectrum ℝ (motivatingK b₁ b₂) :=
    (mem_spectrum_motivatingK_iff hb).mpr (by simpa [motivatingCubic_def] using hlam₂_eq)
  refine ⟨lam₀, lam₁, lam₂, hlam₀_lt, hlam₁_pos, hlam₁_lt, hlam₁_gt, hlam₁_lt_one, hlam₂_gt,
    hspec₀, hspec₁, hspec₂, ?_⟩
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    have hx_root : motivatingCubic b₂ x = 0 := by
      rw [motivatingCubic_def]
      exact (mem_spectrum_motivatingK_iff hb).mp hx
    exact hnot.2.2 (motivatingCubic_eq_zero_four_roots (by linarith) hlam₀_eq hlam₁_eq hlam₂_eq
      hx_root hnot.1 hnot.2.1 (by linarith) (by linarith))
  · rintro (rfl | rfl | rfl) <;> assumption

/-- Uniqueness of the smaller positive eigenvalue of `motivatingK b₁ b₂` in `Set.Ioo 0 1`. -/
theorem existsUnique_mem_spectrum_motivatingK_Ioo {b₁ b₂ : ℝ} (hb : b₁ ^ 2 + b₂ ^ 2 = 1)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ∃! lam : ℝ, lam ∈ Set.Ioo (0 : ℝ) 1 ∧ lam ∈ spectrum ℝ (motivatingK b₁ b₂) := by
  obtain ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁_pos, _, _, hlam₁_lt, hlam₂, _, hspec₁, _, hset⟩ :=
    exists_roots_motivatingK hb hb₁ hb₂
  refine ⟨lam₁, ⟨⟨hlam₁_pos, hlam₁_lt⟩, hspec₁⟩, ?_⟩
  rintro x ⟨⟨hx0, hx1⟩, hx_spec⟩
  rw [hset] at hx_spec
  rcases hx_spec with rfl | rfl | rfl
  · linarith
  · rfl
  · linarith

/-- Uniqueness of the single negative eigenvalue of `motivatingK b₁ b₂`. -/
theorem existsUnique_mem_spectrum_motivatingK_neg {b₁ b₂ : ℝ} (hb : b₁ ^ 2 + b₂ ^ 2 = 1)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ∃! lam : ℝ, lam < 0 ∧ lam ∈ spectrum ℝ (motivatingK b₁ b₂) := by
  obtain ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁_pos, _, _, _, hlam₂, hspec₀, _, _, hset⟩ :=
    exists_roots_motivatingK hb hb₁ hb₂
  refine ⟨lam₀, ⟨hlam₀, hspec₀⟩, ?_⟩
  rintro x ⟨hx_neg, hx_spec⟩
  rw [hset] at hx_spec
  rcases hx_spec with rfl | rfl | rfl
  · rfl
  · linarith
  · linarith

/-- Uniqueness of the larger positive eigenvalue of `motivatingK b₁ b₂` in `Set.Ioi 1`. -/
theorem existsUnique_mem_spectrum_motivatingK_Ioi_one {b₁ b₂ : ℝ} (hb : b₁ ^ 2 + b₂ ^ 2 = 1)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ∃! lam : ℝ, 1 < lam ∧ lam ∈ spectrum ℝ (motivatingK b₁ b₂) := by
  obtain ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁_pos, _, _, hlam₁_lt, hlam₂, _, _, hspec₂, hset⟩ :=
    exists_roots_motivatingK hb hb₁ hb₂
  refine ⟨lam₂, ⟨hlam₂, hspec₂⟩, ?_⟩
  rintro x ⟨hx_gt, hx_spec⟩
  rw [hset] at hx_spec
  rcases hx_spec with rfl | rfl | rfl
  · linarith
  · linarith
  · rfl

/-- `motivatingK b₁ b₂` has exactly `1` negative eigenvalue when `b₁ ^ 2 + b₂ ^ 2 = 1` and
`0 < b₁`, `0 < b₂`. -/
theorem card_neg_spectrum_motivatingK {b₁ b₂ : ℝ} (hb : b₁ ^ 2 + b₂ ^ 2 = 1) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) :
    Nat.card {lam : ℝ // lam ∈ spectrum ℝ (motivatingK b₁ b₂) ∧ lam < 0} = 1 := by
  obtain ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁_pos, _, _, _, hlam₂, hspec₀, _, _, hset⟩ :=
    exists_roots_motivatingK hb hb₁ hb₂
  have heq : ∀ x : {lam : ℝ // lam ∈ spectrum ℝ (motivatingK b₁ b₂) ∧ lam < 0},
      x = ⟨lam₀, hspec₀, hlam₀⟩ := by
    rintro ⟨x, hx_spec, hx_neg⟩
    rw [hset] at hx_spec
    rcases hx_spec with rfl | rfl | rfl
    · rfl
    · linarith
    · linarith
  have huniq : Unique {lam : ℝ // lam ∈ spectrum ℝ (motivatingK b₁ b₂) ∧ lam < 0} :=
    ⟨⟨⟨lam₀, hspec₀, hlam₀⟩⟩, heq⟩
  exact Nat.card_unique

/-- `motivatingK b₁ b₂` has exactly `2` positive eigenvalues when `b₁ ^ 2 + b₂ ^ 2 = 1` and
`0 < b₁`, `0 < b₂`. -/
theorem card_pos_spectrum_motivatingK {b₁ b₂ : ℝ} (hb : b₁ ^ 2 + b₂ ^ 2 = 1) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) :
    Nat.card {lam : ℝ // lam ∈ spectrum ℝ (motivatingK b₁ b₂) ∧ 0 < lam} = 2 := by
  obtain ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁_pos, _, _, hlam₁_lt, hlam₂, _, hspec₁, hspec₂, hset⟩ :=
    exists_roots_motivatingK hb hb₁ hb₂
  have hne : lam₂ ≠ lam₁ := by linarith
  let e : {lam : ℝ // lam ∈ spectrum ℝ (motivatingK b₁ b₂) ∧ 0 < lam} ≃ Bool :=
    { toFun := fun x ↦ decide (x.1 = lam₁)
      invFun := fun b ↦
        if b then ⟨lam₁, hspec₁, hlam₁_pos⟩ else ⟨lam₂, hspec₂, by linarith⟩
      left_inv := by
        rintro ⟨x, hx_spec, hx_pos⟩
        rw [hset] at hx_spec
        rcases hx_spec with rfl | rfl | rfl
        · exfalso; linarith
        · simp
        · simp [hne]
      right_inv := by
        rintro (_ | _)
        · simp [hne]
        · simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The smallest positive eigenvalue of `motivatingK (Real.sqrt (1 - b₂ ^ 2)) b₂` as a function of
the parameter `b₂ ∈ (0, 1)`. -/
noncomputable def motivatingMinPosEig (b₂ : ℝ) : ℝ :=
  sInf {lam ∈ spectrum ℝ (motivatingK (Real.sqrt (1 - b₂ ^ 2)) b₂) | 0 < lam}

/-- Definitional unfolding of `Matrix.motivatingMinPosEig`. -/
theorem motivatingMinPosEig_def (b₂ : ℝ) :
    motivatingMinPosEig b₂ =
      sInf {lam ∈ spectrum ℝ (motivatingK (Real.sqrt (1 - b₂ ^ 2)) b₂) | 0 < lam} := by
  rfl

private lemma motivatingMinPosEig_spec_and_bounds {b₂ : ℝ} (hb₂ : b₂ ∈ Set.Ioo (0 : ℝ) 1) :
    motivatingMinPosEig b₂ ∈ spectrum ℝ (motivatingK (Real.sqrt (1 - b₂ ^ 2)) b₂) ∧
      1 - Real.sqrt (1 - b₂ ^ 2) < motivatingMinPosEig b₂ ∧
      motivatingMinPosEig b₂ < b₂ ^ 2 ∧
      0 < motivatingMinPosEig b₂ ∧
      motivatingMinPosEig b₂ < 1 := by
  have hb₁ : 0 < Real.sqrt (1 - b₂ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hb₂.1, hb₂.2])
  have hb : Real.sqrt (1 - b₂ ^ 2) ^ 2 + b₂ ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [hb₂.1, hb₂.2])]
    ring
  obtain ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁_pos, hlam₁_lt, hlam₁_gt, hlam₁_lt1, hlam₂,
    _, hspec₁, _, hset⟩ := exists_roots_motivatingK hb hb₁ hb₂.1
  have hpos_set :
      {lam ∈ spectrum ℝ (motivatingK (Real.sqrt (1 - b₂ ^ 2)) b₂) | 0 < lam} = {lam₁, lam₂} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hset]
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      · exfalso; linarith
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hlam₁_pos⟩
      · exact ⟨Or.inr (Or.inr rfl), by linarith⟩
  have hval : motivatingMinPosEig b₂ = lam₁ := by
    rw [motivatingMinPosEig_def, hpos_set]
    refine le_antisymm (csInf_le ⟨0, ?_⟩ (Set.mem_insert lam₁ _))
      (le_csInf (Set.insert_nonempty _ _) ?_)
    · rintro y (rfl | rfl) <;> linarith
    · rintro y (rfl | rfl) <;> linarith
  rw [hval]
  exact ⟨hspec₁, hlam₁_gt, hlam₁_lt, hlam₁_pos, hlam₁_lt1⟩

/-- For `b₂ ∈ Set.Ioo 0 1`, `motivatingMinPosEig b₂` belongs to
`spectrum ℝ (motivatingK (Real.sqrt (1 - b₂ ^ 2)) b₂)`. -/
theorem motivatingMinPosEig_mem_spectrum {b₂ : ℝ} (hb₂ : b₂ ∈ Set.Ioo (0 : ℝ) 1) :
    motivatingMinPosEig b₂ ∈ spectrum ℝ (motivatingK (Real.sqrt (1 - b₂ ^ 2)) b₂) :=
  (motivatingMinPosEig_spec_and_bounds hb₂).1

/-- For `b₂ ∈ Set.Ioo 0 1`, `motivatingMinPosEig b₂` satisfies
`1 - Real.sqrt (1 - b₂ ^ 2) < motivatingMinPosEig b₂ < b₂ ^ 2` and
`0 < motivatingMinPosEig b₂ < 1`. -/
theorem motivatingMinPosEig_bounds {b₂ : ℝ} (hb₂ : b₂ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - Real.sqrt (1 - b₂ ^ 2) < motivatingMinPosEig b₂ ∧
      motivatingMinPosEig b₂ < b₂ ^ 2 ∧
      0 < motivatingMinPosEig b₂ ∧
      motivatingMinPosEig b₂ < 1 :=
  (motivatingMinPosEig_spec_and_bounds hb₂).2

/-- As `b₂ → 0⁺`, the smaller positive eigenvalue `motivatingMinPosEig b₂` approaches `0`. -/
theorem tendsto_motivatingMinPosEig_nhdsGT_zero :
    Tendsto motivatingMinPosEig (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with b₂ hb₂
    exact (motivatingMinPosEig_bounds hb₂).2.2.1.le
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with b₂ hb₂
    exact (motivatingMinPosEig_bounds hb₂).2.1.le

/-- As `b₂ → 1⁻`, the smaller positive eigenvalue `motivatingMinPosEig b₂` approaches `1`. -/
theorem tendsto_motivatingMinPosEig_nhdsLT_one :
    Tendsto motivatingMinPosEig (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hlim : Tendsto (fun b₂ : ℝ ↦ 1 - Real.sqrt (1 - b₂ ^ 2)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hcont : Continuous (fun b₂ : ℝ ↦ 1 - Real.sqrt (1 - b₂ ^ 2)) := by fun_prop
    have h0 : 1 - Real.sqrt (1 - (1 : ℝ) ^ 2) = 1 := by norm_num
    simpa [h0] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with b₂ hb₂
    exact (motivatingMinPosEig_bounds hb₂).1.le
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with b₂ hb₂
    exact (motivatingMinPosEig_bounds hb₂).2.2.2.le

end MotivatingExample

/-! ### 3. Augmented Inverse Difference Identity -/

section AugmentedInverseDiff

/-- If both `saddleBlockMatrix A B` and `augSaddleBlockMatrix A B W` are invertible, then
`(saddleBlockMatrix A B)⁻¹ = (augSaddleBlockMatrix A B W)⁻¹ + fromBlocks 0 0 0 W`. -/
theorem inv_saddleBlockMatrix_eq_inv_augSaddleBlockMatrix_add {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (W : Matrix m m ℝ) (hK : IsUnit (saddleBlockMatrix A B))
    (hKW : IsUnit (augSaddleBlockMatrix A B W)) :
    (saddleBlockMatrix A B)⁻¹ = (augSaddleBlockMatrix A B W)⁻¹ + fromBlocks 0 0 0 W := by
  set K := saddleBlockMatrix A B
  set KW := augSaddleBlockMatrix A B W
  set Δ : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromBlocks 0 0 0 W
  have hK_det : IsUnit K.det := (K.isUnit_iff_isUnit_det).mp hK
  have hKW_det : IsUnit KW.det := (KW.isUnit_iff_isUnit_det).mp hKW
  have hK_mul : K * K⁻¹ = 1 := mul_nonsing_inv K hK_det
  have hKW_eq : KW = K + K * Δ * K := by
    dsimp only [K, KW]
    rw [augSaddleBlockMatrix_def, saddleBlockMatrix_def, saddleBlockMatrix_def]
    simp only [Δ, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromBlocks_add, Matrix.mul_assoc]
  have hKΔ_eq : KW * Δ = K * Δ := by
    dsimp only [K, KW]
    rw [augSaddleBlockMatrix_def, saddleBlockMatrix_def, saddleBlockMatrix_def]
    simp only [Δ, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hright : KW * (K⁻¹ - Δ) = 1 := by
    calc KW * (K⁻¹ - Δ) = KW * K⁻¹ - KW * Δ := Matrix.mul_sub _ _ _
      _ = KW * K⁻¹ - K * Δ := by rw [hKΔ_eq]
      _ = (K + K * Δ * K) * K⁻¹ - K * Δ := by rw [hKW_eq]
      _ = K * K⁻¹ + K * Δ * (K * K⁻¹) - K * Δ := by
            rw [Matrix.add_mul, Matrix.mul_assoc (K * Δ) K K⁻¹]
      _ = 1 + K * Δ - K * Δ := by rw [hK_mul, Matrix.mul_one]
      _ = 1 := add_sub_cancel_right 1 (K * Δ)
  have hinv : KW⁻¹ = K⁻¹ - Δ := by
    calc KW⁻¹ = KW⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = KW⁻¹ * (KW * (K⁻¹ - Δ)) := by rw [hright]
      _ = (KW⁻¹ * KW) * (K⁻¹ - Δ) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (K⁻¹ - Δ) := by rw [nonsing_inv_mul KW hKW_det]
      _ = K⁻¹ - Δ := Matrix.one_mul _
  exact eq_add_of_sub_eq hinv.symm

end AugmentedInverseDiff

/-! ### 4. General Augmentation Lower Bound on Positive Eigenvalues -/

section TheoremWBound

private lemma saddleBlockMatrix_inv_of_posDef {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (AW : Matrix n n ℝ) (B : Matrix m n ℝ)
    (hB : B.HasFullRowRank) (hAW : AW.PosDef) :
    let SW := B * AW⁻¹ * Bᵀ
    (saddleBlockMatrix AW B)⁻¹ =
      fromBlocks (AW⁻¹ - AW⁻¹ * Bᵀ * SW⁻¹ * B * AW⁻¹) (AW⁻¹ * Bᵀ * SW⁻¹)
        (SW⁻¹ * B * AW⁻¹) (-SW⁻¹) := by
  intro SW
  have hKW : IsUnit (saddleBlockMatrix AW B) := by
    rw [saddleBlockMatrix_eq_stabilizedSaddleMatrix]
    exact isUnit_stabilizedSaddleMatrix_of_hasFullRowRank hAW PosSemidef.zero hB
  have hAW_det : IsUnit AW.det := (AW.isUnit_iff_isUnit_det).mp hAW.isUnit
  have hSW : SW.PosDef := by
    simpa only [SW, schurComplement1_def] using hAW.posDef_schurComplement1 hB
  have hSW_det : IsUnit SW.det := (SW.isUnit_iff_isUnit_det).mp hSW.isUnit
  have hAW_mul : AW * AW⁻¹ = 1 := mul_nonsing_inv AW hAW_det
  have hSW_mul : SW * SW⁻¹ = 1 := mul_nonsing_inv SW hSW_det
  have hprod : saddleBlockMatrix AW B *
      fromBlocks (AW⁻¹ - AW⁻¹ * Bᵀ * SW⁻¹ * B * AW⁻¹) (AW⁻¹ * Bᵀ * SW⁻¹)
        (SW⁻¹ * B * AW⁻¹) (-SW⁻¹) = 1 := by
    rw [saddleBlockMatrix_def, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_sub, Matrix.mul_assoc]
      rw [hAW_mul, ← Matrix.mul_assoc AW AW⁻¹ _, hAW_mul, Matrix.one_mul, sub_add_cancel]
    · simp only [Matrix.mul_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc AW AW⁻¹ _, hAW_mul, Matrix.one_mul, add_neg_cancel]
    · rw [Matrix.zero_mul, add_zero, Matrix.mul_sub]
      have hmid : B * (AW⁻¹ * Bᵀ * SW⁻¹ * B * AW⁻¹) = SW * SW⁻¹ * (B * AW⁻¹) := by
        simp only [SW, Matrix.mul_assoc]
      rw [hmid, hSW_mul, Matrix.one_mul, sub_self]
    · rw [Matrix.zero_mul, add_zero]
      have hmid : B * (AW⁻¹ * Bᵀ * SW⁻¹) = SW * SW⁻¹ := by
        simp only [SW, Matrix.mul_assoc]
      rw [hmid, hSW_mul]
  have hKW_det : IsUnit (saddleBlockMatrix AW B).det :=
    ((saddleBlockMatrix AW B).isUnit_iff_isUnit_det).mp hKW
  calc (saddleBlockMatrix AW B)⁻¹
      = (saddleBlockMatrix AW B)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (saddleBlockMatrix AW B)⁻¹ * (saddleBlockMatrix AW B * _) := by rw [hprod]
    _ = ((saddleBlockMatrix AW B)⁻¹ * saddleBlockMatrix AW B) * _ :=
        (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [nonsing_inv_mul _ hKW_det, Matrix.one_mul]

private lemma augSaddleBlockMatrix_inv_eq {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hB : B.HasFullRowRank) (hAW : (A + Bᵀ * W * B).PosDef) :
    let AW := A + Bᵀ * W * B
    let SW := B * AW⁻¹ * Bᵀ
    (augSaddleBlockMatrix A B W)⁻¹ =
      fromBlocks (AW⁻¹ - AW⁻¹ * Bᵀ * SW⁻¹ * B * AW⁻¹) (AW⁻¹ * Bᵀ * SW⁻¹)
        (SW⁻¹ * B * AW⁻¹) (-SW⁻¹) := by
  rw [augSaddleBlockMatrix_def]
  exact saddleBlockMatrix_inv_of_posDef (A + Bᵀ * W * B) B hB hAW

private lemma fromBlocks_sub_fromBlocks {n m R : Type*} [Sub R]
    (A₁ A₂ : Matrix n n R) (B₁ B₂ : Matrix n m R) (C₁ C₂ : Matrix m n R) (D₁ D₂ : Matrix m m R) :
    fromBlocks A₁ B₁ C₁ D₁ - fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (_ | _) (_ | _) <;> rfl

/-- **Explicit Schur-complement inverse formula**: under full row rank of `B`, invertibility of
`saddleBlockMatrix A B`, and positive definiteness of `A_W = A + Bᵀ * W * B`,
`(saddleBlockMatrix A B)⁻¹` equals
`fromBlocks (A_W⁻¹ - A_W⁻¹ * Bᵀ * S_W⁻¹ * B * A_W⁻¹) (A_W⁻¹ * Bᵀ * S_W⁻¹)`
`(S_W⁻¹ * B * A_W⁻¹) (-S_W⁻¹ + W)`. -/
theorem inv_saddleBlockMatrix_eq_schur_blocks {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    (hAW : (A + Bᵀ * W * B).PosDef) :
    let AW := A + Bᵀ * W * B
    let SW := B * AW⁻¹ * Bᵀ
    (saddleBlockMatrix A B)⁻¹ =
      fromBlocks (AW⁻¹ - AW⁻¹ * Bᵀ * SW⁻¹ * B * AW⁻¹) (AW⁻¹ * Bᵀ * SW⁻¹)
        (SW⁻¹ * B * AW⁻¹) (-SW⁻¹ + W) := by
  have hKW : IsUnit (augSaddleBlockMatrix A B W) := by
    rw [augSaddleBlockMatrix_def, saddleBlockMatrix_eq_stabilizedSaddleMatrix]
    exact isUnit_stabilizedSaddleMatrix_of_hasFullRowRank hAW PosSemidef.zero hB
  rw [inv_saddleBlockMatrix_eq_inv_augSaddleBlockMatrix_add A B W hK hKW,
    augSaddleBlockMatrix_inv_eq hB hAW, fromBlocks_add]
  simp only [add_zero]

/-- **Factored Schur-complement subtraction formula**: under the hypotheses of
`inv_saddleBlockMatrix_eq_schur_blocks`, `(saddleBlockMatrix A B)⁻¹` equals
`fromBlocks A_W⁻¹ 0 0 W - fromRows (A_W⁻¹ * Bᵀ) (-1) * S_W⁻¹ * fromCols (B * A_W⁻¹) (-1)`. -/
theorem inv_saddleBlockMatrix_eq_schur_sub {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    (hAW : (A + Bᵀ * W * B).PosDef) :
    let AW := A + Bᵀ * W * B
    let SW := B * AW⁻¹ * Bᵀ
    (saddleBlockMatrix A B)⁻¹ =
      fromBlocks AW⁻¹ 0 0 W -
        fromRows (AW⁻¹ * Bᵀ) (-1 : Matrix m m ℝ) * SW⁻¹ *
          fromCols (B * AW⁻¹) (-1 : Matrix m m ℝ) := by
  intro AW SW
  rw [inv_saddleBlockMatrix_eq_schur_blocks hB hK hAW, fromRows_mul, fromRows_mul_fromCols,
    fromBlocks_sub_fromBlocks]
  dsimp only [AW, SW]
  congr 1
  · simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_neg, Matrix.mul_one, zero_sub, neg_neg]
  · simp only [Matrix.neg_mul, Matrix.one_mul, zero_sub, neg_neg, Matrix.mul_assoc]
  · simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, neg_neg,
      sub_eq_neg_add]

/-- **Quadratic-form domination**: when `B` has full row rank, `saddleBlockMatrix A B` is
invertible, and `A + Bᵀ * W * B` is positive definite,
`z ⬝ᵥ (saddleBlockMatrix A B)⁻¹ *ᵥ z ≤ z ⬝ᵥ fromBlocks (A + Bᵀ * W * B)⁻¹ 0 0 W *ᵥ z` for all
`z : n ⊕ m → ℝ`. -/
theorem dotProduct_inv_saddleBlockMatrix_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    (hAW : (A + Bᵀ * W * B).PosDef) (z : n ⊕ m → ℝ) :
    z ⬝ᵥ (saddleBlockMatrix A B)⁻¹ *ᵥ z ≤
      z ⬝ᵥ fromBlocks (A + Bᵀ * W * B)⁻¹ 0 0 W *ᵥ z := by
  set AW := A + Bᵀ * W * B
  set SW := B * AW⁻¹ * Bᵀ
  set M : Matrix m (n ⊕ m) ℝ := fromCols (B * AW⁻¹) (-1 : Matrix m m ℝ)
  have hAW_inv_symm : (AW⁻¹)ᵀ = AW⁻¹ := hAW.inv.isHermitian.eq
  have hM_trans : Mᵀ = fromRows (AW⁻¹ * Bᵀ) (-1 : Matrix m m ℝ) := by
    rw [show M = fromCols (B * AW⁻¹) (-1 : Matrix m m ℝ) from rfl, transpose_fromCols,
      transpose_mul, hAW_inv_symm, transpose_neg, transpose_one]
  have hSW_pd : SW.PosDef := by
    simpa only [SW, schurComplement1_def] using hAW.posDef_schurComplement1 hB
  have hsub_psd : (Mᵀ * SW⁻¹ * M).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hSW_pd.inv.posSemidef.conjTranspose_mul_mul_same M
  have hsub_nn : 0 ≤ z ⬝ᵥ (Mᵀ * SW⁻¹ * M) *ᵥ z := by
    simpa only [star_trivial] using hsub_psd.dotProduct_mulVec_nonneg z
  have hinv_eq := inv_saddleBlockMatrix_eq_schur_sub hB hK hAW
  dsimp only at hinv_eq
  rw [hinv_eq, sub_mulVec, dotProduct_sub, ← hM_trans]
  linarith

/-- If `A` and `W` are positive semidefinite, then `A + Bᵀ * W * B` is positive semidefinite. -/
theorem PosSemidef.add_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    {A : Matrix n n ℝ} {W : Matrix m m ℝ} (hA : A.PosSemidef) (hW : W.PosSemidef)
    (B : Matrix m n ℝ) : (A + Bᵀ * W * B).PosSemidef := by
  have hBWB : (Bᵀ * W * B).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hW.conjTranspose_mul_mul_same B
  exact hA.add hBWB

/-- If `A` is positive semidefinite, `B` has full row rank, `saddleBlockMatrix A B` is invertible,
and `0 < γ`, then `A + γ • (Bᵀ * B)` is positive definite. -/
theorem PosSemidef.posDef_add_smul_transpose_mul {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} (hA : A.PosSemidef)
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B)) {γ : ℝ} (hγ : 0 < γ) :
    (A + γ • (Bᵀ * B)).PosDef := by
  have hBWB : (Bᵀ * B).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  have hPSD : (A + γ • (Bᵀ * B)).PosSemidef := hA.add (hBWB.smul hγ.le)
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hPSD.isHermitian, fun x hx ↦ ?_⟩
  have h1 : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x
  have h2 : 0 ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := dotProduct_self_nn (B *ᵥ x)
  have hquad : star x ⬝ᵥ ((A + γ • (Bᵀ * B)) *ᵥ x) =
      x ⬝ᵥ (A *ᵥ x) + γ * ((B *ᵥ x) ⬝ᵥ (B *ᵥ x)) := by
    simp only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hquad]
  refine lt_of_le_of_ne (add_nonneg h1 (mul_nonneg hγ.le h2)) fun heq ↦ hx ?_
  have hAx0 : A *ᵥ x = 0 := by
    apply hA.dotProduct_mulVec_zero_iff.mp
    simpa only [star_trivial] using (show x ⬝ᵥ (A *ᵥ x) = 0 by nlinarith)
  have hBx0 : B *ᵥ x = 0 := by
    apply dotProduct_star_self_eq_zero.mp
    simpa only [star_trivial] using (show (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = 0 by nlinarith)
  have hdisj := (PosSemidef.isUnit_saddleBlockMatrix_iff_disjoint_ker hA hB).mp hK
  rw [disjoint_iff, Submodule.eq_bot_iff] at hdisj
  have hmem : WithLp.toLp 2 x ∈ kerSubspace A ⊓ kerSubspace B :=
    Submodule.mem_inf.mpr ⟨mem_kerSubspace_iff_mulVec.mpr hAx0,
      mem_kerSubspace_iff_mulVec.mpr hBx0⟩
  exact congrArg (WithLp.ofLp (p := 2)) (hdisj _ hmem)

private lemma pos_eigenvalue_ge_min_core
    {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    (hW : W.PosSemidef) (hWne : W ≠ 0) (hAW : (A + Bᵀ * W * B).PosDef) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (saddleBlockMatrix A B)) (hpos : 0 < lam) :
    min hAW.isHermitian.minEigenvalue (hW.isHermitian.maxEigenvalue)⁻¹ ≤ lam := by
  have hK_herm := isHermitian_saddleBlockMatrix hA.isHermitian B
  obtain ⟨_, hinv_spec⟩ := IsHermitian.inv_mem_spectrum_of_isUnit hK_herm hK hlam
  have hK_inv_herm : ((saddleBlockMatrix A B)⁻¹).IsHermitian := by
    rw [isHermitian_iff_isSymm, Matrix.IsSymm, transpose_nonsing_inv,
      (isHermitian_iff_isSymm.mp hK_herm).eq]
  obtain ⟨z, hz_ne, hz_eig⟩ :=
    (IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul hK_inv_herm).mp hinv_spec
  set x : n → ℝ := z ∘ Sum.inl
  set y : m → ℝ := z ∘ Sum.inr
  have hz_eq : Sum.elim x y = z := Sum.elim_comp_inl_inr z
  have hzz_pos : 0 < z ⬝ᵥ z := dotProduct_self_pos_of_ne_zero hz_ne
  have hdot_inv : z ⬝ᵥ (saddleBlockMatrix A B)⁻¹ *ᵥ z = lam⁻¹ * (z ⬝ᵥ z) := by
    rw [hz_eig, dotProduct_smul, smul_eq_mul]
  have hdot_diag : z ⬝ᵥ fromBlocks (A + Bᵀ * W * B)⁻¹ 0 0 W *ᵥ z =
      x ⬝ᵥ (A + Bᵀ * W * B)⁻¹ *ᵥ x + y ⬝ᵥ W *ᵥ y := by
    rw [← hz_eq, fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      dotProduct_sumElim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hzz_split : z ⬝ᵥ z = x ⬝ᵥ x + y ⬝ᵥ y := by
    rw [← hz_eq, dotProduct_sumElim]
  have hAW_bound := (hAW.inv_dotProduct_bounds x).2
  have hW_bound := hW.isHermitian.dotProduct_le_maxEigenvalue_mul y
  set M := max hAW.isHermitian.minEigenvalue⁻¹ hW.isHermitian.maxEigenvalue
  have hdiag_le : z ⬝ᵥ fromBlocks (A + Bᵀ * W * B)⁻¹ 0 0 W *ᵥ z ≤ M * (z ⬝ᵥ z) := by
    rw [hdot_diag, hzz_split, mul_add]
    exact add_le_add
      (hAW_bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (dotProduct_self_nn x)))
      (hW_bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (dotProduct_self_nn y)))
  have hlam_inv_le : lam⁻¹ ≤ M := by
    have hle := (dotProduct_inv_saddleBlockMatrix_le hB hK hAW z).trans hdiag_le
    rw [hdot_inv] at hle
    exact le_of_mul_le_mul_right hle hzz_pos
  have ha_pos : 0 < hAW.isHermitian.minEigenvalue := hAW.minEigenvalue_pos
  have hb_pos : 0 < hW.isHermitian.maxEigenvalue := by
    rw [← hW.l2_opNorm_eq_maxEigenvalue]
    exact norm_pos_iff.mpr hWne
  rcases le_max_iff.mp hlam_inv_le with h1 | h2
  · have hle : hAW.isHermitian.minEigenvalue ≤ lam := by
      have := inv_anti₀ (inv_pos.mpr hpos) h1
      simpa only [inv_inv] using this
    exact (min_le_left _ _).trans hle
  · have hle : (hW.isHermitian.maxEigenvalue)⁻¹ ≤ lam := by
      have := inv_anti₀ (inv_pos.mpr hpos) h2
      simpa only [inv_inv] using this
    exact (min_le_right _ _).trans hle

/-- **General augmentation lower bound (paper form)**: when `A` is singular positive semidefinite,
`B` has full row rank, `saddleBlockMatrix A B` is invertible, `W` is positive semidefinite, and
`A_W = A + Bᵀ * W * B` is positive definite, every positive eigenvalue `lam` of
`saddleBlockMatrix A B` satisfies `min μ_min(A_W) (μ_max(W)⁻¹) ≤ lam`. -/
theorem PosSemidef.pos_eigenvalue_ge_min_of_aug_posDef {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m] [Nonempty m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {W : Matrix m m ℝ} (hA : A.PosSemidef) (hA_sing : ¬ IsUnit A) (hB : B.HasFullRowRank)
    (hK : IsUnit (saddleBlockMatrix A B)) (hW : W.PosSemidef)
    (hAW : (A + Bᵀ * W * B).PosDef) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (saddleBlockMatrix A B)) (hpos : 0 < lam) :
    min hAW.isHermitian.minEigenvalue (hW.isHermitian.maxEigenvalue)⁻¹ ≤ lam :=
  pos_eigenvalue_ge_min_core hA hB hK hW
    (ne_zero_of_not_isUnit_of_posDef_add_transpose_mul hA_sing hAW).1 hAW hlam hpos

/-- **General augmentation lower bound (general positive-semidefinite form)**: when `A` and
`W ≠ 0` are positive semidefinite, `B` has full row rank, and `saddleBlockMatrix A B` is
invertible, every positive eigenvalue `lam` of `saddleBlockMatrix A B` satisfies
`min μ_min(A + Bᵀ * W * B) (μ_max(W)⁻¹) ≤ lam`. -/
theorem PosSemidef.pos_eigenvalue_ge_min_of_posSemidef_aug {n m : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m] [Nonempty m] {A : Matrix n n ℝ}
    {B : Matrix m n ℝ} {W : Matrix m m ℝ} (hA : A.PosSemidef) (hB : B.HasFullRowRank)
    (hK : IsUnit (saddleBlockMatrix A B)) (hW : W.PosSemidef) (hWne : W ≠ 0) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (saddleBlockMatrix A B)) (hpos : 0 < lam) :
    min (PosSemidef.add_transpose_mul_mul hA hW B).isHermitian.minEigenvalue
      (hW.isHermitian.maxEigenvalue)⁻¹ ≤ lam := by
  by_cases hAW : (A + Bᵀ * W * B).PosDef
  · exact pos_eigenvalue_ge_min_core hA hB hK hW hWne hAW hlam hpos
  · have hmin_nonpos :
        (PosSemidef.add_transpose_mul_mul hA hW B).isHermitian.minEigenvalue ≤ 0 := by
      by_contra! hgt
      exact hAW
        ((PosSemidef.add_transpose_mul_mul hA hW B).isHermitian.posDef_iff_minEigenvalue_pos.mpr
          hgt)
    exact (min_le_left _ _).trans (hmin_nonpos.trans hpos.le)

/-- **Scalar augmentation specialization (`W = γ • 1`)**: when `A` is positive semidefinite, `B`
has full row rank, `saddleBlockMatrix A B` is invertible, and `0 < γ`, every positive eigenvalue
`lam` of `saddleBlockMatrix A B` satisfies `min μ_min(A + γ • (Bᵀ * B)) γ⁻¹ ≤ lam`. -/
theorem PosSemidef.pos_eigenvalue_ge_min_smul_one {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m] [Nonempty m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    {γ : ℝ} (hγ : 0 < γ) {lam : ℝ} (hlam : lam ∈ spectrum ℝ (saddleBlockMatrix A B))
    (hpos : 0 < lam) :
    min (PosSemidef.posDef_add_smul_transpose_mul hA hB hK hγ).isHermitian.minEigenvalue γ⁻¹ ≤
      lam := by
  set W : Matrix m m ℝ := γ • (1 : Matrix m m ℝ)
  have hW : W.PosSemidef := PosSemidef.one.smul hγ.le
  have hWne : W ≠ 0 := by
    intro h0
    obtain ⟨j⟩ := ‹Nonempty m›
    have hj := congrFun (congrFun h0 j) j
    simp only [W, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at hj
    exact hγ.ne' hj
  have hAW_eq : A + Bᵀ * W * B = A + γ • (Bᵀ * B) := by
    simp only [W, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hAW : (A + Bᵀ * W * B).PosDef := by
    rw [hAW_eq]
    exact PosSemidef.posDef_add_smul_transpose_mul hA hB hK hγ
  have hW_max : hW.isHermitian.maxEigenvalue = γ := by
    rw [← hW.l2_opNorm_eq_maxEigenvalue]
    have h1 : ‖(1 : Matrix m m ℝ)‖ = 1 := by
      rw [(PosDef.one : (1 : Matrix m m ℝ).PosDef).posSemidef.l2_opNorm_eq_maxEigenvalue,
        IsHermitian.maxEigenvalue_one]
    rw [show W = γ • (1 : Matrix m m ℝ) from rfl, norm_smul, Real.norm_of_nonneg hγ.le, h1, mul_one]
  have hbound := pos_eigenvalue_ge_min_core hA hB hK hW hWne hAW hlam hpos
  rwa [IsHermitian.minEigenvalue_congr hAW_eq _ _, hW_max] at hbound

end TheoremWBound

end Papers.arxiv_2205_15430
