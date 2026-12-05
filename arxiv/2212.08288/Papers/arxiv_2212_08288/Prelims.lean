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

public import Papers.arxiv_2212_08288.Defs

/-!
# Literature Matrix Preliminaries for `arxiv-2212.08288`

Formalizes the Section 1 and Section 3 literature matrix inequalities under standard Lean axioms:
Bourin–Lee's unitary block decomposition (`[2, Lemma 3.4]`), norm bounds `\eqref{8}`, Hiroshima
`\eqref{9}`, Tao `[8]`, Kittaneh's block-positivity equivalence (`[12, Lemma 1]`), Furuta's mixed
Cauchy–Schwarz inequality (`[14]`), and the product norm identity `‖|T| * |T^*|‖ = ‖T^2‖`.

## Main declarations

* `Papers.arxiv_2212_08288.posSemidef_of_re_dotProduct_nonneg`
* `Papers.arxiv_2212_08288.posSemidef_fromBlocks_eq_unitary_sum`: Bourin–Lee `[2, Lemma 3.4]`
* `Papers.arxiv_2212_08288.l2_opNorm_fromBlocks_le_add`: `\eqref{8}`
* `Papers.arxiv_2212_08288.l2_opNorm_fromBlocks_le_add_of_isHermitian`: Hiroshima `\eqref{9}`
* `Papers.arxiv_2212_08288.two_mul_l2_opNorm_le_fromBlocks`: Tao `[8]`
* `Papers.arxiv_2212_08288.posSemidef_fromBlocks_iff_inner`: Kittaneh `[12, Lemma 1]`
* `Papers.arxiv_2212_08288.furuta_mixed_cauchy_schwarz`: Furuta `[14]`
* `Papers.arxiv_2212_08288.norm_abs_mul_abs_conjTranspose_eq_norm_sq`

## Source correspondence

Section 1 (`\eqref{8}`, `\eqref{9}`, `[2, Lemma 3.4]`), Remark (`main.tex:460-487`), and
Section 3 (`[12, Lemma 1]`, `[14]`) of *Further Properties of PPT and Hyponormal Matrices*
(`arXiv:2212.08288v1`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Finset Filter Set
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2212_08288

section BlockNormPrelims

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma posSemidef_diagonal_ofReal' {m : Type*} [DecidableEq m] {f : m → ℝ}
    (hf : ∀ i, 0 ≤ f i) : (Matrix.diagonal fun i ↦ (f i : ℂ)).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr ⟨hf i, (Complex.ofReal_im (f i)).symm⟩

private lemma rpow_diagonal_ofReal' {m : Type*} [Fintype m] [DecidableEq m] {d : m → ℝ}
    (hd : ∀ i, 0 ≤ d i) (t : ℝ) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)) ^ t = Matrix.diagonal fun i ↦ ((d i ^ t : ℝ) : ℂ) := by
  simpa using Matrix.rpow_diagonal_ofReal (𝕜 := ℂ) hd t

omit [DecidableEq n] in
/-- A Hermitian complex matrix is positive semidefinite if `Re (star v ⬝ᵥ M *ᵥ v) ≥ 0` for all
vectors `v`. -/
theorem posSemidef_of_re_dotProduct_nonneg {m : Type*} [Fintype m] {M : Matrix m m ℂ}
    (hM : M.IsHermitian) (hre : ∀ v : m → ℂ, 0 ≤ RCLike.re (star v ⬝ᵥ (M *ᵥ v))) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM, fun v ↦ ?_⟩
  have hstar : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    calc star (star v ⬝ᵥ (M *ᵥ v)) = star (M *ᵥ v) ⬝ᵥ v := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
      _ = (star v ᵥ* Mᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (M *ᵥ v) := by rw [hM.eq, Matrix.dotProduct_mulVec]
  have him : (star v ⬝ᵥ (M *ᵥ v)).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa only [Complex.star_def] using hstar)
  exact Complex.nonneg_iff.mpr ⟨by simpa only [RCLike.re_to_complex] using hre v, him.symm⟩

/-- Bourin–Lee unitary decomposition `[2, Lemma 3.4]`: any positive semidefinite `2 × 2` block
matrix `Matrix.fromBlocks A Xᴴ X B` equals
`U * fromBlocks A 0 0 0 * Uᴴ + V * fromBlocks 0 0 0 B * Vᴴ`
for some unitaries `U, V ∈ Matrix.unitaryGroup (n ⊕ n) ℂ`. -/
theorem posSemidef_fromBlocks_eq_unitary_sum {A B X : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks A Xᴴ X B).PosSemidef) :
    ∃ U ∈ Matrix.unitaryGroup (n ⊕ n) ℂ, ∃ V ∈ Matrix.unitaryGroup (n ⊕ n) ℂ,
      Matrix.fromBlocks A Xᴴ X B =
        U * Matrix.fromBlocks A 0 0 0 * Uᴴ + V * Matrix.fromBlocks 0 0 0 B * Vᴴ := by
  let M : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks A Xᴴ X B
  let K : Matrix (n ⊕ n) (n ⊕ n) ℂ := CFC.sqrt M
  have hK_psd : K.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hK_sq : K * K = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  let P₁ : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 1 0 0 0
  let P₂ : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 0 0 1
  have hP₁h : P₁ᴴ = P₁ := by
    rw [show P₁ = Matrix.fromBlocks 1 0 0 0 from rfl, Matrix.fromBlocks_conjTranspose]
    simp
  have hP₂h : P₂ᴴ = P₂ := by
    rw [show P₂ = Matrix.fromBlocks 0 0 0 1 from rfl, Matrix.fromBlocks_conjTranspose]
    simp
  have hP_sum : P₁ * P₁ᴴ + P₂ * P₂ᴴ = 1 := by
    rw [hP₁h, hP₂h, show P₁ = Matrix.fromBlocks 1 0 0 0 from rfl,
      show P₂ = Matrix.fromBlocks 0 0 0 1 from rfl, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp [Matrix.fromBlocks_one]
  let Z₁ : Matrix (n ⊕ n) (n ⊕ n) ℂ := K * P₁
  let Z₂ : Matrix (n ⊕ n) (n ⊕ n) ℂ := K * P₂
  have hZ₁_prod : Z₁ᴴ * Z₁ = Matrix.fromBlocks A 0 0 0 := by
    calc Z₁ᴴ * Z₁ = P₁ᴴ * (Kᴴ * K) * P₁ := by simp [Z₁, Matrix.mul_assoc]
      _ = P₁ * M * P₁ := by rw [hP₁h, hK_psd.isHermitian.eq, hK_sq]
      _ = Matrix.fromBlocks A 0 0 0 := by
        simp [P₁, M, Matrix.fromBlocks_multiply]
  have hZ₂_prod : Z₂ᴴ * Z₂ = Matrix.fromBlocks 0 0 0 B := by
    calc Z₂ᴴ * Z₂ = P₂ᴴ * (Kᴴ * K) * P₂ := by simp [Z₂, Matrix.mul_assoc]
      _ = P₂ * M * P₂ := by rw [hP₂h, hK_psd.isHermitian.eq, hK_sq]
      _ = Matrix.fromBlocks 0 0 0 B := by
        simp [P₂, M, Matrix.fromBlocks_multiply]
  obtain ⟨U, hU, hZ₁U⟩ := exists_unitary_polar_decomp Z₁
  obtain ⟨V, hV, hZ₂V⟩ := exists_unitary_polar_decomp Z₂
  have hU_term : Z₁ * Z₁ᴴ = U * Matrix.fromBlocks A 0 0 0 * Uᴴ := by
    have hS₁ : (CFC.sqrt (Z₁ᴴ * Z₁)).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    calc Z₁ * Z₁ᴴ = (U * CFC.sqrt (Z₁ᴴ * Z₁)) * (U * CFC.sqrt (Z₁ᴴ * Z₁))ᴴ := by rw [← hZ₁U]
      _ = U * (CFC.sqrt (Z₁ᴴ * Z₁) * CFC.sqrt (Z₁ᴴ * Z₁)) * Uᴴ := by
        rw [Matrix.conjTranspose_mul U (CFC.sqrt (Z₁ᴴ * Z₁)), hS₁.eq]
        simp only [Matrix.mul_assoc]
      _ = U * (Z₁ᴴ * Z₁) * Uᴴ := by
        rw [CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self Z₁).nonneg]
      _ = U * Matrix.fromBlocks A 0 0 0 * Uᴴ := by rw [hZ₁_prod]
  have hV_term : Z₂ * Z₂ᴴ = V * Matrix.fromBlocks 0 0 0 B * Vᴴ := by
    have hS₂ : (CFC.sqrt (Z₂ᴴ * Z₂)).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    calc Z₂ * Z₂ᴴ = (V * CFC.sqrt (Z₂ᴴ * Z₂)) * (V * CFC.sqrt (Z₂ᴴ * Z₂))ᴴ := by rw [← hZ₂V]
      _ = V * (CFC.sqrt (Z₂ᴴ * Z₂) * CFC.sqrt (Z₂ᴴ * Z₂)) * Vᴴ := by
        rw [Matrix.conjTranspose_mul V (CFC.sqrt (Z₂ᴴ * Z₂)), hS₂.eq]
        simp only [Matrix.mul_assoc]
      _ = V * (Z₂ᴴ * Z₂) * Vᴴ := by
        rw [CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self Z₂).nonneg]
      _ = V * Matrix.fromBlocks 0 0 0 B * Vᴴ := by rw [hZ₂_prod]
  refine ⟨U, hU, V, hV, ?_⟩
  rw [← hU_term, ← hV_term]
  calc M = K * 1 * Kᴴ := by rw [hK_psd.isHermitian.eq, Matrix.mul_one, hK_sq]
    _ = K * (P₁ * P₁ᴴ + P₂ * P₂ᴴ) * Kᴴ := by rw [hP_sum]
    _ = Z₁ * Z₁ᴴ + Z₂ * Z₂ᴴ := by
      simp only [Z₁, Z₂, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]

/-- Norm bound `\eqref{8}`: `‖fromBlocks A Xᴴ X B‖ ≤ ‖A‖ + ‖B‖` for any positive semidefinite
block matrix. -/
theorem l2_opNorm_fromBlocks_le_add {A B X : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks A Xᴴ X B).PosSemidef) :
    ‖Matrix.fromBlocks A Xᴴ X B‖ ≤ ‖A‖ + ‖B‖ := by
  obtain ⟨U, hU, V, hV, heq⟩ := posSemidef_fromBlocks_eq_unitary_sum hM
  rw [heq]
  calc ‖U * Matrix.fromBlocks A 0 0 0 * Uᴴ + V * Matrix.fromBlocks 0 0 0 B * Vᴴ‖
      ≤ ‖U * Matrix.fromBlocks A 0 0 0 * Uᴴ‖ + ‖V * Matrix.fromBlocks 0 0 0 B * Vᴴ‖ :=
        norm_add_le _ _
    _ = ‖Matrix.fromBlocks A (0 : Matrix n n ℂ) 0 0‖ +
          ‖Matrix.fromBlocks (0 : Matrix n n ℂ) 0 0 B‖ := by
        rw [l2_opNorm_unitary_conj hU, l2_opNorm_unitary_conj hV]
    _ = ‖A‖ + ‖B‖ := by
        rw [l2_opNorm_fromBlocks_diag_eq, l2_opNorm_fromBlocks_diag_eq]
        simp

/-- Hiroshima's norm inequality `\eqref{9}`: if `Matrix.fromBlocks A X X B` is positive semidefinite
with `X` Hermitian, then `‖Matrix.fromBlocks A X X B‖ ≤ ‖A + B‖`. -/
theorem l2_opNorm_fromBlocks_le_add_of_isHermitian {A B X : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks A X X B).PosSemidef) :
    ‖Matrix.fromBlocks A X X B‖ ≤ ‖A + B‖ := by
  let K : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 1 (-1) 0
  have hKh : Kᴴ = Matrix.fromBlocks 0 (-1) 1 0 := by
    rw [Matrix.fromBlocks_conjTranspose]
    simp
  have hKM : K * Matrix.fromBlocks A X X B * Kᴴ = Matrix.fromBlocks B (-X) (-X) A := by
    rw [hKh, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hKM_psd : (K * Matrix.fromBlocks A X X B * Kᴴ).PosSemidef :=
    hM.mul_mul_conjTranspose_same K
  have hsum : Matrix.fromBlocks A X X B + K * Matrix.fromBlocks A X X B * Kᴴ =
      Matrix.fromBlocks (A + B) 0 0 (A + B) := by
    rw [hKM, Matrix.fromBlocks_add]
    simp [add_comm]
  have hle : Matrix.fromBlocks A X X B ≤ Matrix.fromBlocks (A + B) 0 0 (A + B) := by
    rw [Matrix.le_iff, ← hsum, add_sub_cancel_left]
    exact hKM_psd
  calc ‖Matrix.fromBlocks A X X B‖
      ≤ ‖Matrix.fromBlocks (A + B) (0 : Matrix n n ℂ) 0 (A + B)‖ := l2_opNorm_le_of_le hM hle
    _ = ‖A + B‖ := by rw [l2_opNorm_fromBlocks_diag_eq, max_self]

/-- Tao's off-diagonal norm bound `[8]`: if `Matrix.fromBlocks A Xᴴ X B` is positive semidefinite,
then `2 * ‖X‖ ≤ ‖Matrix.fromBlocks A Xᴴ X B‖`. -/
theorem two_mul_l2_opNorm_le_fromBlocks {A B X : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks A Xᴴ X B).PosSemidef) :
    2 * ‖X‖ ≤ ‖Matrix.fromBlocks A Xᴴ X B‖ := by
  let M : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks A Xᴴ X B
  have hnormM_nonneg : 0 ≤ (2⁻¹ : ℝ) * ‖M‖ := mul_nonneg (by norm_num) (norm_nonneg M)
  have hclm : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) X‖ ≤
      (2⁻¹ : ℝ) * ‖M‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hnormM_nonneg fun x ↦ ?_
    let y : EuclideanSpace ℂ n :=
      (EuclideanSpace.equiv n ℂ).symm (X *ᵥ x.ofLp)
    have hy_norm : ‖y‖ = ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) X x‖ := rfl
    rw [← hy_norm]
    by_cases hx0 : ‖x‖ = 0
    · have hx : x = 0 := norm_eq_zero.mp hx0
      have hy0 : y = 0 := by simp [y, hx]
      simp [hy0, hx0]
    · by_cases hy0 : ‖y‖ = 0
      · rw [hy0]; exact mul_nonneg hnormM_nonneg (norm_nonneg x)
      · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
        have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
        let u : n → ℂ := ‖y‖ • x.ofLp
        let w : n → ℂ := ‖x‖ • y.ofLp
        let vp : EuclideanSpace ℂ (n ⊕ n) := WithLp.toLp 2 (Sum.elim u w)
        let vm : EuclideanSpace ℂ (n ⊕ n) := WithLp.toLp 2 (Sum.elim u (-w))
        have hvp_sq : ‖vp‖ ^ 2 = 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
          have h1 : ∑ i, ‖u i‖ ^ 2 = ‖y‖ ^ 2 * ‖x‖ ^ 2 := by
            simp only [u, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (norm_nonneg y), mul_pow, ← Finset.mul_sum]
            rw [← EuclideanSpace.norm_sq_eq]
          have h2 : ∑ i, ‖w i‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
            simp only [w, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (norm_nonneg x), mul_pow, ← Finset.mul_sum]
            rw [← EuclideanSpace.norm_sq_eq]
          conv_lhs =>
            simp only [vp, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Sum.elim_inl,
              Sum.elim_inr]
          rw [h1, h2]
          ring
        have hqp : RCLike.re (star vp.ofLp ⬝ᵥ M *ᵥ vp.ofLp) -
            RCLike.re (star vm.ofLp ⬝ᵥ M *ᵥ vm.ofLp) =
            4 * (‖x‖ * ‖y‖ ^ 3) := by
          have h_cross : star w ⬝ᵥ (X *ᵥ u) = ((‖x‖ * ‖y‖ ^ 3 : ℝ) : ℂ) := by
            have hyy : star y.ofLp ⬝ᵥ y.ofLp = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
              rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
                inner_self_eq_norm_sq_to_K]
              simp
            have hXy : X *ᵥ u = ‖y‖ • y.ofLp := by
              simp [u, Matrix.mulVec_smul]; rfl
            rw [hXy]
            simp only [w, star_smul, Complex.real_smul, star_trivial, dotProduct_smul,
              smul_dotProduct, hyy]
            push_cast
            ring
          have h_cross' : star u ⬝ᵥ (Xᴴ *ᵥ w) = ((‖x‖ * ‖y‖ ^ 3 : ℝ) : ℂ) := by
            calc star u ⬝ᵥ (Xᴴ *ᵥ w)
                = (star u ᵥ* Xᴴ) ⬝ᵥ w := Matrix.dotProduct_mulVec (star u) Xᴴ w
              _ = star (X *ᵥ u) ⬝ᵥ w := by rw [Matrix.star_mulVec]
              _ = star (star w ⬝ᵥ (X *ᵥ u)) := by
                  simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
              _ = ((‖x‖ * ‖y‖ ^ 3 : ℝ) : ℂ) := by
                  rw [h_cross, Complex.star_def, Complex.conj_ofReal]
          have hvp_val : star vp.ofLp ⬝ᵥ M *ᵥ vp.ofLp =
              star u ⬝ᵥ (A *ᵥ u) + star u ⬝ᵥ (Xᴴ *ᵥ w) +
                star w ⬝ᵥ (X *ᵥ u) + star w ⬝ᵥ (B *ᵥ w) := by
            have hvp_lp : vp.ofLp = Sum.elim u w := rfl
            have hinl : Sum.elim u w ∘ Sum.inl = u := rfl
            have hinr : Sum.elim u w ∘ Sum.inr = w := rfl
            rw [hvp_lp, show M = Matrix.fromBlocks A Xᴴ X B from rfl, Matrix.fromBlocks_mulVec,
              hinl, hinr, dotProduct, Fintype.sum_sum_type]
            simp only [Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Pi.add_apply, mul_add,
              Finset.sum_add_distrib, dotProduct]
            ring
          have hvm_val : star vm.ofLp ⬝ᵥ M *ᵥ vm.ofLp =
              star u ⬝ᵥ (A *ᵥ u) - star u ⬝ᵥ (Xᴴ *ᵥ w) -
                star w ⬝ᵥ (X *ᵥ u) + star w ⬝ᵥ (B *ᵥ w) := by
            have hvm_lp : vm.ofLp = Sum.elim u (-w) := rfl
            have hinl' : Sum.elim u (-w) ∘ Sum.inl = u := rfl
            have hinr' : Sum.elim u (-w) ∘ Sum.inr = -w := rfl
            rw [hvm_lp, show M = Matrix.fromBlocks A Xᴴ X B from rfl, Matrix.fromBlocks_mulVec,
              hinl', hinr', dotProduct, Fintype.sum_sum_type]
            simp only [Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Pi.add_apply, Pi.neg_apply,
              star_neg, Matrix.mulVec_neg, mul_add, mul_neg, neg_mul,
              Finset.sum_add_distrib, Finset.sum_neg_distrib, dotProduct]
            ring
          rw [← map_sub, hvp_val, hvm_val]
          have hdiff : (star u ⬝ᵥ (A *ᵥ u) + star u ⬝ᵥ (Xᴴ *ᵥ w) +
              star w ⬝ᵥ (X *ᵥ u) + star w ⬝ᵥ (B *ᵥ w)) -
              (star u ⬝ᵥ (A *ᵥ u) - star u ⬝ᵥ (Xᴴ *ᵥ w) -
                star w ⬝ᵥ (X *ᵥ u) + star w ⬝ᵥ (B *ᵥ w)) =
              2 * star u ⬝ᵥ (Xᴴ *ᵥ w) + 2 * star w ⬝ᵥ (X *ᵥ u) := by ring
          have h24 : (2 : ℂ) * ((‖x‖ * ‖y‖ ^ 3 : ℝ) : ℂ) +
              (2 : ℂ) * ((‖x‖ * ‖y‖ ^ 3 : ℝ) : ℂ) = ((4 * (‖x‖ * ‖y‖ ^ 3) : ℝ) : ℂ) := by
            push_cast; ring
          rw [hdiff, h_cross, h_cross', h24, RCLike.re_to_complex, Complex.ofReal_re]
        have hvm_nonneg : 0 ≤ RCLike.re (star vm.ofLp ⬝ᵥ M *ᵥ vm.ofLp) :=
          hM.re_dotProduct_nonneg vm.ofLp
        have hvp_le : RCLike.re (star vp.ofLp ⬝ᵥ M *ᵥ vp.ofLp) ≤
            ‖M‖ * (2 * (‖x‖ ^ 2 * ‖y‖ ^ 2)) := by
          have hin : RCLike.re (star vp.ofLp ⬝ᵥ M *ᵥ vp.ofLp) =
              RCLike.re (inner ℂ vp
                ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M vp)) := by
            rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
            rfl
          rw [hin, ← hvp_sq]
          calc RCLike.re (inner ℂ vp
                ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M vp))
              ≤ ‖inner ℂ vp
                  ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M vp)‖ :=
                RCLike.re_le_norm _
            _ ≤ ‖vp‖ * ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M vp‖ :=
                norm_inner_le_norm _ _
            _ ≤ ‖vp‖ * (‖M‖ * ‖vp‖) :=
                mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec vp) (norm_nonneg vp)
            _ = ‖M‖ * ‖vp‖ ^ 2 := by ring
        have h4 : 4 * (‖x‖ * ‖y‖ ^ 3) ≤ ‖M‖ * (2 * (‖x‖ ^ 2 * ‖y‖ ^ 2)) := by
          linarith
        have hpos_factor : 0 < 2 * (‖x‖ * ‖y‖ ^ 2) := by positivity
        have hmul_le : 2 * (‖x‖ * ‖y‖ ^ 2) * (2 * ‖y‖) ≤
            2 * (‖x‖ * ‖y‖ ^ 2) * (‖M‖ * ‖x‖) := by linarith
        have h2y : 2 * ‖y‖ ≤ ‖M‖ * ‖x‖ := le_of_mul_le_mul_left hmul_le hpos_factor
        linarith
  have hX_norm : ‖X‖ ≤ (2⁻¹ : ℝ) * ‖M‖ := by
    rw [Matrix.l2_opNorm_def]
    exact hclm
  linarith [hX_norm]

end BlockNormPrelims

/-! ### 2. Kittaneh `[12, Lemma 1]` and Furuta Mixed Cauchy–Schwarz `[14]` -/

section KittanehFuruta

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Kittaneh's block-positivity characterization `[12, Lemma 1]`: for positive semidefinite
`A, B`, `Matrix.fromBlocks A Xᴴ X B` is positive semidefinite if and only if
`‖star y ⬝ᵥ (X *ᵥ x)‖^2 ≤ Re(star x ⬝ᵥ A *ᵥ x) * Re(star y ⬝ᵥ B *ᵥ y)` for all `x, y`. -/
theorem posSemidef_fromBlocks_iff_inner {A B X : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A Xᴴ X B).PosSemidef ↔
      ∀ x y : n → ℂ,
        ‖star y ⬝ᵥ (X *ᵥ x)‖ ^ 2 ≤
          RCLike.re (star x ⬝ᵥ (A *ᵥ x)) * RCLike.re (star y ⬝ᵥ (B *ᵥ y)) := by
  let M : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks A Xᴴ X B
  have hM_herm : M.IsHermitian :=
    Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) hB.isHermitian
  have h_quad : ∀ (x y : n → ℂ),
      RCLike.re (star (Sum.elim x y) ⬝ᵥ (M *ᵥ Sum.elim x y)) =
        RCLike.re (star x ⬝ᵥ (A *ᵥ x)) + RCLike.re (star y ⬝ᵥ (B *ᵥ y)) +
          2 * RCLike.re (star y ⬝ᵥ (X *ᵥ x)) := fun x y ↦ by
    have hcross : star x ⬝ᵥ (Xᴴ *ᵥ y) = star (star y ⬝ᵥ (X *ᵥ x)) := by
      calc star x ⬝ᵥ (Xᴴ *ᵥ y) = (star x ᵥ* Xᴴ) ⬝ᵥ y := Matrix.dotProduct_mulVec (star x) Xᴴ y
        _ = star (X *ᵥ x) ⬝ᵥ y := by rw [Matrix.star_mulVec]
        _ = star (star y ⬝ᵥ (X *ᵥ x)) := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
    have hsum : star (Sum.elim x y) ⬝ᵥ (M *ᵥ Sum.elim x y) =
        star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (Xᴴ *ᵥ y) +
          star y ⬝ᵥ (X *ᵥ x) + star y ⬝ᵥ (B *ᵥ y) := by
      have hinl : Sum.elim x y ∘ Sum.inl = x := rfl
      have hinr : Sum.elim x y ∘ Sum.inr = y := rfl
      rw [show M = Matrix.fromBlocks A Xᴴ X B from rfl, Matrix.fromBlocks_mulVec, hinl, hinr,
        dotProduct, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Pi.add_apply, mul_add,
        Finset.sum_add_distrib, dotProduct]
      ring
    rw [hsum, hcross]
    simp only [map_add, Complex.star_def, RCLike.re_to_complex, Complex.conj_re]
    ring
  constructor
  · intro hM x y
    set z : ℂ := star y ⬝ᵥ (X *ᵥ x)
    set a : ℝ := RCLike.re (star x ⬝ᵥ (A *ᵥ x))
    set b : ℝ := RCLike.re (star y ⬝ᵥ (B *ᵥ y))
    have ha : 0 ≤ a := hA.re_dotProduct_nonneg x
    have hb : 0 ≤ b := hB.re_dotProduct_nonneg y
    by_cases hz : z = 0
    · simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg ha hb
    · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let θ : ℂ := -(z / (‖z‖ : ℂ))
      have hθz : RCLike.re (star θ * z) = -‖z‖ := by
        have hnz_c : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz
        have hstarθ : star θ = -(starRingEnd ℂ z / (‖z‖ : ℂ)) := by
          simp only [θ, star_neg, star_div₀, Complex.star_def, Complex.conj_ofReal]
        have hmul : star θ * z = ((-‖z‖ : ℝ) : ℂ) := by
          rw [hstarθ]
          calc -(starRingEnd ℂ z / (‖z‖ : ℂ)) * z
              = -((starRingEnd ℂ z * z) / (‖z‖ : ℂ)) := by ring
            _ = -(((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ)) := by
                rw [Complex.conj_mul', ← Complex.ofReal_pow]
            _ = ((-‖z‖ : ℝ) : ℂ) := by
                push_cast
                field_simp [hnz_c]
        rw [hmul]
        simp
      have hquad_t : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * ‖z‖ + b := fun t ↦ by
        have hnn := hM.re_dotProduct_nonneg (Sum.elim ((t : ℂ) • x) (θ • y))
        rw [h_quad] at hnn
        have ha_t : RCLike.re (star ((t : ℂ) • x) ⬝ᵥ (A *ᵥ ((t : ℂ) • x))) = t ^ 2 * a := by
          have hval : star ((t : ℂ) • x) ⬝ᵥ (A *ᵥ ((t : ℂ) • x)) =
              ((t ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ (A *ᵥ x)) := by
            simp only [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
              smul_dotProduct, dotProduct_smul, smul_eq_mul]
            push_cast; ring
          rw [hval, RCLike.re_to_complex, Complex.re_ofReal_mul]
          rfl
        have hb_θ : RCLike.re (star (θ • y) ⬝ᵥ (B *ᵥ (θ • y))) = b := by
          have hθθ : star θ * θ = (1 : ℂ) := by
            have hnz_c : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz
            calc star θ * θ = (star z * z) / ((‖z‖ : ℂ) * (‖z‖ : ℂ)) := by
                  simp [θ, RCLike.star_def]; ring
              _ = ((‖z‖ ^ 2 : ℝ) : ℂ) / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
                  rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
              _ = 1 := div_self (by exact_mod_cast pow_ne_zero 2 hnz)
          simp only [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, b]
          rw [mul_left_comm θ, ← mul_assoc (star θ), hθθ, one_mul]
        have hc_t : RCLike.re (star (θ • y) ⬝ᵥ (X *ᵥ ((t : ℂ) • x))) = -t * ‖z‖ := by
          have hval : star (θ • y) ⬝ᵥ (X *ᵥ ((t : ℂ) • x)) = (t : ℂ) * (star θ * z) := by
            simp only [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, z]
          rw [hval, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex, hθz]
          ring
        linarith [ha_t, hb_θ, hc_t]
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · have hlin := hquad_t ((b + 1) / (2 * ‖z‖))
        have hcancel : 2 * ((b + 1) / (2 * ‖z‖)) * ‖z‖ = b + 1 := by
          field_simp [hnz]
        rw [← ha0, mul_zero, zero_sub] at hlin
        linarith
      · have hmin := hquad_t (‖z‖ / a)
        have hcalc : (‖z‖ / a) ^ 2 * a - 2 * (‖z‖ / a) * ‖z‖ + b = b - ‖z‖ ^ 2 / a := by
          field_simp [ha_pos.ne']
          ring
        rw [hcalc] at hmin
        have hle : ‖z‖ ^ 2 / a ≤ b := sub_nonneg.mp hmin
        exact (div_le_iff₀ ha_pos).mp hle |>.trans_eq (mul_comm b a)
  · intro h_inner
    refine posSemidef_of_re_dotProduct_nonneg hM_herm fun v ↦ ?_
    have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (i | i) <;> rfl
    rw [hv, h_quad]
    set x := v ∘ Sum.inl
    set y := v ∘ Sum.inr
    set a := RCLike.re (star x ⬝ᵥ (A *ᵥ x))
    set b := RCLike.re (star y ⬝ᵥ (B *ᵥ y))
    have ha : 0 ≤ a := hA.re_dotProduct_nonneg x
    have hb : 0 ≤ b := hB.re_dotProduct_nonneg y
    have hre_neg : -‖star y ⬝ᵥ (X *ᵥ x)‖ ≤ RCLike.re (star y ⬝ᵥ (X *ᵥ x)) :=
      neg_le.mp (neg_le_abs (RCLike.re (star y ⬝ᵥ (X *ᵥ x))) |>.trans
        (Complex.abs_re_le_norm _))
    have h2 : 2 * ‖star y ⬝ᵥ (X *ᵥ x)‖ ≤ a + b := by
      have hsq : (2 * ‖star y ⬝ᵥ (X *ᵥ x)‖) ^ 2 ≤ (a + b) ^ 2 := by
        nlinarith [h_inner x y, sq_nonneg (a - b)]
      nlinarith [norm_nonneg (star y ⬝ᵥ (X *ᵥ x)), add_nonneg ha hb]
    linarith

private lemma rpow_diag_rpow_eq_one_sub {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℂ} (hS : S.PosSemidef) {α β : ℝ} (hαβ : 1 ≤ α + β) :
    S * S ^ (α + β - 1) = S ^ β * S ^ α := by
  let V : Matrix m m ℂ := (hS.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  have hV : V ∈ Matrix.unitaryGroup m ℂ := hS.isHermitian.eigenvectorUnitary.2
  have hVV' : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hspec : S = V * Matrix.diagonal (fun i ↦ (hS.isHermitian.eigenvalues i : ℂ)) * Vᴴ := by
    have h0 := hS.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    exact h0
  have hd : ∀ i, 0 ≤ hS.isHermitian.eigenvalues i := hS.eigenvalues_nonneg
  have hD := posSemidef_diagonal_ofReal' hd
  have hpow (t : ℝ) : S ^ t =
      V * Matrix.diagonal (fun i ↦ ((hS.isHermitian.eigenvalues i ^ t : ℝ) : ℂ)) * Vᴴ := by
    conv_lhs => rw [hspec]
    rw [hD.rpow_unitary_conj hV, rpow_diagonal_ofReal' hd]
  rw [hpow (α + β - 1), hpow β, hpow α]
  conv_lhs => arg 1; rw [hspec]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc Vᴴ, hVV', Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal]
  symm
  rw [← Matrix.mul_assoc Vᴴ, hVV', Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal]
  symm
  congr 2
  ext i
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rcases eq_or_lt_of_le (hd i) with hi0 | hipos
  · rw [← hi0, zero_mul]
    have hpos_exp : 0 < α ∨ 0 < β := by
      by_contra hnot
      push Not at hnot
      linarith [hαβ]
    rcases hpos_exp with h | h
    · simp [Real.zero_rpow h.ne']
    · simp [Real.zero_rpow h.ne']
  · calc hS.isHermitian.eigenvalues i * hS.isHermitian.eigenvalues i ^ (α + β - 1)
        = hS.isHermitian.eigenvalues i ^ (1 : ℝ) *
            hS.isHermitian.eigenvalues i ^ (α + β - 1) := by rw [Real.rpow_one]
      _ = hS.isHermitian.eigenvalues i ^ (1 + (α + β - 1)) := (Real.rpow_add hipos _ _).symm
      _ = hS.isHermitian.eigenvalues i ^ (β + α) := by ring_nf
      _ = hS.isHermitian.eigenvalues i ^ β * hS.isHermitian.eigenvalues i ^ α :=
        Real.rpow_add hipos _ _

private lemma posSemidef_rpow_mul_rpow_self {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℂ} (hS : S.PosSemidef) (r : ℝ) :
    S ^ r * S ^ r = S ^ (2 * r) := by
  let V : Matrix m m ℂ := (hS.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  have hV : V ∈ Matrix.unitaryGroup m ℂ := hS.isHermitian.eigenvectorUnitary.2
  have hVV' : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hspec : S = V * Matrix.diagonal (fun i ↦ (hS.isHermitian.eigenvalues i : ℂ)) * Vᴴ := by
    have h0 := hS.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    exact h0
  have hd : ∀ i, 0 ≤ hS.isHermitian.eigenvalues i := hS.eigenvalues_nonneg
  have hD := posSemidef_diagonal_ofReal' hd
  have hpow (t : ℝ) : S ^ t =
      V * Matrix.diagonal (fun i ↦ ((hS.isHermitian.eigenvalues i ^ t : ℝ) : ℂ)) * Vᴴ := by
    conv_lhs => rw [hspec]
    rw [hD.rpow_unitary_conj hV, rpow_diagonal_ofReal' hd]
  rw [hpow r, hpow (2 * r)]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc Vᴴ, hVV', Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal]
  congr 2
  ext i
  rw [← Complex.ofReal_mul]
  congr 1
  rcases eq_or_lt_of_le (hd i) with hi0 | hipos
  · rw [← hi0]
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp [Real.zero_rpow hr0, Real.zero_rpow (mul_ne_zero two_ne_zero hr0)]
  · rw [← Real.rpow_add hipos, ← two_mul]

/-- Furuta's mixed Cauchy–Schwarz inequality `[14]` on `Matrix n n ℂ` (stated for all `α, β : ℝ`
with `1 ≤ α + β`, generalizing the `[0, 1]` range):
`‖star y ⬝ᵥ (T * |T|^(α + β - 1)) *ᵥ x‖^2 ≤ Re ⟨x, |T|^{2α} x⟩ * Re ⟨y, |T^*|^{2β} y⟩`. -/
theorem furuta_mixed_cauchy_schwarz (T : Matrix n n ℂ) {α β : ℝ} (hαβ : 1 ≤ α + β)
    (x y : n → ℂ) :
    ‖star y ⬝ᵥ ((T * (CFC.sqrt (Tᴴ * T)) ^ (α + β - 1)) *ᵥ x)‖ ^ 2 ≤
      RCLike.re (star x ⬝ᵥ (((CFC.sqrt (Tᴴ * T)) ^ (2 * α)) *ᵥ x)) *
        RCLike.re (star y ⬝ᵥ (((CFC.sqrt (T * Tᴴ)) ^ (2 * β)) *ᵥ y)) := by
  obtain ⟨U, hU, hTU⟩ := exists_unitary_polar_decomp T
  let S : Matrix n n ℂ := CFC.sqrt (Tᴴ * T)
  let S' : Matrix n n ℂ := CFC.sqrt (T * Tᴴ)
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hfact : T * S ^ (α + β - 1) = (U * S ^ β) * S ^ α := by
    calc T * S ^ (α + β - 1) = (U * S) * S ^ (α + β - 1) := by rw [← hTU]
      _ = U * (S * S ^ (α + β - 1)) := by rw [Matrix.mul_assoc]
      _ = U * (S ^ β * S ^ α) := by rw [rpow_diag_rpow_eq_one_sub hS hαβ]
      _ = (U * S ^ β) * S ^ α := by rw [Matrix.mul_assoc]
  let u : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm ((S ^ α) *ᵥ x)
  let w : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm ((U * S ^ β)ᴴ *ᵥ y)
  have hdot : star y ⬝ᵥ ((T * S ^ (α + β - 1)) *ᵥ x) = inner ℂ w u := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, hfact, ← Matrix.mulVec_mulVec]
    have hw : (U * S ^ β)ᴴ *ᵥ y = w.ofLp := rfl
    have hu : (S ^ α) *ᵥ x = u.ofLp := rfl
    rw [hu, Matrix.dotProduct_mulVec]
    have hstar : star w.ofLp = star y ᵥ* (U * S ^ β) := by
      rw [← hw, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [← hstar, dotProduct_comm]
  have hSα_herm : (S ^ α).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := S) (y := α))).isHermitian
  have hSβ_herm : (S ^ β).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := S) (y := β))).isHermitian
  have hu_norm : ‖u‖ ^ 2 = RCLike.re (star x ⬝ᵥ ((S ^ (2 * α)) *ᵥ x)) := by
    have hin : (‖u‖ ^ 2 : ℂ) = star u.ofLp ⬝ᵥ u.ofLp := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K]
      simp
    have hdot_u : star u.ofLp ⬝ᵥ u.ofLp = star x ⬝ᵥ ((S ^ (2 * α)) *ᵥ x) := by
      have hu' : u.ofLp = (S ^ α) *ᵥ x := rfl
      rw [hu', Matrix.star_mulVec, hSα_herm.eq, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        posSemidef_rpow_mul_rpow_self hS α, ← Matrix.dotProduct_mulVec]
    have hre := congrArg RCLike.re (hin.trans hdot_u)
    rw [← Complex.ofReal_pow] at hre
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hre
  have hw_norm : ‖w‖ ^ 2 = RCLike.re (star y ⬝ᵥ ((S' ^ (2 * β)) *ᵥ y)) := by
    have hS'_eq : S' ^ (2 * β) = U * S ^ (2 * β) * Uᴴ := by
      have habs : S' = U * S * Uᴴ := abs_conjTranspose_eq_unitary_conj hU hTU
      rw [habs, hS.rpow_unitary_conj hU]
    have hin : (‖w‖ ^ 2 : ℂ) = star w.ofLp ⬝ᵥ w.ofLp := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K]
      simp
    have hdot_w : star w.ofLp ⬝ᵥ w.ofLp = star y ⬝ᵥ ((S' ^ (2 * β)) *ᵥ y) := by
      have hw' : w.ofLp = (U * S ^ β)ᴴ *ᵥ y := rfl
      rw [hw', Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, Matrix.conjTranspose_mul, hSβ_herm.eq,
        ← Matrix.mul_assoc (U * S ^ β) (S ^ β) Uᴴ, Matrix.mul_assoc U (S ^ β) (S ^ β),
        posSemidef_rpow_mul_rpow_self hS β, ← hS'_eq, ← Matrix.dotProduct_mulVec]
    have hre := congrArg RCLike.re (hin.trans hdot_w)
    rw [← Complex.ofReal_pow] at hre
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hre
  have hcs : ‖inner ℂ w u‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) w u
    have h2 : ‖inner ℂ w u‖ ^ 2 ≤ (‖w‖ * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [show (‖w‖ * ‖u‖) ^ 2 = ‖w‖ ^ 2 * ‖u‖ ^ 2 by ring]
  rw [hdot, ← hu_norm, ← hw_norm, mul_comm (‖u‖ ^ 2)]
  exact hcs

/-- Norm identity `‖|T| * |T^*|‖ = ‖T^2‖` for any square complex matrix `T`. -/
theorem norm_abs_mul_abs_conjTranspose_eq_norm_sq (T : Matrix n n ℂ) :
    ‖CFC.sqrt (Tᴴ * T) * CFC.sqrt (T * Tᴴ)‖ = ‖T ^ 2‖ := by
  obtain ⟨U, hU, hTU⟩ := exists_unitary_polar_decomp T
  have hUh : Uᴴ ∈ Matrix.unitaryGroup n ℂ := (star ⟨U, hU⟩ : Matrix.unitaryGroup n ℂ).2
  have h1 : CFC.sqrt (Tᴴ * T) = Uᴴ * T := (conjTranspose_unitary_mul_polar hU hTU).symm
  have h2 : CFC.sqrt (T * Tᴴ) = T * Uᴴ := (self_mul_conjTranspose_unitary_of_polar hU hTU).symm
  rw [h1, h2, Matrix.mul_assoc, ← Matrix.mul_assoc T, ← sq T, ← Matrix.mul_assoc Uᴴ,
    l2_opNorm_mul_unitary hUh, l2_opNorm_unitary_mul hUh]

end KittanehFuruta

end Papers.arxiv_2212_08288
