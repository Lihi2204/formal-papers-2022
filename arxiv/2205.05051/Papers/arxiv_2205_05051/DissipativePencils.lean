module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadym Koval, Patryk Pagacz, "Matrix pencils
   with the numerical range equal to the whole complex plane", arXiv:2205.05051 (v3),
   https://arxiv.org/abs/2205.05051, DOI: https://doi.org/10.1016/j.laa.2022.10.021. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.JointNumericalRange
public import Papers.arxiv_2205_05051.Defs

import Papers.arxiv_2205_05051.LinearPencils
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Dissipative Hamiltonian Linear Pencils with Universal Numerical Range

This module formalizes the dissipative Hamiltonian linear-pencil results of Koval and Pagacz,
*Matrix pencils with the numerical range equal to the whole complex plane* (`arXiv:2205.05051v3`):
if $A = R_1 + J_1$ and $B = R_2 + J_2$ have positive semidefinite Hermitian parts $R_1, R_2 \ge 0$
and skew-Hermitian parts $J_1, J_2$ (equivalently $A + A^* \ge 0$ and $B + B^* \ge 0$), then
$W(A\lambda + B) = \mathbb{C}$ if and only if $A$ and $B$ (and $R_1, R_2, J_1, J_2$) share a
common isotropic vector, together with a $3 \times 3$ sharpness witness showing that dropping
positive semidefiniteness of $R_2$ breaks both convexity of $W(A, B)$ and common-isotropic-vector
rigidity, and an intended-domain joint-hypothesis non-vacuity witness.

## Main declarations

All public declarations below live in `Papers.arxiv_2205_05051`:

- `Papers.arxiv_2205_05051.hasCommonIsotropicVec_of_posSemidef_skew_decomp`: if $R_1, R_2 \ge 0$
  and $J_1^* = -J_1$, $J_2^* = -J_2$ with $W((R_1 + J_1)\lambda + (R_2 + J_2)) = \mathbb{C}$, then
  $R_1, R_2, J_1, J_2$ and $R_1 + J_1, R_2 + J_2$ admit a common isotropic vector.
- `Papers.arxiv_2205_05051.hasCommonIsotropicVec_of_posSemidef_add_conjTranspose`: if
  $A + A^* \ge 0$, $B + B^* \ge 0$, and $W(A\lambda + B) = \mathbb{C}$, then $A$ and $B$ admit a
  common isotropic vector.
- `Papers.arxiv_2205_05051.pencilNumericalRange_eq_univ_iff_of_posSemidef_add_conjTranspose`:
  equivalence $W(A\lambda + B) = \mathbb{C} \iff \mathrm{HasCommonIsotropicVec}\ ![A, B]$ when
  $A + A^* \ge 0$ and $B + B^* \ge 0$.
- `Papers.arxiv_2205_05051.exists_fin_three_not_convex_and_posSemidef_left_without_isotropic`:
  $3 \times 3$ sharpness counterexample with $R_1 \ge 0$, $R_2$ Hermitian indefinite, $W(A, B)$
  non-convex, $0 \notin W(A, B)$, $0 \in \mathrm{conv}\, W(A, B)$, $W(A\lambda + B) = \mathbb{C}$,
  and no common isotropic vector.
- `Papers.arxiv_2205_05051.exists_fin_three_dissipative_hamiltonian_nonvacuity`:
  non-commuting, non-Hermitian $3 \times 3$ joint-hypothesis witness.

## Source correspondence

- `numericalRange.tex` (`arXiv:2205.05051v3`):
  - Abstract (line 51), Section 1 (lines 105--107), and Section 2 (Theorem 2.2, lines
    220--244): `hasCommonIsotropicVec_of_posSemidef_skew_decomp`,
    `hasCommonIsotropicVec_of_posSemidef_add_conjTranspose`,
    `pencilNumericalRange_eq_univ_iff_of_posSemidef_add_conjTranspose`.
  - Section 2 remarks (lines 190--192 and 246--265):
    `exists_fin_three_not_convex_and_posSemidef_left_without_isotropic`,
    `exists_fin_three_dissipative_hamiltonian_nonvacuity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_05051

open scoped InnerProductSpace Polynomial Matrix ComplexOrder

/-! ### Private Algebraic and Block-Matrix Helpers -/

section PrivateHelpers

private lemma inner_toEuclideanLin_eq_dotProduct_self {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪x, M.toEuclideanLin x⟫_ℂ = star x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
    dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma isHermitian_neg_I_smul_of_skew {n : Type*} {J : Matrix n n ℂ} (hJ : Jᴴ = -J) :
    (-Complex.I • J).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hJ]; ext i j; simp

private lemma inner_fromBlocks_diag {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (M : Matrix n n ℂ) (N : Matrix m m ℂ) (w : EuclideanSpace ℂ (n ⊕ m)) :
    ⟪w, (Matrix.fromBlocks M 0 0 N).toEuclideanLin w⟫_ℂ =
      ⟪WithLp.toLp 2 (w.ofLp ∘ Sum.inl),
          M.toEuclideanLin (WithLp.toLp 2 (w.ofLp ∘ Sum.inl))⟫_ℂ +
        ⟪WithLp.toLp 2 (w.ofLp ∘ Sum.inr),
          N.toEuclideanLin (WithLp.toLp 2 (w.ofLp ∘ Sum.inr))⟫_ℂ := by
  let x : n → ℂ := w.ofLp ∘ Sum.inl
  let y : m → ℂ := w.ofLp ∘ Sum.inr
  have hw_eq : w.ofLp = Sum.elim x y := by ext (i | j) <;> rfl
  rw [inner_toEuclideanLin_eq_dotProduct_self, inner_toEuclideanLin_eq_dotProduct_self,
    inner_toEuclideanLin_eq_dotProduct_self, hw_eq, Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type]

end PrivateHelpers

/-! ### Dissipative Hamiltonian Linear Pencils, Sharpness, and Non-Vacuity -/

section DissipativeHamiltonian

private lemma hasCommonIsotropicVec_of_posSemidef_skew_decomp_of_three_le {m : Type*} [Fintype m]
    [DecidableEq m] (hcard : 3 ≤ Fintype.card m) {R₁ R₂ J₁ J₂ : Matrix m m ℂ}
    (hR₁ : R₁.PosSemidef) (hR₂ : R₂.PosSemidef) (hJ₁ : J₁ᴴ = -J₁) (hJ₂ : J₂ᴴ = -J₂)
    (hW : pencilNumericalRange (R₁ + J₁) (R₂ + J₂) = Set.univ) :
    HasCommonIsotropicVec ![R₁, R₂, J₁, J₂] := by
  have h0_pair := (pencilNumericalRange_eq_univ_iff_zero_mem_convexHull (R₁ + J₁) (R₂ + J₂)).mp hW
  have h0_H := zero_mem_convexHull_hermitian_of_zero_mem_convexHull_pair h0_pair
  rw [Matrix.half_smul_add_conjTranspose_of_isHermitian_of_skew hR₁.isHermitian hJ₁,
    Matrix.neg_I_div_two_smul_sub_conjTranspose_of_isHermitian_of_skew hR₁.isHermitian hJ₁,
    Matrix.half_smul_add_conjTranspose_of_isHermitian_of_skew hR₂.isHermitian hJ₂,
    Matrix.neg_I_div_two_smul_sub_conjTranspose_of_isHermitian_of_skew hR₂.isHermitian hJ₂] at h0_H
  let H : Fin 4 → Matrix m m ℂ := ![R₁, -Complex.I • J₁, R₂, -Complex.I • J₂]
  have hH (i : Fin 4) : (H i).IsHermitian := by
    fin_cases i <;> [exact hR₁.isHermitian; exact isHermitian_neg_I_smul_of_skew hJ₁;
      exact hR₂.isHermitian; exact isHermitian_neg_I_smul_of_skew hJ₂]
  let P : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun r ↦ ![r 0 + r 2, r 1, r 3]
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp; ring
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp; ring }
  let K : Fin 3 → Matrix m m ℂ := fun k ↦ ∑ i : Fin 4, (P (Pi.single i 1) k : ℂ) • H i
  have hK (k : Fin 3) : (K k).IsHermitian := Matrix.isHermitian_sum_ofReal_smul _ hH
  have himg : P '' Matrix.hermitianJointNumericalRange H = Matrix.hermitianJointNumericalRange K :=
    Matrix.image_linearMap_hermitianJointNumericalRange P H
  have h0_K : (0 : Fin 3 → ℝ) ∈ convexHull ℝ (Matrix.hermitianJointNumericalRange K) := by
    rw [← himg, ← LinearMap.image_convexHull]; exact ⟨0, h0_H, map_zero P⟩
  rw [(Matrix.convex_hermitianJointNumericalRange_fin_three hcard hK).convexHull_eq, ← himg] at h0_K
  obtain ⟨r, hr, hPr⟩ := h0_K
  obtain ⟨u, hu, hru⟩ := Matrix.mem_hermitianJointNumericalRange_iff.mp hr
  have hr02 : (⟪u, R₁.toEuclideanLin u⟫_ℂ).re + (⟪u, R₂.toEuclideanLin u⟫_ℂ).re = 0 := by
    have h_zero : r 0 + r 2 = 0 := by simpa [P] using congrFun hPr 0
    rwa [← hru 0, ← hru 2] at h_zero
  have hR₁_nn := (posSemidef_iff_isHermitian_and_forall_re_inner_nonneg.mp hR₁).2 u
  have hR₂_nn := (posSemidef_iff_isHermitian_and_forall_re_inner_nonneg.mp hR₂).2 u
  have huR₁ : ⟪u, R₁.toEuclideanLin u⟫_ℂ = 0 := by
    rw [← coe_re_inner_toEuclideanLin_of_isHermitian hR₁.isHermitian u,
      show (⟪u, R₁.toEuclideanLin u⟫_ℂ).re = 0 by linarith, Complex.ofReal_zero]
  have huR₂ : ⟪u, R₂.toEuclideanLin u⟫_ℂ = 0 := by
    rw [← coe_re_inner_toEuclideanLin_of_isHermitian hR₂.isHermitian u,
      show (⟪u, R₂.toEuclideanLin u⟫_ℂ).re = 0 by linarith, Complex.ofReal_zero]
  have hu_skew {J : Matrix m m ℂ} (hJ : Jᴴ = -J)
      (hre0 : (⟪u, (-Complex.I • J).toEuclideanLin u⟫_ℂ).re = 0) :
      ⟪u, J.toEuclideanLin u⟫_ℂ = 0 := by
    have hc : ⟪u, (-Complex.I • J).toEuclideanLin u⟫_ℂ = 0 := by
      rw [← coe_re_inner_toEuclideanLin_of_isHermitian (isHermitian_neg_I_smul_of_skew hJ) u, hre0,
        Complex.ofReal_zero]
    rw [map_smul, LinearMap.smul_apply, inner_smul_right] at hc
    exact (mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have huJ₁ : ⟪u, J₁.toEuclideanLin u⟫_ℂ = 0 :=
    hu_skew hJ₁ ((hru 1).trans (by simpa [P] using congrFun hPr 1))
  have huJ₂ : ⟪u, J₂.toEuclideanLin u⟫_ℂ = 0 :=
    hu_skew hJ₂ ((hru 3).trans (by simpa [P] using congrFun hPr 2))
  refine hasCommonIsotropicVec_iff_unit.mpr ⟨u, hu, fun i ↦ ?_⟩
  fin_cases i <;> [exact huR₁; exact huR₂; exact huJ₁; exact huJ₂]

/-- If `R₁, R₂ : Matrix n n ℂ` are positive semidefinite, `J₁, J₂ : Matrix n n ℂ` are
skew-Hermitian (`J₁ᴴ = -J₁`, `J₂ᴴ = -J₂`), and
`pencilNumericalRange (R₁ + J₁) (R₂ + J₂) = Set.univ`, then `![R₁, R₂, J₁, J₂]` and
`![R₁ + J₁, R₂ + J₂]` both admit a common isotropic vector. -/
theorem hasCommonIsotropicVec_of_posSemidef_skew_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {R₁ R₂ J₁ J₂ : Matrix n n ℂ} (hR₁ : R₁.PosSemidef) (hR₂ : R₂.PosSemidef)
    (hJ₁ : J₁ᴴ = -J₁) (hJ₂ : J₂ᴴ = -J₂)
    (hW : pencilNumericalRange (R₁ + J₁) (R₂ + J₂) = Set.univ) :
    HasCommonIsotropicVec ![R₁, R₂, J₁, J₂] ∧
      HasCommonIsotropicVec ![R₁ + J₁, R₂ + J₂] := by
  let I₃ : Matrix (Fin 3) (Fin 3) ℂ := 1
  let Z₃ : Matrix (Fin 3) (Fin 3) ℂ := 0
  let R₁' : Matrix (n ⊕ Fin 3) (n ⊕ Fin 3) ℂ := Matrix.fromBlocks R₁ 0 0 I₃
  let R₂' : Matrix (n ⊕ Fin 3) (n ⊕ Fin 3) ℂ := Matrix.fromBlocks R₂ 0 0 I₃
  let J₁' : Matrix (n ⊕ Fin 3) (n ⊕ Fin 3) ℂ := Matrix.fromBlocks J₁ 0 0 Z₃
  let J₂' : Matrix (n ⊕ Fin 3) (n ⊕ Fin 3) ℂ := Matrix.fromBlocks J₂ 0 0 Z₃
  have hpad_psd {R : Matrix n n ℂ} (hR : R.PosSemidef) :
      (Matrix.fromBlocks R 0 0 I₃).PosSemidef := by
    refine posSemidef_iff_isHermitian_and_forall_re_inner_nonneg.mpr ⟨?_, fun w ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hR.isHermitian.eq]; simp [I₃]
    · rw [inner_fromBlocks_diag, Complex.add_re]
      have h1 := (posSemidef_iff_isHermitian_and_forall_re_inner_nonneg.mp hR).2
        (WithLp.toLp 2 (w.ofLp ∘ Sum.inl))
      have h2 : 0 ≤ (⟪WithLp.toLp 2 (w.ofLp ∘ Sum.inr),
          I₃.toEuclideanLin (WithLp.toLp 2 (w.ofLp ∘ Sum.inr))⟫_ℂ).re := by
        simp [I₃, Matrix.toEuclideanLin, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
      linarith
  have hpad_skew {J : Matrix n n ℂ} (hJ : Jᴴ = -J) :
      (Matrix.fromBlocks J 0 0 Z₃)ᴴ = -Matrix.fromBlocks J 0 0 Z₃ := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg, hJ]; simp [Z₃]
  have hW' : pencilNumericalRange (R₁' + J₁') (R₂' + J₂') = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun z ↦ mem_pencilNumericalRange_iff.mpr ?_
    obtain ⟨x, hx, hzx⟩ := mem_pencilNumericalRange_iff.mp (hW ▸ Set.mem_univ z)
    let w : EuclideanSpace ℂ (n ⊕ Fin 3) := WithLp.toLp 2 (Sum.elim x.ofLp (0 : Fin 3 → ℂ))
    have hw_ne : w ≠ 0 := fun hw0 ↦ hx (WithLp.ofLp_injective 2 (funext fun i ↦
      congrFun (congrArg WithLp.ofLp hw0) (Sum.inl i)))
    have hblk : z • (R₁' + J₁') + (R₂' + J₂') =
        Matrix.fromBlocks (z • (R₁ + J₁) + (R₂ + J₂)) 0 0 ((z + 1) • I₃) := by
      dsimp only [R₁', R₂', J₁', J₂', I₃, Z₃]
      rw [Matrix.fromBlocks_add, Matrix.fromBlocks_add, Matrix.fromBlocks_smul,
        Matrix.fromBlocks_add]; simp [add_smul]
    refine ⟨w, hw_ne, ?_⟩
    rw [hblk, inner_fromBlocks_diag, show WithLp.toLp 2 (w.ofLp ∘ Sum.inl) = x by ext; rfl,
      show WithLp.toLp 2 (w.ofLp ∘ Sum.inr) = 0 by ext; rfl, hzx, map_zero, inner_zero_right,
      add_zero]
  obtain ⟨w, hw_ne, hw⟩ := hasCommonIsotropicVec_iff.mp
    (hasCommonIsotropicVec_of_posSemidef_skew_decomp_of_three_le (by simp)
      (hpad_psd hR₁) (hpad_psd hR₂) (hpad_skew hJ₁) (hpad_skew hJ₂) hW')
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
  let y : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (w.ofLp ∘ Sum.inr)
  have hy0 : y = 0 := by
    have h0 := congrArg Complex.re (hw 0)
    change (⟪w, R₁'.toEuclideanLin w⟫_ℂ).re = 0 at h0
    rw [inner_fromBlocks_diag, Complex.add_re] at h0
    have hx_nn := (posSemidef_iff_isHermitian_and_forall_re_inner_nonneg.mp hR₁).2 x
    have hy_sq : (⟪y, I₃.toEuclideanLin y⟫_ℂ).re = ‖y‖ ^ 2 := by
      simp [I₃, Matrix.toEuclideanLin, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    rw [hy_sq] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖y‖]))
  have hx_ne : x ≠ 0 := fun hx0 ↦ hw_ne (by
    ext (i | j) <;>
      [exact congrFun (congrArg WithLp.ofLp hx0) i; exact congrFun (congrArg WithLp.ofLp hy0) j])
  have hx_blk {M : Matrix n n ℂ} {N : Matrix (Fin 3) (Fin 3) ℂ}
      (h : ⟪w, (Matrix.fromBlocks M 0 0 N).toEuclideanLin w⟫_ℂ = 0) :
      ⟪x, M.toEuclideanLin x⟫_ℂ = 0 := by
    rw [inner_fromBlocks_diag] at h; simpa [x, y, hy0] using h
  refine ⟨hasCommonIsotropicVec_iff.mpr ⟨x, hx_ne, fun i ↦ ?_⟩,
    hasCommonIsotropicVec_pair_iff.mpr ⟨x, hx_ne, ?_, ?_⟩⟩
  · fin_cases i <;> [exact hx_blk (hw 0); exact hx_blk (hw 1);
      exact hx_blk (hw 2); exact hx_blk (hw 3)]
  · simp [map_add, inner_add_right, hx_blk (hw 0), hx_blk (hw 2)]
  · simp [map_add, inner_add_right, hx_blk (hw 1), hx_blk (hw 3)]

/-- If `A, B : Matrix n n ℂ` satisfy `(A + Aᴴ).PosSemidef`, `(B + Bᴴ).PosSemidef`, and
`pencilNumericalRange A B = Set.univ`, then `A` and `B` admit a common isotropic vector. -/
theorem hasCommonIsotropicVec_of_posSemidef_add_conjTranspose {n : Type*} [Fintype n]
    [DecidableEq n] {A B : Matrix n n ℂ} (hA : (A + Aᴴ).PosSemidef) (hB : (B + Bᴴ).PosSemidef)
    (hW : pencilNumericalRange A B = Set.univ) :
    HasCommonIsotropicVec ![A, B] := by
  have half_psd {M : Matrix n n ℂ} (hM : (M + Mᴴ).PosSemidef) :
      ((1 / 2 : ℂ) • (M + Mᴴ)).PosSemidef := by
    refine posSemidef_iff_isHermitian_and_forall_re_inner_nonneg.mpr
      ⟨Matrix.isHermitian_half_smul_add_conjTranspose M, fun x ↦ ?_⟩
    have hx := (posSemidef_iff_isHermitian_and_forall_re_inner_nonneg.mp hM).2 x
    have hre : (⟪x, ((1 / 2 : ℂ) • (M + Mᴴ)).toEuclideanLin x⟫_ℂ).re =
        (1 / 2) * (⟪x, (M + Mᴴ).toEuclideanLin x⟫_ℂ).re := by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right]; simp [one_div]
    linarith
  have half_skew (M : Matrix n n ℂ) :
      ((1 / 2 : ℂ) • (M - Mᴴ))ᴴ = -((1 / 2 : ℂ) • (M - Mᴴ)) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    ext i j; simp; ring
  have hdecomp (M : Matrix n n ℂ) : (1 / 2 : ℂ) • (M + Mᴴ) + (1 / 2 : ℂ) • (M - Mᴴ) = M := by
    ext i j; simp; ring
  rw [← hdecomp A, ← hdecomp B] at hW ⊢
  exact (hasCommonIsotropicVec_of_posSemidef_skew_decomp
    (half_psd hA) (half_psd hB) (half_skew A) (half_skew B) hW).2

/-- For complex matrices `A, B : Matrix n n ℂ` satisfying `(A + Aᴴ).PosSemidef` and
`(B + Bᴴ).PosSemidef`, `pencilNumericalRange A B = Set.univ` if and only if `A` and `B` admit a
common isotropic vector. -/
theorem pencilNumericalRange_eq_univ_iff_of_posSemidef_add_conjTranspose {n : Type*} [Fintype n]
    [DecidableEq n] {A B : Matrix n n ℂ} (hA : (A + Aᴴ).PosSemidef) (hB : (B + Bᴴ).PosSemidef) :
    pencilNumericalRange A B = Set.univ ↔ HasCommonIsotropicVec ![A, B] :=
  ⟨hasCommonIsotropicVec_of_posSemidef_add_conjTranspose hA hB,
    pencilNumericalRange_eq_univ_of_hasCommonIsotropicVec⟩

/-- **Sharpness and non-convexity counterexample on `Fin 3`**: there exist $3 \times 3$ complex
matrices `R₁`, `R₂`, `J₁`, `J₂` with `R₁` positive semidefinite, `R₂` Hermitian (but not positive
semidefinite), and `J₁, J₂` skew-Hermitian such that `Matrix.pairNumericalRange (R₁ + J₁) (R₂ + J₂)`
is not convex, omits `(0, 0)`, contains `(0, 0)` in its convex hull, and satisfies
`pencilNumericalRange (R₁ + J₁) (R₂ + J₂) = Set.univ` without any common isotropic vector. -/
theorem exists_fin_three_not_convex_and_posSemidef_left_without_isotropic :
    ∃ R₁ R₂ J₁ J₂ : Matrix (Fin 3) (Fin 3) ℂ,
      R₁.PosSemidef ∧ R₂.IsHermitian ∧ J₁ᴴ = -J₁ ∧ J₂ᴴ = -J₂ ∧
        ¬ Convex ℝ (Matrix.pairNumericalRange (R₁ + J₁) (R₂ + J₂)) ∧
        (0 : ℂ × ℂ) ∉ Matrix.pairNumericalRange (R₁ + J₁) (R₂ + J₂) ∧
        (0 : ℂ × ℂ) ∈ convexHull ℝ (Matrix.pairNumericalRange (R₁ + J₁) (R₂ + J₂)) ∧
        pencilNumericalRange (R₁ + J₁) (R₂ + J₂) = Set.univ ∧
        ¬ HasCommonIsotropicVec ![R₁ + J₁, R₂ + J₂] := by
  let R₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 0, 1]
  let R₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, -1, 0]
  let J₁ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![0, Complex.I, 0], ![Complex.I, 0, 0], ![0, 0, 0]]
  let J₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
  have hR₁ : R₁.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hR₂ : R₂.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [R₂]
  have hJ₁ : J₁ᴴ = -J₁ := by ext i j; fin_cases i <;> fin_cases j <;> simp [J₁]
  have hJ₂ : J₂ᴴ = -J₂ := by ext i j; fin_cases i <;> fin_cases j <;> simp [J₂]
  have hnorm_sq (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h0_notMem : (0 : ℂ × ℂ) ∉ Matrix.pairNumericalRange (R₁ + J₁) (R₂ + J₂) := by
    intro h0
    obtain ⟨u, hu, hA0, hB0⟩ := Matrix.mem_pairNumericalRange_iff.mp h0
    let w : ℂ := star (u 0) * u 1
    have hA_val : ⟪u, (R₁ + J₁).toEuclideanLin u⟫_ℂ =
        ((‖u 2‖ ^ 2 : ℝ) : ℂ) + Complex.I * (w + star w) := by
      have hexp : ⟪u, (R₁ + J₁).toEuclideanLin u⟫_ℂ =
          star (u 2) * u 2 + Complex.I * (star (u 0) * u 1 + star (u 1) * u 0) := by
        rw [inner_toEuclideanLin_eq_dotProduct_self]
        simp only [R₁, J₁, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.add_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.star_apply, Fin.isValue]
        norm_num; ring
      rw [hexp, hnorm_sq (u 2)]; dsimp only [w]; simp only [star_mul, star_star]
    have hB_val : ⟪u, (R₂ + J₂).toEuclideanLin u⟫_ℂ =
        ((‖u 0‖ ^ 2 - ‖u 1‖ ^ 2 : ℝ) : ℂ) + (w - star w) := by
      have hexp : ⟪u, (R₂ + J₂).toEuclideanLin u⟫_ℂ =
          star (u 0) * u 0 - star (u 1) * u 1 + (star (u 0) * u 1 - star (u 1) * u 0) := by
        rw [inner_toEuclideanLin_eq_dotProduct_self]
        simp only [R₂, J₂, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.add_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.star_apply, Fin.isValue]
        norm_num; ring
      rw [hexp, hnorm_sq (u 0), hnorm_sq (u 1), Complex.ofReal_sub]
      dsimp only [w]; simp only [star_mul, star_star]
    rw [hA_val] at hA0; rw [hB_val] at hB0
    have hu2_sq : ‖u 2‖ ^ 2 = 0 := by
      have h := congrArg Complex.re hA0
      simpa [Complex.star_def, ← Complex.ofReal_pow] using h
    have hw_re : w.re = 0 := by
      have h := congrArg Complex.im hA0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add, Complex.add_re, Complex.star_def, Complex.conj_re,
        Prod.fst_zero, Complex.zero_im] at h
      linarith
    have hu01_sq : ‖u 0‖ ^ 2 - ‖u 1‖ ^ 2 = 0 := by
      have h := congrArg Complex.re hB0
      simpa [Complex.star_def, ← Complex.ofReal_pow] using h
    have hw_im : w.im = 0 := by
      have h := congrArg Complex.im hB0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.sub_im, Complex.star_def,
        Complex.conj_im, sub_neg_eq_add, zero_add, Prod.snd_zero, Complex.zero_im] at h
      linarith
    have hprod : u 0 = 0 ∨ u 1 = 0 :=
      (mul_eq_zero.mp (Complex.ext hw_re hw_im)).imp star_eq_zero.mp id
    have hu_sq : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u
      rw [hu, one_pow, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs, add_assoc] using h.symm
    rcases hprod with hu0 | hu1
    · have h0z : ‖u 0‖ ^ 2 = 0 := by simp [hu0]
      linarith
    · have h1z : ‖u 1‖ ^ 2 = 0 := by simp [hu1]
      linarith
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  have hp_pos : ((0 : ℂ), (1 : ℂ)) ∈ Matrix.pairNumericalRange (R₁ + J₁) (R₂ + J₂) := by
    refine Matrix.mem_pairNumericalRange_iff.mpr ⟨e₀, by simp [e₀], ?_, ?_⟩ <;>
      · rw [inner_toEuclideanLin_eq_dotProduct_self]
        simp [R₁, R₂, J₁, J₂, e₀, EuclideanSpace.single, dotProduct, Matrix.mulVec,
          Fin.sum_univ_three]
  have hp_neg : ((0 : ℂ), (-1 : ℂ)) ∈ Matrix.pairNumericalRange (R₁ + J₁) (R₂ + J₂) := by
    refine Matrix.mem_pairNumericalRange_iff.mpr ⟨e₁, by simp [e₁], ?_, ?_⟩ <;>
      · rw [inner_toEuclideanLin_eq_dotProduct_self]
        simp [R₁, R₂, J₁, J₂, e₁, EuclideanSpace.single, dotProduct, Matrix.mulVec,
          Fin.sum_univ_three]
  have hmid_eq : (1 / 2 : ℝ) • ((0 : ℂ), (1 : ℂ)) + (1 / 2 : ℝ) • ((0 : ℂ), (-1 : ℂ)) =
      (0 : ℂ × ℂ) := by ext <;> simp
  have h0_conv : (0 : ℂ × ℂ) ∈ convexHull ℝ (Matrix.pairNumericalRange (R₁ + J₁) (R₂ + J₂)) := by
    rw [← hmid_eq]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp_pos) (subset_convexHull ℝ _ hp_neg)
      (by norm_num) (by norm_num) (by norm_num)
  have hnot_conv : ¬ Convex ℝ (Matrix.pairNumericalRange (R₁ + J₁) (R₂ + J₂)) := fun hc ↦
    h0_notMem (hc.convexHull_eq ▸ h0_conv)
  exact ⟨R₁, R₂, J₁, J₂, hR₁, hR₂, hJ₁, hJ₂, hnot_conv, h0_notMem, h0_conv,
    (pencilNumericalRange_eq_univ_iff_zero_mem_convexHull _ _).mpr h0_conv,
    fun hiso ↦ h0_notMem (hasCommonIsotropicVec_pair_iff_zero_mem_pairNumericalRange.mp hiso)⟩

/-- **Intended-domain joint non-vacuity witness**: there exist non-commuting, non-Hermitian
$3 \times 3$ complex matrices `A` and `B` satisfying `(A + Aᴴ).PosSemidef`, `(B + Bᴴ).PosSemidef`,
`pencilNumericalRange A B = Set.univ`, and `HasCommonIsotropicVec ![A, B]`. -/
theorem exists_fin_three_dissipative_hamiltonian_nonvacuity :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ,
      A * B ≠ B * A ∧ ¬ A.IsHermitian ∧ ¬ B.IsHermitian ∧
        (A + Aᴴ).PosSemidef ∧ (B + Bᴴ).PosSemidef ∧
        pencilNumericalRange A B = Set.univ ∧ HasCommonIsotropicVec ![A, B] := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![0, Complex.I, 0], ![Complex.I, 1, 0], ![0, 0, 0]]
  have hnc : A * B ≠ B * A := fun h ↦ by
    have h00 := congrArg Complex.im (congrFun (congrFun h 0) 0)
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] at h00; norm_num at h00
  have hnA : ¬ A.IsHermitian := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1; simp [A] at h01; norm_num at h01
  have hnB : ¬ B.IsHermitian := fun h ↦ by
    have h01 := congrArg Complex.im (congrFun (congrFun h.eq 0) 1)
    simp [B] at h01; norm_num at h01
  have hA_psd : (A + Aᴴ).PosSemidef := by
    have heq : A + Aᴴ = Matrix.diagonal ![2, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
    rw [heq]; exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hB_psd : (B + Bᴴ).PosSemidef := by
    have heq : B + Bᴴ = Matrix.diagonal ![0, 2, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]; norm_num
    rw [heq]; exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ by
    have hn : ‖e₂‖ = 1 := by simp [e₂]
    simp [h0] at hn
  have hiso : HasCommonIsotropicVec ![A, B] := by
    refine hasCommonIsotropicVec_pair_iff.mpr ⟨e₂, he₂_ne, ?_, ?_⟩ <;>
      · rw [inner_toEuclideanLin_eq_dotProduct_self]
        simp [A, B, e₂, EuclideanSpace.single, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  exact ⟨A, B, hnc, hnA, hnB, hA_psd, hB_psd,
    pencilNumericalRange_eq_univ_of_hasCommonIsotropicVec hiso, hiso⟩

end DissipativeHamiltonian

end Papers.arxiv_2205_05051
