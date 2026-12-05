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

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Papers.arxiv_2212_08288.Prelims

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Positive Linear Maps and Ando's Block Factorization for `arxiv-2212.08288`

Formalizes unitary spectral diagonalization, adjoint-preservation of positive linear maps
(`[4, Lemma 2.3.1]`), Ando's block contraction factorization (`[13]`), and Bhatia's positive
linear map block-positivity result (`[4, Exercise 3.2.2]`).

## Main declarations

* `Papers.arxiv_2212_08288.unitary_spectral_diagonalization`
* `Papers.arxiv_2212_08288.positiveLinearMap_conjTranspose`: Bhatia `[4, Lemma 2.3.1]`
* `Papers.arxiv_2212_08288.fromBlocks_posSemidef_iff_exists_contraction`: Ando `[13]`
* `Papers.arxiv_2212_08288.positiveLinearMap_fromBlocks_posSemidef_of_eq`: `[4, Exercise 3.2.2]`

## Source correspondence

Section 3 (`[4]`, `[13]`) of *Further Properties of PPT and Hyponormal Matrices*
(`arXiv:2212.08288v1`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Finset Filter Set
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2212_08288

section UnitaryDiag

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exists_unit_circle_avoiding_finset (S : Finset ℂ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ ∉ S := by
  let g : ℕ → ℂ := fun k ↦ 1 + (k : ℂ) * Complex.I
  let f : ℕ → ℂ := fun k ↦ g k / star (g k)
  have hg_ne : ∀ k : ℕ, star (g k) ≠ 0 := fun k h0 ↦ by
    have hre := congrArg Complex.re h0
    simp [g] at hre
  have hf_norm : ∀ k : ℕ, ‖f k‖ = 1 := fun k ↦ by
    rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr (by
      intro h0; exact hg_ne k (by rw [h0, star_zero])))]
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hmul : g a * star (g b) = g b * star (g a) := (div_eq_div_iff (hg_ne a) (hg_ne b)).mp hab
    have him := congrArg Complex.im hmul
    simp [g, Complex.mul_im] at him
    exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
  have him : ¬ (Set.range f ⊆ (S : Set ℂ)) := by
    intro hsub
    exact Set.infinite_range_of_injective hf_inj (S.finite_toSet.subset hsub)
  obtain ⟨ζ, ⟨k, rfl⟩, hk⟩ := Set.not_subset.mp him
  exact ⟨f k, hf_norm k, hk⟩

/-- Every unitary matrix `U ∈ Matrix.unitaryGroup n ℂ` is unitarily diagonalizable:
`U = V * Matrix.diagonal μ * Vᴴ` with `V ∈ Matrix.unitaryGroup n ℂ` and `‖μ j‖ = 1`. -/
theorem unitary_spectral_diagonalization {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ∃ (V : Matrix n n ℂ) (μ : n → ℂ),
      V ∈ Matrix.unitaryGroup n ℂ ∧ (∀ j, ‖μ j‖ = 1) ∧
        U = V * Matrix.diagonal μ * Vᴴ := by
  classical
  rcases isEmpty_or_nonempty n with hE | hNE
  · refine ⟨1, fun _ ↦ 1, (1 : Matrix.unitaryGroup n ℂ).2, fun j ↦ (IsEmpty.elim hE j), ?_⟩
    exact Subsingleton.elim _ _
  · obtain ⟨ζ, hζ_norm, hζ_not⟩ := exists_unit_circle_avoiding_finset U.charpoly.roots.toFinset
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; norm_num)
    have hdet_ne : (ζ • (1 : Matrix n n ℂ) - U).det ≠ 0 := by
      intro hdet
      have hdiag_eq : Matrix.diagonal (fun _ : n ↦ ζ) = ζ • (1 : Matrix n n ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      have hroot : U.charpoly.IsRoot ζ := by
        rw [Polynomial.IsRoot, Matrix.eval_charpoly]
        simpa [hdiag_eq] using hdet
      have hne_poly : U.charpoly ≠ 0 := Matrix.charpoly_monic U |>.ne_zero
      exact hζ_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne_poly).mpr hroot))
    let W : Matrix n n ℂ := ζ⁻¹ • U
    have hζinv_norm : ‖ζ⁻¹‖ = 1 := by rw [norm_inv, hζ_norm, inv_one]
    have hW_mem : W ∈ Matrix.unitaryGroup n ℂ := by
      have hUU : U * Uᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
      have hζ_mul : star ζ⁻¹ * ζ⁻¹ = (1 : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hζinv_norm, one_pow,
          Complex.ofReal_one]
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, hUU, hζ_mul, one_smul]
    have hWW : W * Wᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW_mem
    have hWWh : Wᴴ * W = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW_mem
    let D : Matrix n n ℂ := 1 - W
    have hD_det : D.det ≠ 0 := by
      have hDeq : D = ζ⁻¹ • (ζ • (1 : Matrix n n ℂ) - U) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hζ0, one_smul]
      rw [hDeq, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hζ0)) hdet_ne
    have hD_det_unit : IsUnit D.det := Ne.isUnit hD_det
    have hD_unit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr hD_det_unit
    have hDh_unit : IsUnit Dᴴ := hD_unit.star
    have hDh_det_unit : IsUnit Dᴴ.det := (Matrix.isUnit_iff_isUnit_det Dᴴ).mp hDh_unit
    let H : Matrix n n ℂ := Complex.I • ((1 + W) * D⁻¹)
    have hH_herm : H.IsHermitian := by
      have hskew : ((1 + W) * D⁻¹)ᴴ = -((1 + W) * D⁻¹) := by
        have hinv_herm : (D⁻¹)ᴴ = (Dᴴ)⁻¹ := Matrix.conjTranspose_nonsing_inv D
        rw [Matrix.conjTranspose_mul, hinv_herm, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
        apply hDh_unit.mul_left_cancel
        apply hD_unit.mul_right_cancel
        have hL : Dᴴ * ((Dᴴ)⁻¹ * (1 + Wᴴ)) * D = (1 + Wᴴ) * D := by
          rw [← Matrix.mul_assoc Dᴴ, Matrix.mul_nonsing_inv _ hDh_det_unit, Matrix.one_mul]
        have hR : Dᴴ * (-((1 + W) * D⁻¹)) * D = -Dᴴ * (1 + W) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc Dᴴ, Matrix.mul_assoc (1 + W),
            Matrix.nonsing_inv_mul _ hD_det_unit, Matrix.mul_one, Matrix.neg_mul]
        rw [hL, hR]
        have h' : (1 + Wᴴ) * D = Wᴴ - W := by
          calc (1 + Wᴴ) * D = 1 - W + Wᴴ - Wᴴ * W := by simp only [D]; noncomm_ring
            _ = Wᴴ - W := by rw [hWWh]; abel
        have h'' : -Dᴴ * (1 + W) = Wᴴ - W := by
          calc -Dᴴ * (1 + W) = Wᴴ - 1 - W + Wᴴ * W := by
                simp only [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]; noncomm_ring
            _ = Wᴴ - W := by rw [hWWh]; abel
        exact h'.trans h''.symm
      change Hᴴ = H
      rw [Matrix.conjTranspose_smul, hskew, Complex.star_def, Complex.conj_I, neg_smul, smul_neg,
        neg_neg]
    let V : Matrix n n ℂ := (hH_herm.eigenvectorUnitary : Matrix n n ℂ)
    have hV : V ∈ Matrix.unitaryGroup n ℂ := hH_herm.eigenvectorUnitary.2
    have hVV : V * Vᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
    have hVV' : Vᴴ * V = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
    have hspec : H = V * Matrix.diagonal (fun j ↦ (hH_herm.eigenvalues j : ℂ)) * Vᴴ := by
      have h0 := hH_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h0
      exact h0
    have hH_rel : (1 - Complex.I • H) * W = -(1 + Complex.I • H) := by
      have hIH : (-Complex.I) • H = (1 + W) * D⁻¹ := by
        simp [H, smul_smul, Complex.I_mul_I]
      have hIH_mul : (-Complex.I) • H * D = 1 + W := by
        rw [hIH, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD_det_unit, Matrix.mul_one]
      have hIH_exp : -(Complex.I • (H * D)) = 1 + W := by
        simpa [Matrix.smul_mul, neg_smul] using hIH_mul
      have hIH' : -(Complex.I • H) + Complex.I • (H * W) = 1 + W := by
        calc -(Complex.I • H) + Complex.I • (H * W)
            = -(Complex.I • (H * (1 - W))) := by
              rw [Matrix.mul_sub, Matrix.mul_one, smul_sub, neg_sub, sub_eq_add_neg, add_comm]
          _ = 1 + W := hIH_exp
      have h1 : (1 - Complex.I • H) * W = W - Complex.I • (H * W) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      have h2 : -(1 + Complex.I • H) = -1 - Complex.I • H := by
        rw [neg_add, sub_eq_add_neg]
      rw [h1, h2]
      calc W - Complex.I • (H * W) = W + (-(Complex.I • (H * W))) := sub_eq_add_neg _ _
        _ = W + (-(1 + W) + -(Complex.I • H)) := by
            congr 1; rw [← hIH']; abel
        _ = -1 - Complex.I • H := by abel
    let eig : n → ℝ := hH_herm.eigenvalues
    let d_denom : n → ℂ := fun j ↦ 1 - Complex.I * (eig j : ℂ)
    have hd_ne : ∀ j, d_denom j ≠ 0 := fun j h0 ↦ by
      have hre := congrArg Complex.re h0
      simp [d_denom] at hre
    have hL_eq : 1 - Complex.I • H = V * Matrix.diagonal d_denom * Vᴴ := by
      rw [hspec, ← hVV]
      calc V * Vᴴ - Complex.I • (V * Matrix.diagonal (fun j ↦ (eig j : ℂ)) * Vᴴ)
          = V * 1 * Vᴴ - V * (Complex.I • Matrix.diagonal (fun j ↦ (eig j : ℂ))) * Vᴴ := by
            simp
        _ = V * (1 - Complex.I • Matrix.diagonal (fun j ↦ (eig j : ℂ))) * Vᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = V * Matrix.diagonal d_denom * Vᴴ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij, d_denom]
    have hR_eq : -(1 + Complex.I • H) =
        V * Matrix.diagonal (fun j ↦ -(1 + Complex.I * (eig j : ℂ))) * Vᴴ := by
      rw [hspec, ← hVV]
      calc -(V * Vᴴ + Complex.I • (V * Matrix.diagonal (fun j ↦ (eig j : ℂ)) * Vᴴ))
          = -(V * (1 + Complex.I • Matrix.diagonal (fun j ↦ (eig j : ℂ))) * Vᴴ) := by
            simp [Matrix.mul_add, Matrix.add_mul]
        _ = V * (-(1 + Complex.I • Matrix.diagonal (fun j ↦ (eig j : ℂ)))) * Vᴴ := by
            rw [← Matrix.neg_mul, ← Matrix.mul_neg]
        _ = V * Matrix.diagonal (fun j ↦ -(1 + Complex.I * (eig j : ℂ))) * Vᴴ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    let d_inv : Matrix n n ℂ := V * Matrix.diagonal (fun j ↦ (d_denom j)⁻¹) * Vᴴ
    have hd_inv_mul : d_inv * (1 - Complex.I • H) = 1 := by
      rw [hL_eq]
      simp only [d_inv, Matrix.mul_assoc]
      have hmid : Vᴴ * (V * (Matrix.diagonal d_denom * Vᴴ)) =
          Matrix.diagonal d_denom * Vᴴ := by
        rw [← Matrix.mul_assoc Vᴴ, hVV', Matrix.one_mul]
      rw [hmid, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have hid : Matrix.diagonal (fun i ↦ (d_denom i)⁻¹ * d_denom i) = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, inv_mul_cancel₀ (hd_ne i)]
        · simp [hij]
      rw [hid, Matrix.one_mul, hVV]
    have hW_eq : W =
        V * Matrix.diagonal (fun j ↦ -(1 + Complex.I * (eig j : ℂ)) / d_denom j) * Vᴴ := by
      calc W = (d_inv * (1 - Complex.I • H)) * W := by rw [hd_inv_mul, Matrix.one_mul]
        _ = d_inv * ((1 - Complex.I • H) * W) := by rw [Matrix.mul_assoc]
        _ = d_inv * (-(1 + Complex.I • H)) := by rw [hH_rel]
        _ = V * Matrix.diagonal (fun j ↦ -(1 + Complex.I * (eig j : ℂ)) / d_denom j) * Vᴴ := by
          rw [hR_eq]
          simp only [d_inv, Matrix.mul_assoc]
          congr 1
          rw [← Matrix.mul_assoc Vᴴ, hVV', Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
            Matrix.diagonal_mul_diagonal]
          congr 2; ext j; ring
    let μ : n → ℂ := fun j ↦ ζ * (-(1 + Complex.I * (eig j : ℂ)) / d_denom j)
    refine ⟨V, μ, hV, fun j ↦ ?_, ?_⟩
    · have hnorm_frac : ‖-(1 + Complex.I * (eig j : ℂ)) / d_denom j‖ = 1 := by
        rw [norm_div, norm_neg]
        have hnum_sq : ‖1 + Complex.I * (eig j : ℂ)‖ ^ 2 = 1 + (eig j) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        have hden_sq : ‖d_denom j‖ ^ 2 = 1 + (eig j) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [d_denom]; ring
        have hnum_eq : ‖1 + Complex.I * (eig j : ℂ)‖ = ‖d_denom j‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnum_sq.trans hden_sq.symm)
        rw [hnum_eq, div_self (norm_ne_zero_iff.mpr (hd_ne j))]
      rw [norm_mul, hζ_norm, hnorm_frac, mul_one]
    · calc U = ζ • W := by rw [smul_smul, mul_inv_cancel₀ hζ0, one_smul]
        _ = V * (ζ • Matrix.diagonal (fun j ↦ -(1 + Complex.I * (eig j : ℂ)) / d_denom j)) *
              Vᴴ := by
            rw [hW_eq, Matrix.mul_smul, Matrix.smul_mul]
        _ = V * Matrix.diagonal μ * Vᴴ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij, μ]

end UnitaryDiag

section FinitePosMaps

variable {n : Type*} [Finite n]

/-- Every positive linear map `Φ : Matrix n n ℂ →ₚ[ℂ] Matrix n n ℂ` is adjoint-preserving
(`[4, Lemma 2.3.1]`). -/
theorem positiveLinearMap_conjTranspose (Φ : Matrix n n ℂ →ₚ[ℂ] Matrix n n ℂ)
    (A : Matrix n n ℂ) : Φ Aᴴ = (Φ A)ᴴ := by
  classical
  let := Fintype.ofFinite n
  have hΦ_herm : ∀ H : Matrix n n ℂ, H.IsHermitian → (Φ H).IsHermitian := fun H hH ↦ by
    have hnorm := (isHermitian_neg_norm_le_and_le_norm hH).1
    have h1 : (‖H‖ • (1 : Matrix n n ℂ) + H).PosSemidef := by
      have hsub := Matrix.le_iff.mp hnorm
      simpa [sub_neg_eq_add, add_comm] using hsub
    have h2 : (‖H‖ • (1 : Matrix n n ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (norm_nonneg H)
    have hΦ1 : (Φ (‖H‖ • (1 : Matrix n n ℂ) + H)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (Φ.map_nonneg h1.nonneg)
    have hΦ2 : (Φ (‖H‖ • (1 : Matrix n n ℂ))).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (Φ.map_nonneg h2.nonneg)
    have hadd : Φ (‖H‖ • (1 : Matrix n n ℂ) + H) = Φ (‖H‖ • (1 : Matrix n n ℂ)) + Φ H :=
      map_add Φ _ _
    have hsub : Φ H = Φ (‖H‖ • (1 : Matrix n n ℂ) + H) - Φ (‖H‖ • (1 : Matrix n n ℂ)) := by
      rw [hadd, add_sub_cancel_left]
    rw [hsub]
    exact hΦ1.isHermitian.sub hΦ2.isHermitian
  let c : ℂ := ((1 / 2 : ℝ) : ℂ)
  let H₁ : Matrix n n ℂ := c • (A + Aᴴ)
  let H₂ : Matrix n n ℂ := (-c * Complex.I) • (A - Aᴴ)
  have hH₁ : H₁.IsHermitian := by
    change H₁ᴴ = H₁
    simp [H₁, c, add_comm]
  have hH₂ : H₂.IsHermitian := by
    change H₂ᴴ = H₂
    simp only [H₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    have hc : star (-c * Complex.I) = c * Complex.I := by
      simp [c, Complex.conj_I]
    rw [hc, neg_mul, neg_smul, ← smul_neg, neg_sub]
  have hA_eq : A = H₁ + Complex.I • H₂ := by
    simp only [H₁, H₂, smul_smul, c]
    have hI2 : Complex.I * (-((1 / 2 : ℝ) : ℂ) * Complex.I) = ((1 / 2 : ℝ) : ℂ) := by
      calc Complex.I * (-((1 / 2 : ℝ) : ℂ) * Complex.I)
          = -((1 / 2 : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -((1 / 2 : ℝ) : ℂ) * (-1) := by rw [Complex.I_mul_I]
        _ = ((1 / 2 : ℝ) : ℂ) := by ring
    rw [hI2, smul_add, smul_sub, add_assoc]
    have h2 : ((1 / 2 : ℝ) : ℂ) • Aᴴ + (((1 / 2 : ℝ) : ℂ) • A - ((1 / 2 : ℝ) : ℂ) • Aᴴ) =
        ((1 / 2 : ℝ) : ℂ) • A := by abel
    rw [h2, ← add_smul]
    norm_num
  have hAh_eq : Aᴴ = H₁ - Complex.I • H₂ := by
    calc Aᴴ = (H₁ + Complex.I • H₂)ᴴ := by rw [← hA_eq]
      _ = H₁ᴴ + (Complex.I • H₂)ᴴ := Matrix.conjTranspose_add _ _
      _ = H₁ - Complex.I • H₂ := by
        rw [hH₁.eq, Matrix.conjTranspose_smul, hH₂.eq, Complex.star_def, Complex.conj_I, neg_smul,
          sub_eq_add_neg]
  calc Φ Aᴴ = Φ (H₁ - Complex.I • H₂) := by rw [hAh_eq]
    _ = Φ H₁ - Complex.I • Φ H₂ := by simp only [map_sub, map_smul]
    _ = (Φ H₁ + Complex.I • Φ H₂)ᴴ := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, (hΦ_herm H₁ hH₁).eq,
          (hΦ_herm H₂ hH₂).eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    _ = (Φ A)ᴴ := by simp only [← map_smul, ← map_add, ← hA_eq]

private lemma fromBlocks_posSemidef_of_posSemidef_same {M : Matrix n n ℂ}
    (hM : M.PosSemidef) : (Matrix.fromBlocks M M M M).PosSemidef := by
  let := Fintype.ofFinite n
  have hM_herm : M.IsHermitian := hM.isHermitian
  have h_herm : (Matrix.fromBlocks M M M M).IsHermitian :=
    Matrix.IsHermitian.fromBlocks hM_herm hM_herm.eq hM_herm
  refine posSemidef_of_re_dotProduct_nonneg h_herm fun v ↦ ?_
  let u : n → ℂ := v ∘ Sum.inl + v ∘ Sum.inr
  have hm_l : ∀ i, (Matrix.fromBlocks M M M M *ᵥ v) (Sum.inl i) = (M *ᵥ u) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, u, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rfl
  have hm_r : ∀ i, (Matrix.fromBlocks M M M M *ᵥ v) (Sum.inr i) = (M *ᵥ u) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, u, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rfl
  have hv_eq : star v ⬝ᵥ (Matrix.fromBlocks M M M M *ᵥ v) = star u ⬝ᵥ (M *ᵥ u) := by
    simp only [dotProduct, Fintype.sum_sum_type, hm_l, hm_r, u, Pi.star_apply, Pi.add_apply,
      star_add, add_mul, Finset.sum_add_distrib]
    rfl
  rw [hv_eq]
  exact hM.re_dotProduct_nonneg u

end FinitePosMaps

section PositiveMapsAndAndo

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma positiveLinearMap_fromBlocks_unitary {A U : Matrix n n ℂ} (hA : A.PosSemidef)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (Φ : Matrix n n ℂ →ₚ[ℂ] Matrix n n ℂ) :
    (Matrix.fromBlocks (Φ A) (Φ (CFC.sqrt A * U * CFC.sqrt A))ᴴ
      (Φ (CFC.sqrt A * U * CFC.sqrt A)) (Φ A)).PosSemidef := by
  obtain ⟨V, μ, hV, hμ, hUV⟩ := unitary_spectral_diagonalization hU
  have hVV : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  have hS : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  let Q : n → Matrix n n ℂ :=
    fun j ↦ (CFC.sqrt A * V) * Matrix.diagonal (Pi.single j (1 : ℂ)) * (CFC.sqrt A * V)ᴴ
  have hQ_psd : ∀ j, (Q j).PosSemidef := fun j ↦ by
    have hDj : (Matrix.diagonal (Pi.single j (1 : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ by
        by_cases hij : i = j <;> simp [hij]
    exact hDj.mul_mul_conjTranspose_same (CFC.sqrt A * V)
  have hQ_sum : ∑ j, Q j = A := by
    have hdiag_sum : ∑ j : n, Matrix.diagonal (Pi.single j (1 : ℂ)) = (1 : Matrix n n ℂ) := by
      ext i k
      simp only [Matrix.sum_apply, Matrix.diagonal_apply]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    calc ∑ j, Q j = (CFC.sqrt A * V) * (∑ j, Matrix.diagonal (Pi.single j (1 : ℂ))) *
            (CFC.sqrt A * V)ᴴ := by
          simp only [Q, Matrix.sum_mul, Matrix.mul_sum]
      _ = CFC.sqrt A * (V * Vᴴ) * (CFC.sqrt A)ᴴ := by
          rw [hdiag_sum, Matrix.mul_one, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt A * CFC.sqrt A := by rw [hVV, Matrix.mul_one, hS.isHermitian.eq]
      _ = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hX_sum : CFC.sqrt A * U * CFC.sqrt A = ∑ j, μ j • Q j := by
    have hμ_diag : Matrix.diagonal μ = ∑ j : n, μ j • Matrix.diagonal (Pi.single j (1 : ℂ)) := by
      ext i k
      simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hik : i = k
      · subst hik; simp [Pi.single_apply, mul_ite]
      · simp [hik]
    calc CFC.sqrt A * U * CFC.sqrt A
        = (CFC.sqrt A * V) * Matrix.diagonal μ * (CFC.sqrt A * V)ᴴ := by
          rw [hUV, Matrix.conjTranspose_mul, hS.isHermitian.eq]
          simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt A * V) * (∑ j, μ j • Matrix.diagonal (Pi.single j (1 : ℂ))) *
            (CFC.sqrt A * V)ᴴ := by rw [hμ_diag]
      _ = ∑ j, μ j • Q j := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          simp only [Q, Matrix.smul_mul, Matrix.mul_smul]
  have hΦQ_psd : ∀ j, (Φ (Q j)).PosSemidef := fun j ↦
    Matrix.nonneg_iff_posSemidef.mp (Φ.map_nonneg (hQ_psd j).nonneg)
  have hΦA_psd : (Φ A).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (Φ.map_nonneg hA.nonneg)
  rw [posSemidef_fromBlocks_iff_inner hΦA_psd hΦA_psd]
  intro x y
  have hΦA_eq : Φ A = ∑ j, Φ (Q j) := by rw [← map_sum, hQ_sum]
  have hΦX_eq : Φ (CFC.sqrt A * U * CFC.sqrt A) = ∑ j, μ j • Φ (Q j) := by
    rw [hX_sum, map_sum]; simp_rw [map_smul]
  have h_each : ∀ j, ‖star y ⬝ᵥ (Φ (Q j) *ᵥ x)‖ ^ 2 ≤
      RCLike.re (star x ⬝ᵥ (Φ (Q j) *ᵥ x)) * RCLike.re (star y ⬝ᵥ (Φ (Q j) *ᵥ y)) := fun j ↦ by
    have hsame : (Matrix.fromBlocks (Φ (Q j)) (Φ (Q j))ᴴ (Φ (Q j)) (Φ (Q j))).PosSemidef := by
      have heq : Matrix.fromBlocks (Φ (Q j)) (Φ (Q j))ᴴ (Φ (Q j)) (Φ (Q j)) =
          Matrix.fromBlocks (Φ (Q j)) (Φ (Q j)) (Φ (Q j)) (Φ (Q j)) := by
        congr 1; exact (hΦQ_psd j).isHermitian.eq
      rw [heq]
      exact fromBlocks_posSemidef_of_posSemidef_same (hΦQ_psd j)
    exact (posSemidef_fromBlocks_iff_inner (hΦQ_psd j) (hΦQ_psd j)).mp hsame x y
  have h_sum_norm : ‖star y ⬝ᵥ (Φ (CFC.sqrt A * U * CFC.sqrt A) *ᵥ x)‖ ≤
      ∑ j, Real.sqrt (RCLike.re (star x ⬝ᵥ (Φ (Q j) *ᵥ x))) *
        Real.sqrt (RCLike.re (star y ⬝ᵥ (Φ (Q j) *ᵥ y))) := by
    rw [hΦX_eq, Matrix.sum_mulVec, dotProduct_sum]
    calc ‖∑ j, star y ⬝ᵥ ((μ j • Φ (Q j)) *ᵥ x)‖
        ≤ ∑ j, ‖star y ⬝ᵥ ((μ j • Φ (Q j)) *ᵥ x)‖ := norm_sum_le _ _
      _ = ∑ j, ‖star y ⬝ᵥ (Φ (Q j) *ᵥ x)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, hμ j, one_mul]
      _ ≤ ∑ j, Real.sqrt (RCLike.re (star x ⬝ᵥ (Φ (Q j) *ᵥ x))) *
            Real.sqrt (RCLike.re (star y ⬝ᵥ (Φ (Q j) *ᵥ y))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← Real.sqrt_mul ((hΦQ_psd j).re_dotProduct_nonneg x)]
          exact Real.le_sqrt_of_sq_le (h_each j)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
    (fun j ↦ Real.sqrt (RCLike.re (star x ⬝ᵥ (Φ (Q j) *ᵥ x))))
    (fun j ↦ Real.sqrt (RCLike.re (star y ⬝ᵥ (Φ (Q j) *ᵥ y))))
  have hx_sum : ∑ j, Real.sqrt (RCLike.re (star x ⬝ᵥ (Φ (Q j) *ᵥ x))) ^ 2 =
      RCLike.re (star x ⬝ᵥ (Φ A *ᵥ x)) := by
    rw [hΦA_eq, Matrix.sum_mulVec, dotProduct_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Real.sq_sqrt ((hΦQ_psd j).re_dotProduct_nonneg x)
  have hy_sum : ∑ j, Real.sqrt (RCLike.re (star y ⬝ᵥ (Φ (Q j) *ᵥ y))) ^ 2 =
      RCLike.re (star y ⬝ᵥ (Φ A *ᵥ y)) := by
    rw [hΦA_eq, Matrix.sum_mulVec, dotProduct_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Real.sq_sqrt ((hΦQ_psd j).re_dotProduct_nonneg y)
  have hsq : ‖star y ⬝ᵥ (Φ (CFC.sqrt A * U * CFC.sqrt A) *ᵥ x)‖ ^ 2 ≤
      (∑ j, Real.sqrt (RCLike.re (star x ⬝ᵥ (Φ (Q j) *ᵥ x))) *
        Real.sqrt (RCLike.re (star y ⬝ᵥ (Φ (Q j) *ᵥ y)))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h_sum_norm 2
  rw [hx_sum, hy_sum] at hcs
  exact hsq.trans hcs

private lemma contraction_eq_half_unitary_add_unitary {Y : Matrix n n ℂ} (hY : ‖Y‖ ≤ 1) :
    ∃ U₁ ∈ Matrix.unitaryGroup n ℂ, ∃ U₂ ∈ Matrix.unitaryGroup n ℂ,
      Y = ((1 / 2 : ℝ) : ℂ) • U₁ + ((1 / 2 : ℝ) : ℂ) • U₂ := by
  obtain ⟨W, hW, V, hV, hsvd⟩ := Matrix.exists_mem_unitaryGroup_eq_mul_diagonal_singularValues Y
  let d : n → ℝ := fun j ↦ (Matrix.toEuclideanLin Y).singularValues (Fintype.equivFin n j)
  have hd_nonneg : ∀ j, 0 ≤ d j := fun j ↦ LinearMap.singularValues_nonneg _ _
  have hd_le : ∀ j, d j ≤ 1 := fun j ↦ by
    have hWhW : Wᴴ * W = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
    have hVV : Vᴴ * V = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
    have hdiag : Wᴴ * Y * V = Matrix.diagonal (fun k ↦ (d k : ℂ)) := by
      conv_lhs => rw [hsvd]
      simp only [d, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ, hWhW, Matrix.one_mul, hVV, Matrix.mul_one]
      rfl
    have hj : (d j : ℂ) = (Wᴴ * Y * V) j j := by rw [hdiag, Matrix.diagonal_apply_eq]
    have hWh : Wᴴ ∈ Matrix.unitaryGroup n ℂ := (star ⟨W, hW⟩ : Matrix.unitaryGroup n ℂ).2
    calc d j ≤ ‖(d j : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
      _ = ‖(Wᴴ * Y * V) j j‖ := by rw [hj]
      _ ≤ ‖Wᴴ * Y * V‖ := Matrix.norm_apply_le_l2_opNorm _ j j
      _ = ‖Y‖ := by rw [l2_opNorm_mul_unitary hV, l2_opNorm_unitary_mul hWh]
      _ ≤ 1 := hY
  let μ₁ : n → ℂ := fun j ↦ (d j : ℂ) + Complex.I * (Real.sqrt (1 - d j ^ 2) : ℂ)
  let μ₂ : n → ℂ := fun j ↦ (d j : ℂ) - Complex.I * (Real.sqrt (1 - d j ^ 2) : ℂ)
  have h1d2 : ∀ j, 0 ≤ 1 - d j ^ 2 := fun j ↦ by nlinarith [hd_nonneg j, hd_le j]
  have hμ₁_sq : ∀ j, star (μ₁ j) * μ₁ j = 1 := fun j ↦ by
    have hsq : (Real.sqrt (1 - d j ^ 2) : ℂ) ^ 2 = ((1 - d j ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (h1d2 j)]
    simp only [μ₁, RCLike.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    calc ((d j : ℂ) + -Complex.I * (Real.sqrt (1 - d j ^ 2) : ℂ)) *
          ((d j : ℂ) + Complex.I * (Real.sqrt (1 - d j ^ 2) : ℂ))
        = (d j : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sqrt (1 - d j ^ 2) : ℂ) ^ 2 := by ring
      _ = ((d j ^ 2 : ℝ) : ℂ) - (-1) * ((1 - d j ^ 2 : ℝ) : ℂ) := by
          rw [Complex.I_sq, hsq]; push_cast; ring
      _ = 1 := by push_cast; ring
  have hμ₂_sq : ∀ j, star (μ₂ j) * μ₂ j = 1 := fun j ↦ by
    have hsq : (Real.sqrt (1 - d j ^ 2) : ℂ) ^ 2 = ((1 - d j ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (h1d2 j)]
    simp only [μ₂, RCLike.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    calc ((d j : ℂ) - -Complex.I * (Real.sqrt (1 - d j ^ 2) : ℂ)) *
          ((d j : ℂ) - Complex.I * (Real.sqrt (1 - d j ^ 2) : ℂ))
        = (d j : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sqrt (1 - d j ^ 2) : ℂ) ^ 2 := by ring
      _ = ((d j ^ 2 : ℝ) : ℂ) - (-1) * ((1 - d j ^ 2 : ℝ) : ℂ) := by
          rw [Complex.I_sq, hsq]; push_cast; ring
      _ = 1 := by push_cast; ring
  let U₁ : Matrix n n ℂ := W * Matrix.diagonal μ₁ * Vᴴ
  let U₂ : Matrix n n ℂ := W * Matrix.diagonal μ₂ * Vᴴ
  have hWW : W * Wᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW
  have hVV' : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hU₁ : U₁ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    calc U₁ * U₁ᴴ = W * Matrix.diagonal μ₁ * (Vᴴ * V) * (Matrix.diagonal μ₁)ᴴ * Wᴴ := by
          simp only [U₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = W * (Matrix.diagonal μ₁ * Matrix.diagonal (star μ₁)) * Wᴴ := by
          rw [hVV', Matrix.mul_one, Matrix.diagonal_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          have hd1 : Matrix.diagonal μ₁ * Matrix.diagonal (star μ₁) = 1 := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, mul_comm,
                hμ₁_sq i]
            · simp [hij]
          rw [hd1, Matrix.mul_one, hWW]
  have hU₂ : U₂ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    calc U₂ * U₂ᴴ = W * Matrix.diagonal μ₂ * (Vᴴ * V) * (Matrix.diagonal μ₂)ᴴ * Wᴴ := by
          simp only [U₂, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = W * (Matrix.diagonal μ₂ * Matrix.diagonal (star μ₂)) * Wᴴ := by
          rw [hVV', Matrix.mul_one, Matrix.diagonal_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          have hd1 : Matrix.diagonal μ₂ * Matrix.diagonal (star μ₂) = 1 := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, mul_comm,
                hμ₂_sq i]
            · simp [hij]
          rw [hd1, Matrix.mul_one, hWW]
  refine ⟨U₁, hU₁, U₂, hU₂, ?_⟩
  have hD : Matrix.diagonal (fun j ↦ (d j : ℂ)) =
      ((1 / 2 : ℝ) : ℂ) • Matrix.diagonal μ₁ + ((1 / 2 : ℝ) : ℂ) • Matrix.diagonal μ₂ := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, μ₁, μ₂]; push_cast; ring
    · simp [hij]
  rw [hsvd]
  change (W * Matrix.diagonal (fun j ↦ (d j : ℂ))) * Vᴴ =
    ((1 / 2 : ℝ) : ℂ) • U₁ + ((1 / 2 : ℝ) : ℂ) • U₂
  rw [hD]
  simp only [U₁, U₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

private lemma hermitianPseudoInverse_cfc_sqrt_mul_self {B : Matrix n n ℂ} (hB : B.PosSemidef) :
    (CFC.sqrt B).hermitianPseudoInverse * (CFC.sqrt B).hermitianPseudoInverse =
      B.hermitianPseudoInverse := by
  let S : Matrix n n ℂ := CFC.sqrt B
  let P : Matrix n n ℂ := S.hermitianPseudoInverse
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hSS : B = S * S := (CFC.sqrt_mul_sqrt_self B hB.nonneg).symm
  have hSPS : S * P * S = S := Matrix.mul_hermitianPseudoInverse_mul hS_herm
  have hPSP : P * S * P = P := Matrix.hermitianPseudoInverse_mul_self_mul S
  have hcomm : S * P = P * S := (Matrix.commute_hermitianPseudoInverse S).eq
  let D : Matrix n n ℂ := P * P
  have hBD : B * D = S * P := by
    calc B * D = (S * S) * (P * P) := by rw [hSS]
      _ = S * ((S * P) * P) := by simp only [Matrix.mul_assoc]
      _ = S * ((P * S) * P) := by rw [hcomm]
      _ = S * P := by rw [hPSP]
  have hDB : D * B = P * S := by
    calc D * B = (P * P) * (S * S) := by rw [hSS]
      _ = P * ((P * S) * S) := by simp only [Matrix.mul_assoc]
      _ = P * ((S * P) * S) := by rw [← hcomm]
      _ = P * S := by rw [hSPS]
  refine Matrix.eq_hermitianPseudoInverse_of_penrose hB.isHermitian ?_ ?_ ?_ ?_
  · calc B * D * B = (S * P) * (S * S) := by rw [hBD, hSS]
      _ = (S * P * S) * S := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hSPS, ← hSS]
  · calc D * B * D = (P * S) * (P * P) := by rw [hDB]
      _ = (P * S * P) * P := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hPSP]
  · rw [hBD]; exact Matrix.isHermitian_mul_hermitianPseudoInverse S
  · rw [hDB]; exact Matrix.isHermitian_hermitianPseudoInverse_mul S

private lemma hermitianRangeProj_le_one {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.hermitianRangeProj ≤ 1 := by
  have hP_herm : A.hermitianRangeProj.IsHermitian := Matrix.isHermitian_hermitianRangeProj A
  have hP_psd : A.hermitianRangeProj.PosSemidef := by
    have hsq : A.hermitianRangeProjᴴ * A.hermitianRangeProj = A.hermitianRangeProj := by
      rw [hP_herm.eq, Matrix.hermitianRangeProj_mul_self]
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hP_norm : ‖A.hermitianRangeProj‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact Matrix.opNorm_toEuclideanCLM_hermitianRangeProj_le_one (𝕜 := ℂ) hA
  exact hP_psd.l2_opNorm_le_one_iff.mp hP_norm

/-- Ando's block factorization `[13]`: for positive semidefinite `A, B`,
`Matrix.fromBlocks A Xᴴ X B` is positive semidefinite if and only if there exists a contraction `K`
(`‖K‖ ≤ 1`) such that `X = CFC.sqrt B * K * CFC.sqrt A`. -/
theorem fromBlocks_posSemidef_iff_exists_contraction {A B X : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A Xᴴ X B).PosSemidef ↔
      ∃ K : Matrix n n ℂ, ‖K‖ ≤ 1 ∧ X = CFC.sqrt B * K * CFC.sqrt A := by
  constructor
  · intro hM
    let K : Matrix n n ℂ :=
      (CFC.sqrt B).hermitianPseudoInverse * X * (CFC.sqrt A).hermitianPseudoInverse
    have hM' : (Matrix.fromBlocks A Xᴴ (Xᴴ)ᴴ B).PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hM
    have hM1 := Matrix.posSemidef_fromBlocks_iff_hermitianRangeProj₁₁.mp hM'
    have hPXh : A.hermitianRangeProj * Xᴴ = Xᴴ := hM1.2.1
    have hXP : X * A.hermitianRangeProj = X := by
      have h := congrArg Matrix.conjTranspose hPXh
      rwa [Matrix.conjTranspose_mul, (Matrix.isHermitian_hermitianRangeProj A).eq,
        Matrix.conjTranspose_conjTranspose] at h
    have hswap : (Matrix.fromBlocks B X Xᴴ A).PosSemidef := by
      have hperm : Matrix.fromBlocks B X Xᴴ A =
          (Matrix.fromBlocks A Xᴴ X B).submatrix Sum.swap Sum.swap := by
        ext (i | i) (j | j) <;> simp
      rw [hperm]
      exact hM.submatrix Sum.swap
    have hM2 := Matrix.posSemidef_fromBlocks_iff_hermitianRangeProj₁₁.mp hswap
    have hPX : B.hermitianRangeProj * X = X := hM2.2.1
    have hschur : Xᴴ * B.hermitianPseudoInverse * X ≤ A := by
      rw [Matrix.le_iff]
      simpa [Matrix.mul_assoc] using hM2.2.2
    have hX_eq : X = CFC.sqrt B * K * CFC.sqrt A := by
      calc X = B.hermitianRangeProj * X * A.hermitianRangeProj := by rw [hPX, hXP]
        _ = (CFC.sqrt B).hermitianRangeProj * X * (CFC.sqrt A).hermitianRangeProj := by
          rw [Matrix.hermitianRangeProj_cfc_sqrt hA, Matrix.hermitianRangeProj_cfc_sqrt hB]
        _ = (CFC.sqrt B * (CFC.sqrt B).hermitianPseudoInverse) * X *
              ((CFC.sqrt A).hermitianPseudoInverse * CFC.sqrt A) := by
          rw [Matrix.hermitianRangeProj_def, Matrix.hermitianRangeProj_def,
            (Matrix.commute_hermitianPseudoInverse (CFC.sqrt A)).eq]
        _ = CFC.sqrt B * K * CFC.sqrt A := by simp only [K, Matrix.mul_assoc]
    have hKK_le : Kᴴ * K ≤ 1 := by
      have hpinvA_herm : (CFC.sqrt A).hermitianPseudoInverse.IsHermitian :=
        Matrix.isHermitian_hermitianPseudoInverse _
      have hpinvB_herm : (CFC.sqrt B).hermitianPseudoInverse.IsHermitian :=
        Matrix.isHermitian_hermitianPseudoInverse _
      have hKK_eq : Kᴴ * K = (CFC.sqrt A).hermitianPseudoInverse *
          (Xᴴ * B.hermitianPseudoInverse * X) * (CFC.sqrt A).hermitianPseudoInverse := by
        calc
          Kᴴ * K = ((CFC.sqrt A).hermitianPseudoInverseᴴ * Xᴴ *
                (CFC.sqrt B).hermitianPseudoInverseᴴ) *
              ((CFC.sqrt B).hermitianPseudoInverse * X *
                (CFC.sqrt A).hermitianPseudoInverse) := by
            simp only [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (CFC.sqrt A).hermitianPseudoInverse *
                (Xᴴ * ((CFC.sqrt B).hermitianPseudoInverse *
                  (CFC.sqrt B).hermitianPseudoInverse) * X) *
                (CFC.sqrt A).hermitianPseudoInverse := by
            rw [hpinvA_herm.eq, hpinvB_herm.eq]; simp only [Matrix.mul_assoc]
          _ = (CFC.sqrt A).hermitianPseudoInverse *
                (Xᴴ * B.hermitianPseudoInverse * X) * (CFC.sqrt A).hermitianPseudoInverse := by
            rw [hermitianPseudoInverse_cfc_sqrt_mul_self hB]
      have hconj := conjugate_le_conjugate (CFC.sqrt A).hermitianPseudoInverse hschur
      rw [hpinvA_herm.eq, ← hKK_eq] at hconj
      have hApA : (CFC.sqrt A).hermitianPseudoInverse * A * (CFC.sqrt A).hermitianPseudoInverse =
          A.hermitianRangeProj := by
        calc
          (CFC.sqrt A).hermitianPseudoInverse * A * (CFC.sqrt A).hermitianPseudoInverse
              = (CFC.sqrt A).hermitianPseudoInverse * (CFC.sqrt A * CFC.sqrt A) *
                  (CFC.sqrt A).hermitianPseudoInverse := by
                rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
            _ = ((CFC.sqrt A).hermitianPseudoInverse * CFC.sqrt A) *
                  (CFC.sqrt A * (CFC.sqrt A).hermitianPseudoInverse) := by
                simp only [Matrix.mul_assoc]
            _ = (CFC.sqrt A).hermitianRangeProj * (CFC.sqrt A).hermitianRangeProj := by
                rw [Matrix.hermitianRangeProj_def,
                  (Matrix.commute_hermitianPseudoInverse (CFC.sqrt A)).eq]
            _ = A.hermitianRangeProj := by
                rw [Matrix.hermitianRangeProj_mul_self, Matrix.hermitianRangeProj_cfc_sqrt hA]
      rw [hApA] at hconj
      exact hconj.trans (hermitianRangeProj_le_one hA.isHermitian)
    have hK_norm : ‖K‖ ≤ 1 := by
      have hnorm2 : ‖K‖ ^ 2 = ‖Kᴴ * K‖ := by
        simpa only [Matrix.star_eq_conjTranspose, sq] using
          (CStarRing.norm_star_mul_self (x := K)).symm
      have hKK_norm : ‖Kᴴ * K‖ ≤ 1 :=
        (Matrix.posSemidef_conjTranspose_mul_self K).l2_opNorm_le_one_iff.mpr hKK_le
      nlinarith [norm_nonneg K]
    exact ⟨K, hK_norm, hX_eq⟩
  · rintro ⟨K, hK, rfl⟩
    have hSA : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    have hSB : (CFC.sqrt B).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
    rw [posSemidef_fromBlocks_iff_inner hA hB]
    intro x y
    let u : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (CFC.sqrt A *ᵥ x)
    let w : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (CFC.sqrt B *ᵥ y)
    have hdot : star y ⬝ᵥ ((CFC.sqrt B * K * CFC.sqrt A) *ᵥ x) =
        inner ℂ w ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) K u) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm _ (star w.ofLp)]
      have hw : CFC.sqrt B *ᵥ y = w.ofLp := rfl
      have hu : CFC.sqrt A *ᵥ x = u.ofLp := rfl
      change star y ⬝ᵥ ((CFC.sqrt B * K * CFC.sqrt A) *ᵥ x) = star w.ofLp ⬝ᵥ (K *ᵥ u.ofLp)
      rw [← hu, ← hw, Matrix.star_mulVec, hSB.isHermitian.eq, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hu_norm : ‖u‖ ^ 2 = RCLike.re (star x ⬝ᵥ (A *ᵥ x)) := by
      have hin : (‖u‖ ^ 2 : ℂ) = star u.ofLp ⬝ᵥ u.ofLp := by
        rw [dotProduct_comm (star u.ofLp), ← EuclideanSpace.inner_eq_star_dotProduct,
          inner_self_eq_norm_sq_to_K]; simp
      have hdot_u : star u.ofLp ⬝ᵥ u.ofLp = star x ⬝ᵥ (A *ᵥ x) := by
        have hu' : u.ofLp = CFC.sqrt A *ᵥ x := rfl
        rw [hu', Matrix.star_mulVec, hSA.isHermitian.eq, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self A hA.nonneg]
      have hre := congrArg RCLike.re (hin.trans hdot_u)
      simpa only [← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re] using hre
    have hw_norm : ‖w‖ ^ 2 = RCLike.re (star y ⬝ᵥ (B *ᵥ y)) := by
      have hin : (‖w‖ ^ 2 : ℂ) = star w.ofLp ⬝ᵥ w.ofLp := by
        rw [dotProduct_comm (star w.ofLp), ← EuclideanSpace.inner_eq_star_dotProduct,
          inner_self_eq_norm_sq_to_K]; simp
      have hdot_w : star w.ofLp ⬝ᵥ w.ofLp = star y ⬝ᵥ (B *ᵥ y) := by
        have hw' : w.ofLp = CFC.sqrt B *ᵥ y := rfl
        rw [hw', Matrix.star_mulVec, hSB.isHermitian.eq, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self B hB.nonneg]
      have hre := congrArg RCLike.re (hin.trans hdot_w)
      simpa only [← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re] using hre
    have hcs := norm_inner_le_norm (𝕜 := ℂ) w
      ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) K u)
    have hKu : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) K u‖ ≤ ‖u‖ := by
      calc ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) K u‖
          ≤ ‖K‖ * ‖u‖ := K.l2_opNorm_mulVec u
        _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg u)
        _ = ‖u‖ := one_mul _
    have hnorm : ‖inner ℂ w
          ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) K u)‖ ≤ ‖w‖ * ‖u‖ :=
      hcs.trans (mul_le_mul_of_nonneg_left hKu (norm_nonneg w))
    rw [hdot, ← hu_norm, ← hw_norm]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith [show (‖w‖ * ‖u‖) ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 by ring]

end PositiveMapsAndAndo

section FinitePositiveMaps

variable {n : Type*} [Finite n]

/-- Bhatia's positive linear map block-positivity result `[4, Exercise 3.2.2]`: if
`Matrix.fromBlocks A Xᴴ X A` is positive semidefinite and `Φ : Matrix n n ℂ →ₚ[ℂ] Matrix n n ℂ`,
then `Matrix.fromBlocks (Φ A) (Φ X)ᴴ (Φ X) (Φ A)` is positive semidefinite. -/
theorem positiveLinearMap_fromBlocks_posSemidef_of_eq {A X : Matrix n n ℂ}
    (hM : (Matrix.fromBlocks A Xᴴ X A).PosSemidef) (Φ : Matrix n n ℂ →ₚ[ℂ] Matrix n n ℂ) :
    (Matrix.fromBlocks (Φ A) (Φ X)ᴴ (Φ X) (Φ A)).PosSemidef := by
  classical
  let := Fintype.ofFinite n
  have hM' : (Matrix.fromBlocks A Xᴴ (Xᴴ)ᴴ A).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hM
  have hA : A.PosSemidef := (Matrix.posSemidef_fromBlocks_iff_hermitianRangeProj₁₁.mp hM').1
  obtain ⟨Y, hY, hX⟩ := (fromBlocks_posSemidef_iff_exists_contraction hA hA).mp hM
  obtain ⟨U₁, hU₁, U₂, hU₂, hYU⟩ := contraction_eq_half_unitary_add_unitary hY
  have hM₁ := positiveLinearMap_fromBlocks_unitary hA hU₁ Φ
  have hM₂ := positiveLinearMap_fromBlocks_unitary hA hU₂ Φ
  have hX_split : Φ X = (1 / 2 : ℝ) • Φ (CFC.sqrt A * U₁ * CFC.sqrt A) +
      (1 / 2 : ℝ) • Φ (CFC.sqrt A * U₂ * CFC.sqrt A) := by
    have hcoe : ∀ M : Matrix n n ℂ, ((1 / 2 : ℝ) : ℂ) • M = (1 / 2 : ℝ) • M := fun M ↦ by
      ext i j; simp [Complex.real_smul]
    have hX_c : Φ X = ((1 / 2 : ℝ) : ℂ) • Φ (CFC.sqrt A * U₁ * CFC.sqrt A) +
        ((1 / 2 : ℝ) : ℂ) • Φ (CFC.sqrt A * U₂ * CFC.sqrt A) := by
      rw [hX, hYU]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        map_add, map_smul]
    simpa only [hcoe] using hX_c
  have hM_split : Matrix.fromBlocks (Φ A) (Φ X)ᴴ (Φ X) (Φ A) =
      (1 / 2 : ℝ) • Matrix.fromBlocks (Φ A) (Φ (CFC.sqrt A * U₁ * CFC.sqrt A))ᴴ
          (Φ (CFC.sqrt A * U₁ * CFC.sqrt A)) (Φ A) +
        (1 / 2 : ℝ) • Matrix.fromBlocks (Φ A) (Φ (CFC.sqrt A * U₂ * CFC.sqrt A))ᴴ
          (Φ (CFC.sqrt A * U₂ * CFC.sqrt A)) (Φ A) := by
    have hΦA_split : Φ A = (1 / 2 : ℝ) • Φ A + (1 / 2 : ℝ) • Φ A := by
      rw [← add_smul]; norm_num
    have hΦXh_real : (Φ X)ᴴ = (1 / 2 : ℝ) • (Φ (CFC.sqrt A * U₁ * CFC.sqrt A))ᴴ +
        (1 / 2 : ℝ) • (Φ (CFC.sqrt A * U₂ * CFC.sqrt A))ᴴ := by
      rw [hX_split, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul]
      rfl
    rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    conv_lhs => rw [hΦA_split, hΦXh_real, hX_split]
  rw [hM_split]
  exact (hM₁.smul (by norm_num)).add (hM₂.smul (by norm_num))

end FinitePositiveMaps

end Papers.arxiv_2212_08288
