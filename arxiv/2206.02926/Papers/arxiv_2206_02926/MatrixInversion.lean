module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graeme W. Milton, Mihai Putinar, "A theory
   of composites perspective on matrix valued Stieltjes functions", arXiv:2206.02926,
   https://arxiv.org/abs/2206.02926, DOI: https://doi.org/10.1016/j.exmath.2022.12.005. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2206_02926.ClassG
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Range-Compressed Inversion and Partial McMillan Degree Drop

Formalizes the second half of Section 3 of Milton and Putinar (`arXiv:2206.02926`), establishing
Lemma 3.3 (`\ref{inversion}`) and Lemma 3.4 (`\ref{delta}`):

* For `R(z) = -∑_{j=1}^d C_j / (z + λ_j)` with `0 < λ_1 < ... < λ_d` and `C_j ≥ 0`, let `Π` be
  the orthogonal projection onto `V = range(C_1 + ... + C_d)`.
* Each `C_j` satisfies `Π C_j Π = C_j`, and the compressed inverse `[R]⁻¹(z) = (Π R(z) Π)⁻¹ ⊕ 0`
  coincides with the Moore–Penrose inverse `LinearMap.moorePenroseInverse` wherever `Π R(z) Π` is
  invertible on `V`.
* **Lemma 3.3 (`\ref{inversion}`)**: `-[R]⁻¹(z)` belongs to the class `𝒢`.
* **Lemma 3.4 (`\ref{delta}`)**: Whenever `δ(R) = ∑_{j=1}^d rank C_j > 0`, the partial McMillan
  degree strictly decreases: `δ(-[R]⁻¹) + rank(C_1 + ... + C_d) ≤ δ(R)`, so `δ(-[R]⁻¹) < δ(R)`.

## Main declarations

* `Papers.«arxiv-2206.02926».posSemidef_factor`: low-rank spectral factorization `H = L * Lᴴ` of a
  positive semidefinite matrix with `L` of column size `H.rank`.
* `Papers.«arxiv-2206.02926».partialInverse`: range-compressed inverse
  `[R]⁻¹(z) = Q_V (Q_Vᴴ R(z) Q_V)⁻¹ Q_Vᴴ`.
* `Papers.«arxiv-2206.02926».partialInverse_isMoorePenroseInverse`: identification with
  `LinearMap.moorePenroseInverse`.
* `Papers.«arxiv-2206.02926».exists_negPartialInverse_rep`,
  `Papers.«arxiv-2206.02926».isInClassG_neg_partialInverse`, and
  `Papers.«arxiv-2206.02926».isInClassG_neg_moorePenroseInverse`: Lemma 3.3 (`\ref{inversion}`).
* `Papers.«arxiv-2206.02926».partialMcMillanDegree_negPartialInverse_lt`: Lemma 3.4 (`\ref{delta}`).

## Source correspondence

* `RationalFunction11.tex`, Section 3 (Lemma 3.3 / `\label{inversion}` and Lemma 3.4 /
  `\label{delta}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_02926

open Complex Matrix
open scoped ComplexOrder

/-! ### Low-Rank Spectral Factorization and Range Projections -/

/-- Eigenvalues of a positive semidefinite complex matrix are nonnegative. -/
theorem posSemidef_eigenvalues_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.PosSemidef) (i : n) :
    0 ≤ hH.isHermitian.eigenvalues i := by
  have hev := hH.isHermitian.eigenvalues_eq i
  have hnonneg := posSemidef_dotProduct_mulVec_nonneg hH (⇑(hH.isHermitian.eigenvectorBasis i))
  rw [hev]
  exact (Complex.nonneg_iff.mp hnonneg).1

/-- Rank of a unitary-conjugated matrix `U * D * Uᴴ` equals `rank D`. -/
theorem rank_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (D : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ).rank = D.rank := by
  have hU₁ : IsUnit (U : Matrix n n ℂ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by
      have hdet : ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ).det = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using congrArg Matrix.det (Unitary.coe_mul_star_self U)
      rw [Matrix.det_mul] at hdet
      exact IsUnit.of_mul_eq_one _ hdet)
  have hU₂ : IsUnit (U : Matrix n n ℂ)ᴴ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by
      have hdet : ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)).det = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using congrArg Matrix.det (Unitary.coe_star_mul_self U)
      rw [Matrix.det_mul] at hdet
      exact IsUnit.of_mul_eq_one _ hdet)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU₂),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU₁)]

/-- Low-rank spectral factorization of a positive semidefinite matrix `H : Matrix n n ℂ`:
there exist `r = H.rank`, positive weights `w : Fin r → ℝ` (`0 < w k`), and
`L : Matrix n (Fin r) ℂ` such that `H = L * Lᴴ` and `Lᴴ * L = diagonal (w ·)`. -/
theorem posSemidef_factor {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.PosSemidef) :
    ∃ (r : ℕ) (w : Fin r → ℝ) (L : Matrix n (Fin r) ℂ),
      r = H.rank ∧ (∀ k, 0 < w k) ∧ H = L * Lᴴ ∧
      Lᴴ * L = diagonal (fun k => (w k : ℂ)) := by
  classical
  let U := hH.isHermitian.eigenvectorUnitary
  let d := hH.isHermitian.eigenvalues
  have hspec : H = (U : Matrix n n ℂ) * diagonal (RCLike.ofReal ∘ d) * (U : Matrix n n ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.isHermitian.spectral_theorem
  let K := {i : n // d i ≠ 0}
  have hrank : Fintype.card K = H.rank := by
    rw [hspec, rank_unitary_conj, Matrix.rank_diagonal]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    simp
  let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  refine ⟨Fintype.card K, fun k => d (e k).1,
    fun i k => (U : Matrix n n ℂ) i (e k).1 * (Real.sqrt (d (e k).1) : ℂ),
    hrank, ?_, ?_, ?_⟩
  · intro k
    have hge := posSemidef_eigenvalues_nonneg hH (e k).1
    exact lt_of_le_of_ne hge (Ne.symm (e k).2)
  · rw [hspec]
    ext i j
    have hLHS : ((U : Matrix n n ℂ) * (diagonal (RCLike.ofReal ∘ d) : Matrix n n ℂ) *
        (U : Matrix n n ℂ)ᴴ) i j =
        ∑ x : n, (U : Matrix n n ℂ) i x * (d x : ℂ) * star ((U : Matrix n n ℂ) j x) := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    have hsumK : ∑ k : Fin (Fintype.card K),
        ((U : Matrix n n ℂ) i (e k).1 * (Real.sqrt (d (e k).1) : ℂ)) *
          star ((U : Matrix n n ℂ) j (e k).1 * (Real.sqrt (d (e k).1) : ℂ)) =
        ∑ x : K, (U : Matrix n n ℂ) i x.1 * (d x.1 : ℂ) * star ((U : Matrix n n ℂ) j x.1) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : (Real.sqrt (d (e k).1) : ℂ) * (Real.sqrt (d (e k).1) : ℂ) = (d (e k).1 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (posSemidef_eigenvalues_nonneg hH (e k).1)]
      calc ((U : Matrix n n ℂ) i (e k).1 * (Real.sqrt (d (e k).1) : ℂ)) *
            star ((U : Matrix n n ℂ) j (e k).1 * (Real.sqrt (d (e k).1) : ℂ))
          = (U : Matrix n n ℂ) i (e k).1 *
              ((Real.sqrt (d (e k).1) : ℂ) * (Real.sqrt (d (e k).1) : ℂ)) *
              star ((U : Matrix n n ℂ) j (e k).1) := by
              rw [star_mul', Complex.star_def, Complex.conj_ofReal]
              ring
        _ = (U : Matrix n n ℂ) i (e k).1 * (d (e k).1 : ℂ) *
              star ((U : Matrix n n ℂ) j (e k).1) := by rw [hsq]
    rw [hLHS]
    symm
    refine Eq.trans ?_ (hsumK.trans ?_)
    · rfl
    · rw [← Finset.sum_subtype (Finset.univ.filter (fun x : n => d x ≠ 0))
        (fun _ => by simp)
        (fun x => (U : Matrix n n ℂ) i x * (d x : ℂ) * star ((U : Matrix n n ℂ) j x))]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
      simp [hx]
  · ext k₁ k₂
    have horth : ∑ i : n, star ((U : Matrix n n ℂ) i (e k₁).1) * (U : Matrix n n ℂ) i (e k₂).1 =
        if k₁ = k₂ then 1 else 0 := by
      have hu := congrFun (congrFun (Unitary.coe_star_mul_self U) (e k₁).1) (e k₂).1
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hu
      rw [hu]
      by_cases h : k₁ = k₂
      · simp [h]
      · have h' : (e k₁).1 ≠ (e k₂).1 := fun heq => h (e.injective (Subtype.ext heq))
        simp [h, h']
    simp only [Matrix.diagonal_apply]
    calc ∑ i : n, star ((U : Matrix n n ℂ) i (e k₁).1 * (Real.sqrt (d (e k₁).1) : ℂ)) *
          ((U : Matrix n n ℂ) i (e k₂).1 * (Real.sqrt (d (e k₂).1) : ℂ))
        = (Real.sqrt (d (e k₁).1) : ℂ) * (Real.sqrt (d (e k₂).1) : ℂ) *
            ∑ i : n, star ((U : Matrix n n ℂ) i (e k₁).1) * (U : Matrix n n ℂ) i (e k₂).1 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [star_mul', Complex.star_def, Complex.conj_ofReal]
              ring
      _ = (Real.sqrt (d (e k₁).1) : ℂ) * (Real.sqrt (d (e k₂).1) : ℂ) *
            (if k₁ = k₂ then 1 else 0) := by rw [horth]
      _ = if k₁ = k₂ then (d (e k₁).1 : ℂ) else 0 := by
            split_ifs with h
            · subst h
              rw [mul_one, ← Complex.ofReal_mul,
                Real.mul_self_sqrt (posSemidef_eigenvalues_nonneg hH (e k₁).1)]
            · simp

/-- If `H.PosSemidef` and `star y ⬝ᵥ (H *ᵥ y) = 0`, then `H *ᵥ y = 0`. -/
theorem posSemidef_mulVec_eq_zero_of_quad_eq_zero {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.PosSemidef) {y : n → ℂ}
    (hquad : star y ⬝ᵥ (H *ᵥ y) = 0) : H *ᵥ y = 0 := by
  classical
  obtain ⟨r, _, L, _, _, rfl, _⟩ := posSemidef_factor hH
  have hnorm : ∑ k : Fin r, Complex.normSq ((Lᴴ *ᵥ y) k) = 0 := by
    have hcalc : (∑ k : Fin r, ((Complex.normSq ((Lᴴ *ᵥ y) k) : ℝ) : ℂ)) = 0 := by
      calc (∑ k : Fin r, ((Complex.normSq ((Lᴴ *ᵥ y) k) : ℝ) : ℂ))
          = ∑ k : Fin r, star ((Lᴴ *ᵥ y) k) * (Lᴴ *ᵥ y) k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              apply Complex.ext
              · simp [Complex.normSq]
              · simp [Complex.normSq]; ring
        _ = star (Lᴴ *ᵥ y) ⬝ᵥ (Lᴴ *ᵥ y) := rfl
        _ = star y ⬝ᵥ ((L * Lᴴ) *ᵥ y) := by
              rw [Matrix.star_mulVec, conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
                ← Matrix.mulVec_mulVec]
        _ = 0 := hquad
    exact Complex.ofReal_eq_zero.mp (by simpa using hcalc)
  have hL : Lᴴ *ᵥ y = 0 := by
    ext k
    have hk : Complex.normSq ((Lᴴ *ᵥ y) k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hnorm k
        (Finset.mem_univ k)
    exact Complex.normSq_eq_zero.mp hk
  rw [← Matrix.mulVec_mulVec, hL, Matrix.mulVec_zero]

/-- If `0 ≤ H₁ ≤ H_sum` and `H_sum * P = H_sum` for a Hermitian matrix `P`, then `H₁ * P = H₁`
and `P * H₁ = H₁`. -/
theorem posSemidef_mul_proj_of_le_sum {n : Type*} [Fintype n]
    {H₁ H_sum P : Matrix n n ℂ} (hH₁ : H₁.PosSemidef) (hdiff : (H_sum - H₁).PosSemidef)
    (hP_herm : P.IsHermitian) (hP_sum : H_sum * P = H_sum) :
    H₁ * P = H₁ ∧ P * H₁ = H₁ := by
  classical
  have hmul : H₁ * P = H₁ := by
    ext i j
    set y : n → ℂ := (1 - P) *ᵥ Pi.single j 1
    have hHy : H_sum *ᵥ y = 0 := by
      calc H_sum *ᵥ ((1 - P) *ᵥ Pi.single j 1)
          = (H_sum * (1 - P)) *ᵥ Pi.single j 1 := Matrix.mulVec_mulVec _ _ _
        _ = (H_sum - H_sum * P) *ᵥ Pi.single j 1 := by rw [Matrix.mul_sub, Matrix.mul_one]
        _ = 0 := by rw [hP_sum, sub_self, Matrix.zero_mulVec]
    have hquad_sum : star y ⬝ᵥ (H_sum *ᵥ y) = 0 := by simp [hHy]
    have h1 := posSemidef_dotProduct_mulVec_nonneg hH₁ y
    have h2 := posSemidef_dotProduct_mulVec_nonneg hdiff y
    have hsplit : star y ⬝ᵥ (H_sum *ᵥ y) =
        star y ⬝ᵥ (H₁ *ᵥ y) + star y ⬝ᵥ ((H_sum - H₁) *ᵥ y) := by
      simp [Matrix.sub_mulVec]
    have hsum_eq : star y ⬝ᵥ ((H_sum - H₁) *ᵥ y) =
        star y ⬝ᵥ (H_sum *ᵥ y) - star y ⬝ᵥ (H₁ *ᵥ y) :=
      eq_sub_of_add_eq' hsplit.symm
    rw [hsum_eq, hquad_sum, zero_sub, Left.nonneg_neg_iff] at h2
    have hquad₁ : star y ⬝ᵥ (H₁ *ᵥ y) = 0 := le_antisymm h2 h1
    have hH₁y : H₁ *ᵥ y = 0 := posSemidef_mulVec_eq_zero_of_quad_eq_zero hH₁ hquad₁
    have hyi : (H₁ * (1 - P)) *ᵥ Pi.single j 1 = 0 := by
      rw [← Matrix.mulVec_mulVec]
      exact hH₁y
    have hyij := congrFun hyi i
    rw [Matrix.mulVec_single_one, Matrix.mul_sub, Matrix.mul_one] at hyij
    simp only [Matrix.col_apply, Matrix.sub_apply, Pi.zero_apply, sub_eq_zero] at hyij
    exact hyij.symm
  refine ⟨hmul, ?_⟩
  calc P * H₁ = (H₁ * P)ᴴ := by rw [conjTranspose_mul, hH₁.isHermitian, hP_herm]
    _ = H₁ᴴ := by rw [hmul]
    _ = H₁ := hH₁.isHermitian

/-- Range-compressed partial inverse `[R]⁻¹(z) = Q_V * (Q_Vᴴ * R(z) * Q_V)⁻¹ * Q_Vᴴ`
(`RationalFunction11.tex`, Lemma 3.3, lines 684–702). -/
noncomputable def partialInverse {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Q_V : Matrix n r ℂ) (R : ℂ → Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  Q_V * (Q_Vᴴ * R z * Q_V)⁻¹ * Q_Vᴴ

theorem partialInverse_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Q_V : Matrix n r ℂ) (R : ℂ → Matrix n n ℂ) (z : ℂ) :
    partialInverse Q_V R z = Q_V * (Q_Vᴴ * R z * Q_V)⁻¹ * Q_Vᴴ :=
  rfl

/-- Wherever `Π R(z) Π` is invertible on `V = range(Q_V)` and `Π R(z) = R(z) = R(z) Π` (with
`Π = Q_V Q_Vᴴ` and `Q_Vᴴ Q_V = 1`), `partialInverse Q_V R z` is the Moore–Penrose inverse
`LinearMap.moorePenroseInverse` of `R z` (`TauCeti.Analysis.InnerProductSpace.MoorePenrose`). -/
theorem partialInverse_isMoorePenroseInverse {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {Q_V : Matrix n r ℂ} (hQ : Q_Vᴴ * Q_V = 1)
    {R : ℂ → Matrix n n ℂ} {z : ℂ}
    (hleft : Q_V * Q_Vᴴ * R z = R z) (hright : R z * (Q_V * Q_Vᴴ) = R z)
    (hunit : IsUnit (Q_Vᴴ * R z * Q_V)) :
    (partialInverse Q_V R z).toEuclideanLin = (R z).toEuclideanLin.moorePenroseInverse := by
  refine (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse (R z).toEuclideanLin).mp ?_
  set S := Q_Vᴴ * R z * Q_V
  have hunit_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hS₁ : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit_det
  have hS₂ : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hunit_det
  have hproj : R z * partialInverse Q_V R z = Q_V * Q_Vᴴ := by
    calc R z * (Q_V * S⁻¹ * Q_Vᴴ)
        = (Q_V * Q_Vᴴ * R z) * (Q_V * S⁻¹ * Q_Vᴴ) := by rw [hleft]
      _ = Q_V * (Q_Vᴴ * R z * Q_V) * S⁻¹ * Q_Vᴴ := by simp only [Matrix.mul_assoc]
      _ = Q_V * (S * S⁻¹) * Q_Vᴴ := by simp only [S, Matrix.mul_assoc]
      _ = Q_V * Q_Vᴴ := by rw [hS₁, Matrix.mul_one]
  have hproj' : partialInverse Q_V R z * R z = Q_V * Q_Vᴴ := by
    calc (Q_V * S⁻¹ * Q_Vᴴ) * R z
        = (Q_V * S⁻¹ * Q_Vᴴ) * (R z * (Q_V * Q_Vᴴ)) := by rw [hright]
      _ = Q_V * S⁻¹ * (Q_Vᴴ * R z * Q_V) * Q_Vᴴ := by simp only [Matrix.mul_assoc]
      _ = Q_V * (S⁻¹ * S) * Q_Vᴴ := by simp only [S, Matrix.mul_assoc]
      _ = Q_V * Q_Vᴴ := by rw [hS₂, Matrix.mul_one]
  have hherm : (Q_V * Q_Vᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  refine Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose ?_ ?_ ?_ ?_
  · rw [hproj, hleft]
  · calc partialInverse Q_V R z * R z * partialInverse Q_V R z
        = (Q_V * Q_Vᴴ) * partialInverse Q_V R z := by rw [hproj']
      _ = (Q_V * Q_Vᴴ) * (Q_V * S⁻¹ * Q_Vᴴ) := rfl
      _ = Q_V * (Q_Vᴴ * Q_V) * S⁻¹ * Q_Vᴴ := by simp only [Matrix.mul_assoc]
      _ = partialInverse Q_V R z := by rw [hQ, Matrix.mul_one, partialInverse]
  · rw [hproj]; exact hherm
  · rw [hproj']; exact hherm

/-! ### Schur-Complement Spectral Realization (`Lemma 3.3` & `Lemma 3.4`) -/

/-- Pure-pole rational matrix function `R(z) = -∑_{j=1}^d C_j / (z + λ_j)` appearing in
Lemmas 3.3 and 3.4 (`RationalFunction11.tex`, line 679). -/
noncomputable def purePoleEval {n : Type*} {d : ℕ}
    (lam : Fin d → ℝ) (C : Fin d → Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  -∑ j, ((z + (lam j : ℂ))⁻¹) • C j

theorem purePoleEval_def {n : Type*} {d : ℕ}
    (lam : Fin d → ℝ) (C : Fin d → Matrix n n ℂ) (z : ℂ) :
    purePoleEval lam C z = -∑ j, ((z + (lam j : ℂ))⁻¹) • C j :=
  rfl

private def colVec {n m : Type*} (M : Matrix n m ℂ) (r : m) : Matrix n (Fin 1) ℂ :=
  fun i _ => M i r

private theorem rank_sum_weighted_cols_le {n m : Type*} [Fintype n]
    (s : Finset m) (w : m → ℝ) (M : Matrix n m ℂ) :
    (∑ r ∈ s, (w r) • ((colVec M r) * (colVec M r)ᴴ)).rank ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine (Matrix.rank_add_le _ _).trans ?_
    have h1 : ((w a) • ((colVec M a) * (colVec M a)ᴴ)).rank ≤ 1 := by
      by_cases hwa : w a = 0
      · simp [hwa]
      · have hsmul : (w a) • ((colVec M a) * (colVec M a)ᴴ) =
            (w a : ℂ) • ((colVec M a) * (colVec M a)ᴴ) := by
          ext i j
          simp [Complex.real_smul]
        rw [hsmul, rank_smul_of_ne_zero (Complex.ofReal_ne_zero.mpr hwa)]
        have hle := Matrix.rank_le_card_width (colVec M a)
        simpa using (Matrix.rank_mul_le_left (colVec M a) (colVec M a)ᴴ).trans hle
    omega

/-- Construction of the `ClassGRep` representing `-[R]⁻¹(z)` for
`R(z) = -∑_{j=1}^d C_j / (z + λ_j)` (`Lemma 3.3` and `Lemma 3.4`). -/
theorem exists_negPartialInverse_rep {n : Type*} [Fintype n]
    {d : ℕ} (lam : Fin d → ℝ) (C : Fin d → Matrix n n ℂ)
    (hlam_pos : ∀ j, 0 < lam j) (hC_pos : ∀ j, (C j).PosSemidef) :
    ∃ (σ m : ℕ) (Q_V : Matrix n (Fin σ) ℂ) (repInv : ClassGRep n m),
      σ = (∑ j, C j).rank ∧
      Q_Vᴴ * Q_V = 1 ∧
      (∀ j, Q_V * Q_Vᴴ * C j = C j ∧ C j * (Q_V * Q_Vᴴ) = C j) ∧
      repInv.A.rank = σ ∧
      repInv.partialMcMillanDegree + σ ≤ ∑ j, (C j).rank ∧
      ∀ z : ℂ, (∀ j, z + (lam j : ℂ) ≠ 0) → z ∉ repInv.poleSet →
        IsUnit (Q_Vᴴ * purePoleEval lam C z * Q_V) ∧
        -partialInverse Q_V (purePoleEval lam C) z = repInv.eval z := by
  classical
  set C_sum : Matrix n n ℂ := ∑ j, C j
  have hC_sum : C_sum.PosSemidef := Matrix.posSemidef_sum _ fun j _ => hC_pos j
  obtain ⟨σ, wC, L_C, hσ_rank, hwC_pos, hC_fac, hL_orth⟩ := posSemidef_factor hC_sum
  let D_inv_sqrt : Matrix (Fin σ) (Fin σ) ℂ := diagonal fun k => ((Real.sqrt (wC k))⁻¹ : ℂ)
  let D_sqrt : Matrix (Fin σ) (Fin σ) ℂ := diagonal fun k => (Real.sqrt (wC k) : ℂ)
  let Q_V : Matrix n (Fin σ) ℂ := L_C * D_inv_sqrt
  have hD_inv_herm : D_inv_sqrt.IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun k => by
      rw [IsSelfAdjoint, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hD_sqrt_herm : D_sqrt.IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun k => Complex.conj_ofReal _
  have hD_sqrt_mul_inv : D_sqrt * D_inv_sqrt = 1 := by
    ext i j
    simp only [D_sqrt, D_inv_sqrt, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hne : (Real.sqrt (wC i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hwC_pos i))
      rw [Finset.sum_eq_single i]
      · simp [hne]
      · intro b _ hb; simp [hb]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hib : i = b
      · have hbj : b ≠ j := fun h => hij (hib.trans h)
        simp [hib, hbj]
      · simp [hib]
  have hD_inv_mul_sqrt : D_inv_sqrt * D_sqrt = 1 := by
    ext i j
    simp only [D_sqrt, D_inv_sqrt, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hne : (Real.sqrt (wC i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hwC_pos i))
      rw [Finset.sum_eq_single i]
      · simp [hne]
      · intro b _ hb; simp [hb]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hib : i = b
      · have hbj : b ≠ j := fun h => hij (hib.trans h)
        simp [hib, hbj]
      · simp [hib]
  have hD_inv_unit : IsUnit D_inv_sqrt :=
    ⟨⟨D_inv_sqrt, D_sqrt, hD_inv_mul_sqrt, hD_sqrt_mul_inv⟩, rfl⟩
  have hD_sqrt_unit : IsUnit D_sqrt :=
    ⟨⟨D_sqrt, D_inv_sqrt, hD_sqrt_mul_inv, hD_inv_mul_sqrt⟩, rfl⟩
  have hDD_w : D_inv_sqrt * diagonal (fun k => (wC k : ℂ)) * D_inv_sqrt = 1 := by
    ext i j
    simp only [D_inv_sqrt, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hne : (Real.sqrt (wC i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hwC_pos i))
      have hsq : (Real.sqrt (wC i) : ℂ) * (Real.sqrt (wC i) : ℂ) = (wC i : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hwC_pos i).le]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          rw [← hsq]
          field_simp [hne]
        · intro b _ hb; simp [hb]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro b _ hb; simp [hb]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hbj : b = j
      · subst hbj
        simp only [↓reduceIte]
        have hsum0 : ∑ k : Fin σ, (if i = k then ((Real.sqrt (wC i))⁻¹ : ℂ) else 0) *
            (if k = b then (wC k : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hik : i = k
          · have hkb : k ≠ b := fun h => hij (hik.trans h)
            simp [hik, hkb]
          · simp [hik]
        rw [hsum0, zero_mul]
      · simp [hbj]
  have hQ_orth : Q_Vᴴ * Q_V = 1 := by
    calc Q_Vᴴ * Q_V = D_inv_sqrt * (L_Cᴴ * L_C) * D_inv_sqrt := by
          simp only [Q_V, conjTranspose_mul, Matrix.mul_assoc]
          rw [hD_inv_herm]
      _ = D_inv_sqrt * diagonal (fun k => (wC k : ℂ)) * D_inv_sqrt := by rw [hL_orth]
      _ = 1 := hDD_w
  have hQ_C_sum : C_sum * (Q_V * Q_Vᴴ) = C_sum := by
    have hcomm : diagonal (fun k => (wC k : ℂ)) * D_inv_sqrt =
        D_inv_sqrt * diagonal (fun k => (wC k : ℂ)) := by
      ext i j
      simp only [D_inv_sqrt, Matrix.mul_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro b _ hb; simp [hb]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
        · intro b _ hb; simp [hb.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · simp [hij]
    calc C_sum * (Q_V * Q_Vᴴ)
        = (L_C * L_Cᴴ) * (L_C * D_inv_sqrt * (L_C * D_inv_sqrt)ᴴ) := by rw [hC_fac]
      _ = L_C * ((L_Cᴴ * L_C) * D_inv_sqrt * D_inv_sqrt) * L_Cᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
          rw [hD_inv_herm]
      _ = L_C * (diagonal (fun k => (wC k : ℂ)) * D_inv_sqrt * D_inv_sqrt) * L_Cᴴ := by
          rw [hL_orth]
      _ = L_C * (D_inv_sqrt * diagonal (fun k => (wC k : ℂ)) * D_inv_sqrt) * L_Cᴴ := by
          rw [hcomm]
      _ = C_sum := by rw [hDD_w, Matrix.mul_one, ← hC_fac]
  have hQ_herm : (Q_V * Q_Vᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hQ_Cj : ∀ j, Q_V * Q_Vᴴ * C j = C j ∧ C j * (Q_V * Q_Vᴴ) = C j := by
    intro j
    have hdiff : (C_sum - C j).PosSemidef := by
      have hsub : C_sum - C j = ∑ i ∈ Finset.univ.erase j, C i := by
        dsimp only [C_sum]
        rw [← Finset.add_sum_erase Finset.univ C (Finset.mem_univ j), add_sub_cancel_left]
      rw [hsub]
      exact Matrix.posSemidef_sum _ fun i _ => hC_pos i
    have h := posSemidef_mul_proj_of_le_sum (hC_pos j) hdiff hQ_herm hQ_C_sum
    exact ⟨h.2, h.1⟩
  let B_hat : Fin d → Matrix (Fin σ) (Fin σ) ℂ := fun j =>
    D_inv_sqrt * (Q_Vᴴ * C j * Q_V) * D_inv_sqrt
  have hB_hat_pos : ∀ j, (B_hat j).PosSemidef := by
    intro j
    have h1 : (Q_Vᴴ * C j * Q_V).PosSemidef := posSemidef_conjTranspose_mul_mul (hC_pos j) Q_V
    have h2 := posSemidef_conjTranspose_mul_mul h1 D_inv_sqrt
    rw [hD_inv_herm] at h2
    exact h2
  have hB_hat_sum : ∑ j, B_hat j = 1 := by
    have hQCQ : Q_Vᴴ * C_sum * Q_V = diagonal (fun k => (wC k : ℂ)) := by
      calc Q_Vᴴ * C_sum * Q_V
          = D_inv_sqrt * (L_Cᴴ * (L_C * L_Cᴴ) * L_C) * D_inv_sqrt := by
              simp only [Q_V, conjTranspose_mul, hC_fac, Matrix.mul_assoc]
              rw [hD_inv_herm]
        _ = D_inv_sqrt * ((L_Cᴴ * L_C) * (L_Cᴴ * L_C)) * D_inv_sqrt := by
              simp only [Matrix.mul_assoc]
        _ = D_inv_sqrt * (diagonal (fun k => (wC k : ℂ)) * diagonal (fun k => (wC k : ℂ))) *
              D_inv_sqrt := by rw [hL_orth]
        _ = (D_inv_sqrt * diagonal (fun k => (wC k : ℂ)) * D_inv_sqrt) *
              diagonal (fun k => (wC k : ℂ)) := by
              have hcomm : diagonal (fun k => (wC k : ℂ)) * D_inv_sqrt =
                  D_inv_sqrt * diagonal (fun k => (wC k : ℂ)) := by
                ext i j
                simp only [D_inv_sqrt, Matrix.mul_apply, Matrix.diagonal_apply]
                by_cases hij : i = j
                · subst hij
                  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
                  · simp [mul_comm]
                  · intro b _ hb; simp [hb]
                  · intro hi; exact (hi (Finset.mem_univ i)).elim
                  · intro b _ hb; simp [hb.symm]
                  · intro hi; exact (hi (Finset.mem_univ i)).elim
                · simp [hij]
              calc D_inv_sqrt * (diagonal (fun k => (wC k : ℂ)) * diagonal (fun k => (wC k : ℂ))) *
                    D_inv_sqrt
                  = D_inv_sqrt * diagonal (fun k => (wC k : ℂ)) *
                      (diagonal (fun k => (wC k : ℂ)) * D_inv_sqrt) := by
                      simp only [Matrix.mul_assoc]
                _ = (D_inv_sqrt * diagonal (fun k => (wC k : ℂ)) * D_inv_sqrt) *
                      diagonal (fun k => (wC k : ℂ)) := by
                      rw [hcomm]
                      simp only [Matrix.mul_assoc]
        _ = diagonal (fun k => (wC k : ℂ)) := by rw [hDD_w, Matrix.one_mul]
    calc ∑ j, B_hat j
        = D_inv_sqrt * (Q_Vᴴ * C_sum * Q_V) * D_inv_sqrt := by
            simp only [B_hat, C_sum, Matrix.mul_sum, Matrix.sum_mul]
      _ = 1 := by rw [hQCQ, hDD_w]
  have hB_hat_rank : ∀ j, (B_hat j).rank = (C j).rank := by
    intro j
    have h1 : (B_hat j).rank = (Q_Vᴴ * C j * Q_V).rank := by
      dsimp only [B_hat]
      have hu := (Matrix.isUnit_iff_isUnit_det _).mp hD_inv_unit
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu]
    rw [h1]
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · have hrec : C j = Q_V * (Q_Vᴴ * C j * Q_V) * Q_Vᴴ := by
        calc C j = (Q_V * Q_Vᴴ) * C j * (Q_V * Q_Vᴴ) := by
              rw [(hQ_Cj j).1, (hQ_Cj j).2]
          _ = Q_V * (Q_Vᴴ * C j * Q_V) * Q_Vᴴ := by simp only [Matrix.mul_assoc]
      conv_lhs => rw [hrec]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  choose rB _ WB hrB_rank _ hWB_fac _ using fun j => posSemidef_factor (hB_hat_pos j)
  let ℋ := Σ j : Fin d, Fin (rB j)
  have hℋ_card : Fintype.card ℋ = ∑ j, (C j).rank := by
    simp [ℋ, Fintype.card_sigma, hrB_rank, hB_hat_rank]
  let W : Matrix (Fin σ) ℋ ℂ := fun i h => WB h.1 i h.2
  let Λ : ℋ → ℝ := fun h => lam h.1
  have hW_orth : W * Wᴴ = 1 := by
    calc W * Wᴴ = ∑ j : Fin d, WB j * (WB j)ᴴ := by
          ext i₁ i₂
          have h1 : (W * Wᴴ) i₁ i₂ =
              ∑ h : (j : Fin d) × Fin (rB j), WB h.1 i₁ h.2 * star (WB h.1 i₂ h.2) := rfl
          have h2 : (∑ j : Fin d, WB j * (WB j)ᴴ) i₁ i₂ =
              ∑ c : Fin d, ∑ j : Fin (rB c), WB c i₁ j * star (WB c i₂ j) := by
            simp only [Matrix.sum_apply]
            rfl
          rw [h1, h2]
          exact Fintype.sum_sigma
            (fun h : (j : Fin d) × Fin (rB j) => WB h.1 i₁ h.2 * star (WB h.1 i₂ h.2))
      _ = ∑ j : Fin d, B_hat j := Finset.sum_congr rfl fun j _ => (hWB_fac j).symm
      _ = 1 := hB_hat_sum
  have hσ_le_ℋ : σ ≤ Fintype.card ℋ := by
    have hrk : (W * Wᴴ).rank ≤ Fintype.card ℋ :=
      (Matrix.rank_mul_le_left W Wᴴ).trans (Matrix.rank_le_card_width W)
    rw [hW_orth, Matrix.rank_one, Fintype.card_fin] at hrk
    exact hrk
  let p := Fintype.card ℋ - σ
  have hsum_card : Fintype.card (Fin σ ⊕ Fin p) = Fintype.card ℋ := by
    simp only [Fintype.card_sum, Fintype.card_fin, p]
    omega
  let v₀ : Fin σ ⊕ Fin p → EuclideanSpace ℂ ℋ
    | Sum.inl i => WithLp.toLp 2 (fun h => star (W i h))
    | Sum.inr _ => 0
  have hv₀_orth : Orthonormal ℂ ((Set.range (Sum.inl : Fin σ → Fin σ ⊕ Fin p)).domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i₁, rfl⟩ ⟨_, i₂, rfl⟩
    have hinner := congrFun (congrFun hW_orth i₁) i₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hinner
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [↓reduceIte, Set.domRestrict_apply, v₀]
      set vec := WithLp.toLp 2 (fun h => star (W i₁ h))
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [vec, dotProduct, mul_comm] using hinner
    · have hne : (⟨Sum.inl i₁, ⟨i₁, rfl⟩⟩ : Set.range (Sum.inl : Fin σ → Fin σ ⊕ Fin p)) ≠
          ⟨Sum.inl i₂, ⟨i₂, rfl⟩⟩ := by
        intro heq
        exact hi (Sum.inl.inj (Subtype.mk.inj heq))
      simpa [v₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, hi, hne]
        using hinner
  obtain ⟨b_ext, hb_ext⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := EuclideanSpace ℂ ℋ) (by simp [hsum_card]) hv₀_orth
  let W_perp : Matrix (Fin p) ℋ ℂ := fun k h => star (b_ext (Sum.inr k) h)
  let U_all : Matrix (Fin σ ⊕ Fin p) ℋ ℂ
    | Sum.inl i, h => W i h
    | Sum.inr k, h => W_perp k h
  have hU_inl : ∀ i h, U_all (Sum.inl i) h = W i h := fun _ _ => rfl
  have hU_inr : ∀ k h, U_all (Sum.inr k) h = W_perp k h := fun _ _ => rfl
  have hU_mul_star : U_all * U_allᴴ = 1 := by
    ext x y
    have hrow : ∀ u : Fin σ ⊕ Fin p, (fun h => star (U_all u h)) = ⇑(b_ext u) := by
      intro u
      cases u with
      | inl i =>
        have hb := hb_ext (Sum.inl i) ⟨i, rfl⟩
        ext h
        exact (congrFun (congrArg WithLp.ofLp hb) h).symm
      | inr k =>
        ext h
        simp [hU_inr, W_perp]
    have hinner : inner ℂ (b_ext x) (b_ext y) = if x = y then (1 : ℂ) else 0 := by
      by_cases hxy : x = y
      · subst hxy
        simp [inner_self_eq_norm_sq_to_K, b_ext.orthonormal.1 x]
      · simp [hxy, b_ext.orthonormal.2 hxy]
    have h1 := congrFun (hrow x)
    have h2 := congrFun (hrow y)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    have hrew : ∑ h : ℋ, U_all x h * star (U_all y h) =
        ∑ h : ℋ, star ((b_ext x).ofLp h) * (b_ext y).ofLp h := by
      refine Finset.sum_congr rfl fun h _ => ?_
      have hx' : U_all x h = star ((b_ext x).ofLp h) := by
        simpa using congrArg star (h1 h)
      have hy' : star (U_all y h) = (b_ext y).ofLp h := h2 h
      rw [hx', hy']
    rw [hrew]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hinner
  have hU_star_mul : U_allᴴ * U_all = 1 := by
    let e : Fin σ ⊕ Fin p ≃ ℋ := Fintype.equivOfCardEq hsum_card
    let U_sq : Matrix (Fin σ ⊕ Fin p) (Fin σ ⊕ Fin p) ℂ := U_all.reindex (Equiv.refl _) e.symm
    have hsq1 : U_sq * U_sqᴴ = 1 := by
      ext x y
      change ∑ k : Fin σ ⊕ Fin p, U_all x (e k) * star (U_all y (e k)) = if x = y then 1 else 0
      rw [e.sum_comp (fun h => U_all x h * star (U_all y h))]
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hU_mul_star x) y
    have hdet_ne : U_sq.det ≠ 0 := by
      intro h0
      have hdet_mul : U_sq.det * U_sqᴴ.det = 1 := by
        rw [← Matrix.det_mul, hsq1, Matrix.det_one]
      rw [h0, zero_mul] at hdet_mul
      exact zero_ne_one hdet_mul
    have hsq_unit : IsUnit U_sq := (Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit
    have hsq2 : U_sqᴴ * U_sq = 1 := by
      have hleft : U_sq * (U_sqᴴ * U_sq) =
          U_sq * (1 : Matrix (Fin σ ⊕ Fin p) (Fin σ ⊕ Fin p) ℂ) := by
        rw [← Matrix.mul_assoc, hsq1, Matrix.one_mul, Matrix.mul_one]
      exact (IsUnit.mul_right_inj hsq_unit).mp hleft
    ext h₁ h₂
    have h12 := congrFun (congrFun hsq2 (e.symm h₁)) (e.symm h₂)
    simpa [U_sq, Matrix.reindex_apply, Matrix.mul_apply, Matrix.one_apply] using h12
  have hW_perp_orth : W_perp * W_perpᴴ = 1 := by
    ext k₁ k₂
    have h := congrFun (congrFun hU_mul_star (Sum.inr k₁)) (Sum.inr k₂)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hU_inr,
      Sum.inr.injEq] using h
  have hW_W_perp : W * W_perpᴴ = 0 := by
    ext i k
    have h := congrFun (congrFun hU_mul_star (Sum.inl i)) (Sum.inr k)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.zero_apply,
      hU_inl, hU_inr, reduceCtorEq, ↓reduceIte] using h
  have hW_perp_W : W_perp * Wᴴ = 0 := by
    ext k i
    have h := congrFun (congrFun hU_mul_star (Sum.inr k)) (Sum.inl i)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.zero_apply,
      hU_inl, hU_inr, reduceCtorEq, ↓reduceIte] using h
  let diagΛ : Matrix ℋ ℋ ℂ := diagonal fun h => (Λ h : ℂ)
  let D₁₁ : Matrix (Fin σ) (Fin σ) ℂ := W * diagΛ * Wᴴ
  let D₁₂ : Matrix (Fin σ) (Fin p) ℂ := W * diagΛ * W_perpᴴ
  let D₂₂ : Matrix (Fin p) (Fin p) ℂ := W_perp * diagΛ * W_perpᴴ
  have hD₁₁_pos : D₁₁.PosSemidef := by
    have hdiag : diagΛ.PosSemidef :=
      Matrix.PosSemidef.diagonal fun h => by simpa [Λ] using (hlam_pos h.1).le
    exact posSemidef_mul_mul_conjTranspose hdiag W
  have hD₂₂_pos : D₂₂.PosSemidef := by
    have hdiag : diagΛ.PosSemidef :=
      Matrix.PosSemidef.diagonal fun h => by simpa [Λ] using (hlam_pos h.1).le
    exact posSemidef_mul_mul_conjTranspose hdiag W_perp
  have hD₂₂_posDef : D₂₂.PosDef := by
    refine ⟨hD₂₂_pos.1, fun x hx => ?_⟩
    have hnonneg := hD₂₂_pos.2 x
    refine lt_of_le_of_ne hnonneg ?_
    intro heq
    set v : Fin p → ℂ := fun k => x k
    have hv : v ≠ 0 := by
      intro hv0
      apply hx
      ext k
      exact congrFun hv0 k
    have hquad : star v ⬝ᵥ (D₂₂ *ᵥ v) = 0 := by
      have h' : x.sum (fun i xi => x.sum fun j xj => star xi * D₂₂ i j * xj) = 0 := heq.symm
      simpa [dotProduct, Matrix.mulVec, Finsupp.sum_fintype, Finset.mul_sum, mul_assoc] using h'
    have hD₂₂v : D₂₂ *ᵥ v = 0 := posSemidef_mulVec_eq_zero_of_quad_eq_zero hD₂₂_pos hquad
    have hinner0 : star v ⬝ᵥ (D₂₂ *ᵥ v) = 0 := by simp [hD₂₂v]
    have hsum0 : ∑ h : ℋ, (Λ h : ℂ) *
        ((Complex.normSq ((W_perpᴴ *ᵥ v) h) : ℝ) : ℂ) = 0 := by
      calc ∑ h : ℋ, (Λ h : ℂ) * ((Complex.normSq ((W_perpᴴ *ᵥ v) h) : ℝ) : ℂ)
          = ∑ h : ℋ, star ((W_perpᴴ *ᵥ v) h) * ((Λ h : ℂ) * (W_perpᴴ *ᵥ v) h) := by
              refine Finset.sum_congr rfl fun h _ => ?_
              have hnsq : ((Complex.normSq ((W_perpᴴ *ᵥ v) h) : ℝ) : ℂ) =
                  star ((W_perpᴴ *ᵥ v) h) * (W_perpᴴ *ᵥ v) h := by
                apply Complex.ext <;> simp [Complex.normSq]; ring
              rw [hnsq]
              ring
        _ = star (W_perpᴴ *ᵥ v) ⬝ᵥ (diagΛ *ᵥ (W_perpᴴ *ᵥ v)) := by
              simp [dotProduct, diagΛ, Matrix.mulVec_diagonal]
        _ = star v ⬝ᵥ (D₂₂ *ᵥ v) := by
              rw [Matrix.star_mulVec, conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
              simp only [D₂₂, ← Matrix.mulVec_mulVec]
        _ = 0 := hinner0
    have hre0 : ∑ h : ℋ, Λ h * Complex.normSq ((W_perpᴴ *ᵥ v) h) = 0 := by
      have hre := congrArg Complex.re hsum0
      simpa using hre
    have hWv : W_perpᴴ *ᵥ v = 0 := by
      ext h
      have hterm : Λ h * Complex.normSq ((W_perpᴴ *ᵥ v) h) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun h' _ =>
          mul_nonneg (hlam_pos h'.1).le (Complex.normSq_nonneg _)).mp hre0 h (Finset.mem_univ h)
      have hnsq : Complex.normSq ((W_perpᴴ *ᵥ v) h) = 0 :=
        (mul_eq_zero.mp hterm).resolve_left (hlam_pos h.1).ne'
      exact Complex.normSq_eq_zero.mp hnsq
    apply hv
    calc v = (1 : Matrix (Fin p) (Fin p) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (W_perp * W_perpᴴ) *ᵥ v := by rw [hW_perp_orth]
      _ = W_perp *ᵥ (W_perpᴴ *ᵥ v) := (Matrix.mulVec_mulVec v W_perp W_perpᴴ).symm
      _ = 0 := by rw [hWv, Matrix.mulVec_zero]
  obtain ⟨m, μ, L₂, hm_rank, hμ_pos, hD₂₂_fac, hL₂_orth⟩ := posSemidef_factor hD₂₂_pos
  have hm_le_p : m ≤ p := by
    rw [hm_rank]
    simpa using Matrix.rank_le_height D₂₂
  have hD₂₂_unit : IsUnit D₂₂ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hD₂₂_posDef.det_pos.ne'.isUnit
  have hL₂_proj : L₂ * diagonal (fun r => ((μ r : ℂ)⁻¹)) * L₂ᴴ = 1 := by
    have hdiag_inv_mul :
        diagonal (fun r => ((μ r : ℂ)⁻¹)) * diagonal (fun r => (μ r : ℂ)) =
          (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext r₁ r₂
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hr : r₁ = r₂
      · subst hr
        rw [Finset.sum_eq_single r₁]
        · simp [(hμ_pos r₁).ne']
        · intro b _ hb; simp [hb]
        · intro hi; exact (hi (Finset.mem_univ r₁)).elim
      · simp [hr]
    have hprod : (L₂ * diagonal (fun r => ((μ r : ℂ)⁻¹)) * L₂ᴴ) * D₂₂ = D₂₂ := by
      rw [hD₂₂_fac]
      calc (L₂ * diagonal (fun r => ((μ r : ℂ)⁻¹)) * L₂ᴴ) * (L₂ * L₂ᴴ)
          = L₂ * (diagonal (fun r => ((μ r : ℂ)⁻¹)) * (L₂ᴴ * L₂)) * L₂ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = L₂ * (diagonal (fun r => ((μ r : ℂ)⁻¹)) * diagonal (fun r => (μ r : ℂ))) * L₂ᴴ := by
              rw [hL₂_orth]
        _ = L₂ * (1 : Matrix (Fin m) (Fin m) ℂ) * L₂ᴴ := by rw [hdiag_inv_mul]
        _ = L₂ * L₂ᴴ := by rw [Matrix.mul_one]
    exact (IsUnit.mul_left_inj hD₂₂_unit).mp (hprod.trans (Matrix.one_mul D₂₂).symm)
  let μSet : Finset ℝ := Finset.univ.image μ
  let m' := μSet.card
  let eμ : Fin m' ≃o μSet := μSet.orderIsoOfFin rfl
  let lam_new : Fin m' → ℝ := fun k => (eμ k).1
  have hlam_new_pos : ∀ k, 0 < lam_new k := by
    intro k
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (eμ k).2
    dsimp only [lam_new]
    rw [← hr]
    exact hμ_pos r
  have hlam_new_inj : Function.Injective lam_new := fun _ _ h => eμ.injective (Subtype.ext h)
  let M_col : Matrix n (Fin m) ℂ := Q_V * D_inv_sqrt * D₁₂ * L₂
  let C_new : Fin m' → Matrix n n ℂ := fun k =>
    ∑ r ∈ Finset.univ.filter (fun r : Fin m => μ r = lam_new k),
      ((μ r)⁻¹ : ℝ) • ((colVec M_col r) * (colVec M_col r)ᴴ)
  have hC_new_pos : ∀ k, (C_new k).PosSemidef := by
    intro k
    refine Matrix.posSemidef_sum _ fun r _ => ?_
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef := Matrix.PosSemidef.one
    refine posSemidef_smul_real ?_ (inv_nonneg.mpr (hμ_pos r).le)
    simpa using posSemidef_mul_mul_conjTranspose h1 (colVec M_col r)
  let A_new : Matrix n n ℂ := Q_V * D_inv_sqrt * D_inv_sqrt * Q_Vᴴ
  let B_new : Matrix n n ℂ := Q_V * D_inv_sqrt * D₁₁ * D_inv_sqrt * Q_Vᴴ
  have hA_new_pos : A_new.PosSemidef := by
    have h1 : (1 : Matrix (Fin σ) (Fin σ) ℂ).PosSemidef := Matrix.PosSemidef.one
    have h2 : (D_inv_sqrt * D_inv_sqrt).PosSemidef := by
      have h2' := posSemidef_mul_mul_conjTranspose h1 D_inv_sqrt
      rw [Matrix.mul_one, hD_inv_herm] at h2'
      exact h2'
    simpa only [A_new, Matrix.mul_assoc] using posSemidef_mul_mul_conjTranspose h2 Q_V
  have hB_new_pos : B_new.PosSemidef := by
    have h1 : (D_inv_sqrt * D₁₁ * D_inv_sqrt).PosSemidef := by
      have h1' := posSemidef_conjTranspose_mul_mul hD₁₁_pos D_inv_sqrt
      rw [hD_inv_herm] at h1'
      exact h1'
    simpa only [B_new, Matrix.mul_assoc] using posSemidef_mul_mul_conjTranspose h1 Q_V
  -- Master Schur-complement identity valid for every `z` avoiding `{-λ_j}` and `{-μ_k}`.
  have hschur_all : ∀ z : ℂ, (∀ j, z + (lam j : ℂ) ≠ 0) →
      (∀ k, z + (lam_new k : ℂ) ≠ 0) →
      IsUnit (Q_Vᴴ * purePoleEval lam C z * Q_V) ∧
      -partialInverse Q_V (purePoleEval lam C) z =
        z • A_new + B_new - ∑ k, ((z + (lam_new k : ℂ))⁻¹) • C_new k := by
    intro z hz_lam hz_mu
    have hz_μr : ∀ r : Fin m, z + (μ r : ℂ) ≠ 0 := by
      intro r
      have hmem : μ r ∈ μSet := Finset.mem_image_of_mem μ (Finset.mem_univ r)
      have hμeq : μ r = lam_new (eμ.symm ⟨μ r, hmem⟩) := by simp [lam_new]
      rw [hμeq]
      exact hz_mu _
    -- Invert `(z • 1 + D₂₂)` explicitly via `L₂ * diagonal ((μ r)⁻¹ * (z + μ_r)⁻¹) * L₂ᴴ`.
    let D₂₂_res : Matrix (Fin p) (Fin p) ℂ :=
      L₂ * diagonal (fun r => (μ r : ℂ)⁻¹ * (z + (μ r : ℂ))⁻¹) * L₂ᴴ
    have hD₂₂_res_mul : (z • (1 : Matrix (Fin p) (Fin p) ℂ) + D₂₂) * D₂₂_res = 1 := by
      dsimp only [D₂₂_res]
      rw [hD₂₂_fac]
      calc (z • (1 : Matrix (Fin p) (Fin p) ℂ) + L₂ * L₂ᴴ) *
            (L₂ * diagonal (fun r => (μ r : ℂ)⁻¹ * (z + (μ r : ℂ))⁻¹) * L₂ᴴ)
          = L₂ * (z • diagonal (fun r => (μ r : ℂ)⁻¹ * (z + (μ r : ℂ))⁻¹) +
              (L₂ᴴ * L₂) * diagonal (fun r => (μ r : ℂ)⁻¹ * (z + (μ r : ℂ))⁻¹)) * L₂ᴴ := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
                ← Matrix.mul_smul, Matrix.mul_assoc]
        _ = L₂ * (z • diagonal (fun r => (μ r : ℂ)⁻¹ * (z + (μ r : ℂ))⁻¹) +
              diagonal (fun r => (μ r : ℂ)) *
                diagonal (fun r => (μ r : ℂ)⁻¹ * (z + (μ r : ℂ))⁻¹)) * L₂ᴴ := by
              rw [hL₂_orth]
        _ = L₂ * diagonal (fun r => ((μ r : ℂ)⁻¹)) * L₂ᴴ := by
              congr 2
              ext r₁ r₂
              simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
                Matrix.diagonal_apply, smul_eq_mul]
              by_cases hr : r₁ = r₂
              · subst hr
                rw [Finset.sum_eq_single r₁]
                · simp only [↓reduceIte]
                  calc z * ((μ r₁ : ℂ)⁻¹ * (z + (μ r₁ : ℂ))⁻¹) +
                        (μ r₁ : ℂ) * ((μ r₁ : ℂ)⁻¹ * (z + (μ r₁ : ℂ))⁻¹)
                      = (μ r₁ : ℂ)⁻¹ * ((z + (μ r₁ : ℂ)) * (z + (μ r₁ : ℂ))⁻¹) := by ring
                    _ = (μ r₁ : ℂ)⁻¹ := by rw [mul_inv_cancel₀ (hz_μr r₁), mul_one]
                · intro b _ hb; simp [hb]
                · intro hi; exact (hi (Finset.mem_univ r₁)).elim
              · simp [hr]
        _ = 1 := hL₂_proj
    have hD₂₂_res_mul' : D₂₂_res * (z • (1 : Matrix (Fin p) (Fin p) ℂ) + D₂₂) = 1 := by
      dsimp only [D₂₂_res]
      rw [hD₂₂_fac]
      calc (L₂ * diagonal (fun r => (μ r : ℂ)⁻¹ * (z + (μ r : ℂ))⁻¹) * L₂ᴴ) *
            (z • (1 : Matrix (Fin p) (Fin p) ℂ) + L₂ * L₂ᴴ)
          = L₂ * (z • diagonal (fun r => (μ r : ℂ)⁻¹ * (z + (μ r : ℂ))⁻¹) +
              diagonal (fun r => (μ r : ℂ)⁻¹ * (z + (μ r : ℂ))⁻¹) * (L₂ᴴ * L₂)) * L₂ᴴ := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, ← Matrix.smul_mul,
                Matrix.mul_one, Matrix.mul_assoc]
        _ = L₂ * (z • diagonal (fun r => (μ r : ℂ)⁻¹ * (z + (μ r : ℂ))⁻¹) +
              diagonal (fun r => (μ r : ℂ)⁻¹ * (z + (μ r : ℂ))⁻¹) *
                diagonal (fun r => (μ r : ℂ))) * L₂ᴴ := by
              rw [hL₂_orth]
        _ = L₂ * diagonal (fun r => ((μ r : ℂ)⁻¹)) * L₂ᴴ := by
              congr 2
              ext r₁ r₂
              simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
                Matrix.diagonal_apply, smul_eq_mul]
              by_cases hr : r₁ = r₂
              · subst hr
                rw [Finset.sum_eq_single r₁]
                · simp only [↓reduceIte]
                  calc z * ((μ r₁ : ℂ)⁻¹ * (z + (μ r₁ : ℂ))⁻¹) +
                        ((μ r₁ : ℂ)⁻¹ * (z + (μ r₁ : ℂ))⁻¹) * (μ r₁ : ℂ)
                      = (μ r₁ : ℂ)⁻¹ * ((z + (μ r₁ : ℂ)) * (z + (μ r₁ : ℂ))⁻¹) := by ring
                    _ = (μ r₁ : ℂ)⁻¹ := by rw [mul_inv_cancel₀ (hz_μr r₁), mul_one]
                · intro b _ hb; simp [hb]
                · intro hi; exact (hi (Finset.mem_univ r₁)).elim
              · simp [hr]
        _ = 1 := hL₂_proj
    let invD₂₂ : Invertible (z • (1 : Matrix (Fin p) (Fin p) ℂ) + D₂₂) :=
      ⟨D₂₂_res, hD₂₂_res_mul', hD₂₂_res_mul⟩
    -- Invert `M(z) = U_all * (z • 1 + diagΛ) * U_allᴴ`.
    let diagZΛ : Matrix ℋ ℋ ℂ := z • (1 : Matrix ℋ ℋ ℂ) + diagΛ
    let diagZΛ_inv : Matrix ℋ ℋ ℂ := diagonal fun h => (z + (Λ h : ℂ))⁻¹
    have hdiagZΛ_mul : diagZΛ * diagZΛ_inv = 1 := by
      ext h₁ h₂
      simp only [diagZΛ, diagΛ, diagZΛ_inv, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hh : h₁ = h₂
      · subst hh
        rw [Finset.sum_eq_single h₁]
        · simp only [↓reduceIte, mul_one]
          exact mul_inv_cancel₀ (hz_lam h₁.1)
        · intro b _ hb; simp [hb]
        · intro hi; exact (hi (Finset.mem_univ h₁)).elim
      · simp [hh]
    have hdiagZΛ_mul' : diagZΛ_inv * diagZΛ = 1 := by
      ext h₁ h₂
      simp only [diagZΛ, diagΛ, diagZΛ_inv, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hh : h₁ = h₂
      · subst hh
        rw [Finset.sum_eq_single h₁]
        · simp only [↓reduceIte, mul_one]
          exact inv_mul_cancel₀ (hz_lam h₁.1)
        · intro b _ hb; simp [hb]
        · intro hi; exact (hi (Finset.mem_univ h₁)).elim
      · simp [hh]
    let Mz := U_all * diagZΛ * U_allᴴ
    let Mz_inv := U_all * diagZΛ_inv * U_allᴴ
    have hMz_mul : Mz * Mz_inv = 1 := by
      calc Mz * Mz_inv = U_all * (diagZΛ * (U_allᴴ * U_all) * diagZΛ_inv) * U_allᴴ := by
            simp only [Mz, Mz_inv, Matrix.mul_assoc]
        _ = 1 := by rw [hU_star_mul, Matrix.mul_one, hdiagZΛ_mul, Matrix.mul_one, hU_mul_star]
    have hMz_mul' : Mz_inv * Mz = 1 := by
      calc Mz_inv * Mz = U_all * (diagZΛ_inv * (U_allᴴ * U_all) * diagZΛ) * U_allᴴ := by
            simp only [Mz, Mz_inv, Matrix.mul_assoc]
        _ = 1 := by rw [hU_star_mul, Matrix.mul_one, hdiagZΛ_mul', Matrix.mul_one, hU_mul_star]
    let invMz : Invertible Mz := ⟨Mz_inv, hMz_mul', hMz_mul⟩
    -- Identify `Mz` with `fromBlocks (z • 1 + D₁₁) D₁₂ D₁₂ᴴ (z • 1 + D₂₂)`.
    have hMz_blocks : Mz = Matrix.fromBlocks
        (z • (1 : Matrix (Fin σ) (Fin σ) ℂ) + D₁₁) D₁₂ D₁₂ᴴ
        (z • (1 : Matrix (Fin p) (Fin p) ℂ) + D₂₂) := by
      ext x y
      cases x with
      | inl i₁ =>
        cases y with
        | inl i₂ =>
          have h11 : W * diagZΛ * Wᴴ = z • (1 : Matrix (Fin σ) (Fin σ) ℂ) + D₁₁ := by
            simp only [diagZΛ, D₁₁, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_one, hW_orth]
          have h11' := congrFun (congrFun h11 i₁) i₂
          simpa only [Mz, Matrix.mul_apply, Matrix.conjTranspose_apply, hU_inl,
            Matrix.fromBlocks_apply₁₁] using h11'
        | inr k₂ =>
          have h12 : W * diagZΛ * W_perpᴴ = D₁₂ := by
            simp only [diagZΛ, D₁₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_one, hW_W_perp, smul_zero, zero_add]
          have h12' := congrFun (congrFun h12 i₁) k₂
          simpa only [Mz, Matrix.mul_apply, Matrix.conjTranspose_apply, hU_inl, hU_inr,
            Matrix.fromBlocks_apply₁₂] using h12'
      | inr k₁ =>
        cases y with
        | inl i₂ =>
          have h21 : W_perp * diagZΛ * Wᴴ = D₁₂ᴴ := by
            have hdiag_herm : diagΛ.IsHermitian :=
              Matrix.isHermitian_diagonal_iff.mpr fun h => Complex.conj_ofReal (Λ h)
            dsimp only [diagZΛ, D₁₂]
            calc W_perp * (z • (1 : Matrix ℋ ℋ ℂ) + diagΛ) * Wᴴ
                = z • (W_perp * Wᴴ) + W_perp * diagΛ * Wᴴ := by
                    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                      Matrix.mul_one]
              _ = (W * diagΛ * W_perpᴴ)ᴴ := by
                    rw [hW_perp_W, smul_zero, zero_add]
                    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
                    rw [hdiag_herm]
          have h21' := congrFun (congrFun h21 k₁) i₂
          simpa only [Mz, Matrix.mul_apply, Matrix.conjTranspose_apply, hU_inl, hU_inr,
            Matrix.fromBlocks_apply₂₁] using h21'
        | inr k₂ =>
          have h22 : W_perp * diagZΛ * W_perpᴴ = z • (1 : Matrix (Fin p) (Fin p) ℂ) + D₂₂ := by
            simp only [diagZΛ, D₂₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_one, hW_perp_orth]
          have h22' := congrFun (congrFun h22 k₁) k₂
          simpa only [Mz, Matrix.mul_apply, Matrix.conjTranspose_apply, hU_inr,
            Matrix.fromBlocks_apply₂₂] using h22'
    let invBlocks : Invertible (Matrix.fromBlocks
        (z • (1 : Matrix (Fin σ) (Fin σ) ℂ) + D₁₁) D₁₂ D₁₂ᴴ
        (z • (1 : Matrix (Fin p) (Fin p) ℂ) + D₂₂)) :=
      hMz_blocks ▸ invMz
    let S_schur := (z • (1 : Matrix (Fin σ) (Fin σ) ℂ) + D₁₁) -
      D₁₂ * ⅟(z • (1 : Matrix (Fin p) (Fin p) ℂ) + D₂₂) * D₁₂ᴴ
    let invS : Invertible S_schur :=
      Matrix.invertibleOfFromBlocks₂₂Invertible _ _ _ _
    have hblocks_eq := Matrix.invOf_fromBlocks₂₂_eq
      (z • (1 : Matrix (Fin σ) (Fin σ) ℂ) + D₁₁) D₁₂ D₁₂ᴴ
      (z • (1 : Matrix (Fin p) (Fin p) ℂ) + D₂₂)
    have htop11 : (Mz_inv).toBlocks₁₁ = ⅟S_schur := by
      have hinv_eq : ⅟(Matrix.fromBlocks
          (z • (1 : Matrix (Fin σ) (Fin σ) ℂ) + D₁₁) D₁₂ D₁₂ᴴ
          (z • (1 : Matrix (Fin p) (Fin p) ℂ) + D₂₂)) = Mz_inv := by
        apply invOf_eq_right_inv
        rw [← hMz_blocks]
        exact hMz_mul
      rw [← hinv_eq, hblocks_eq, Matrix.toBlocks_fromBlocks₁₁]
    -- Relate `(Mz_inv).toBlocks₁₁ = W * diagZΛ_inv * Wᴴ` to `Q_Vᴴ * purePoleEval lam C z * Q_V`.
    have htop11_R : (Mz_inv).toBlocks₁₁ =
        -(D_inv_sqrt * (Q_Vᴴ * purePoleEval lam C z * Q_V) * D_inv_sqrt) := by
      have hW_diag : (Mz_inv).toBlocks₁₁ = W * diagZΛ_inv * Wᴴ := by
        ext i₁ i₂
        simp only [Mz_inv, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.mul_apply, hU_inl,
          Matrix.conjTranspose_apply]
      rw [hW_diag]
      have hsumW : W * diagZΛ_inv * Wᴴ = ∑ j : Fin d, ((z + (lam j : ℂ))⁻¹) • B_hat j := by
        calc W * diagZΛ_inv * Wᴴ
            = ∑ j : Fin d, ((z + (lam j : ℂ))⁻¹) • (WB j * (WB j)ᴴ) := by
                ext i₁ i₂
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
                  Matrix.smul_apply, smul_eq_mul]
                rw [Fintype.sum_sigma]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [W, diagZΛ_inv, Λ, Matrix.diagonal_apply]
                rw [Finset.sum_eq_single ⟨j, k⟩]
                · simp only [↓reduceIte]
                  ring
                · intro b _ hb
                  have hne : b ≠ ⟨j, k⟩ := hb
                  simp [hne]
                · intro hi; exact (hi (Finset.mem_univ _)).elim
          _ = ∑ j : Fin d, ((z + (lam j : ℂ))⁻¹) • B_hat j :=
                Finset.sum_congr rfl fun j _ => by rw [hWB_fac j]
      rw [hsumW]
      simp only [purePoleEval, B_hat, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h1 : (-(D_inv_sqrt * (Q_Vᴴ * purePoleEval lam C z * Q_V) * D_inv_sqrt)) * S_schur = 1 := by
      rw [← htop11_R, htop11, invOf_mul_self]
    have h2 : S_schur * (-(D_inv_sqrt * (Q_Vᴴ * purePoleEval lam C z * Q_V) * D_inv_sqrt)) = 1 := by
      rw [← htop11_R, htop11, mul_invOf_self]
    have hQ_R_unit : IsUnit (Q_Vᴴ * purePoleEval lam C z * Q_V) := by
      have hprod_unit : IsUnit (-(D_inv_sqrt * (Q_Vᴴ * purePoleEval lam C z * Q_V) * D_inv_sqrt)) :=
        ⟨⟨_, S_schur, h1, h2⟩, rfl⟩
      have hprod_unit' := hprod_unit.neg
      rw [neg_neg, Matrix.mul_assoc] at hprod_unit'
      exact hD_inv_unit.mul_right_iff.mp (hD_inv_unit.mul_left_iff.mp hprod_unit')
    have hS_eq_R : S_schur = -(D_sqrt * (Q_Vᴴ * purePoleEval lam C z * Q_V)⁻¹ * D_sqrt) := by
      have hinv_formula :
          (Q_Vᴴ * purePoleEval lam C z * Q_V)⁻¹ = -(D_inv_sqrt * S_schur * D_inv_sqrt) := by
        apply Matrix.inv_eq_left_inv
        calc -(D_inv_sqrt * S_schur * D_inv_sqrt) * (Q_Vᴴ * purePoleEval lam C z * Q_V)
            = -(D_inv_sqrt * S_schur * D_inv_sqrt) * (Q_Vᴴ * purePoleEval lam C z * Q_V) *
                (D_inv_sqrt * D_sqrt) := by rw [hD_inv_mul_sqrt, Matrix.mul_one]
          _ = D_inv_sqrt * (S_schur *
                (-(D_inv_sqrt * (Q_Vᴴ * purePoleEval lam C z * Q_V) * D_inv_sqrt))) * D_sqrt := by
                simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
          _ = 1 := by rw [h2, Matrix.mul_one, hD_inv_mul_sqrt]
      calc S_schur = (D_sqrt * D_inv_sqrt) * S_schur * (D_inv_sqrt * D_sqrt) := by
            rw [hD_sqrt_mul_inv, hD_inv_mul_sqrt, Matrix.one_mul, Matrix.mul_one]
        _ = D_sqrt * (D_inv_sqrt * S_schur * D_inv_sqrt) * D_sqrt := by
            simp only [Matrix.mul_assoc]
        _ = -(D_sqrt * (Q_Vᴴ * purePoleEval lam C z * Q_V)⁻¹ * D_sqrt) := by
            rw [hinv_formula]
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    refine ⟨hQ_R_unit, ?_⟩
    -- Expand `Q_V * D_inv_sqrt * S_schur * D_inv_sqrt * Q_Vᴴ` into `repInv.eval z`.
    have hS_conj : -partialInverse Q_V (purePoleEval lam C) z =
        Q_V * D_inv_sqrt * S_schur * D_inv_sqrt * Q_Vᴴ := by
      unfold partialInverse
      rw [hS_eq_R]
      calc -(Q_V * (Q_Vᴴ * purePoleEval lam C z * Q_V)⁻¹ * Q_Vᴴ)
          = -(Q_V * ((D_inv_sqrt * D_sqrt) * (Q_Vᴴ * purePoleEval lam C z * Q_V)⁻¹ *
              (D_sqrt * D_inv_sqrt)) * Q_Vᴴ) := by
              rw [hD_inv_mul_sqrt, hD_sqrt_mul_inv, Matrix.one_mul, Matrix.mul_one]
        _ = Q_V * D_inv_sqrt * (-(D_sqrt * (Q_Vᴴ * purePoleEval lam C z * Q_V)⁻¹ * D_sqrt)) *
              D_inv_sqrt * Q_Vᴴ := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    have hpole_expand :
        Q_V * D_inv_sqrt * (D₁₂ * D₂₂_res * D₁₂ᴴ) * D_inv_sqrt * Q_Vᴴ =
          ∑ k, ((z + (lam_new k : ℂ))⁻¹) • C_new k := by
      have hterm :
          Q_V * D_inv_sqrt * (D₁₂ * D₂₂_res * D₁₂ᴴ) * D_inv_sqrt * Q_Vᴴ =
            ∑ r : Fin m, ((z + (μ r : ℂ))⁻¹) •
              (((μ r)⁻¹ : ℝ) • ((colVec M_col r) * (colVec M_col r)ᴴ)) := by
        have hM_prod :
            Q_V * D_inv_sqrt * (D₁₂ * D₂₂_res * D₁₂ᴴ) * D_inv_sqrt * Q_Vᴴ =
              M_col * diagonal (fun r => (μ r : ℂ)⁻¹ * (z + (μ r : ℂ))⁻¹) * M_colᴴ := by
          simp only [M_col, D₂₂_res, conjTranspose_mul, Matrix.mul_assoc]
          rw [hD_inv_herm]
        rw [hM_prod]
        ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          colVec, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv,
          smul_eq_mul, Fintype.sum_unique]
        have hinner_sum : ∀ r : Fin m,
            (∑ x : Fin m, M_col i x * if x = r then (μ x : ℂ)⁻¹ * (z + (μ x : ℂ))⁻¹ else 0) *
              star (M_col j r) =
            (z + (μ r : ℂ))⁻¹ * ((μ r : ℂ)⁻¹ * (M_col i r * star (M_col j r))) := by
          intro r
          rw [Finset.sum_eq_single r]
          · simp only [↓reduceIte]
            ring
          · intro b _ hb; simp [hb]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        exact Finset.sum_congr rfl fun r _ => hinner_sum r
      rw [hterm]
      let g : Fin m → Fin m' := fun r =>
        eμ.symm ⟨μ r, Finset.mem_image_of_mem μ (Finset.mem_univ r)⟩
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := g) (fun _ _ => Finset.mem_univ _)
        (fun r => ((z + (μ r : ℂ))⁻¹) •
          (((μ r)⁻¹ : ℝ) • ((colVec M_col r) * (colVec M_col r)ᴴ)))
      rw [← hfib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfilt : Finset.univ.filter (fun r : Fin m => g r = k) =
          Finset.univ.filter (fun r : Fin m => μ r = lam_new k) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, lam_new]
        constructor
        · intro h
          have := congrArg (fun u => (eμ u).1) h
          simpa using this
        · intro h
          apply eμ.injective
          ext
          simpa using h
      rw [hfilt]
      dsimp only [C_new]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hμk : μ r = lam_new k := (Finset.mem_filter.mp hr).2
      rw [hμk]
    calc -partialInverse Q_V (purePoleEval lam C) z
        = Q_V * D_inv_sqrt * S_schur * D_inv_sqrt * Q_Vᴴ := hS_conj
      _ = Q_V * D_inv_sqrt * ((z • (1 : Matrix (Fin σ) (Fin σ) ℂ) + D₁₁) -
            D₁₂ * D₂₂_res * D₁₂ᴴ) * D_inv_sqrt * Q_Vᴴ := by rfl
      _ = z • A_new + B_new - Q_V * D_inv_sqrt * (D₁₂ * D₂₂_res * D₁₂ᴴ) * D_inv_sqrt * Q_Vᴴ := by
            simp only [A_new, B_new, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = z • A_new + B_new - ∑ k, ((z + (lam_new k : ℂ))⁻¹) • C_new k := by rw [hpole_expand]
  have hat_zero : (B_new - ∑ k, (lam_new k : ℂ)⁻¹ • C_new k).PosSemidef := by
    have hz_lam0 : ∀ j, (0 : ℂ) + (lam j : ℂ) ≠ 0 := fun j => by
      simpa using Complex.ofReal_ne_zero.mpr (hlam_pos j).ne'
    have hz_mu0 : ∀ k, (0 : ℂ) + (lam_new k : ℂ) ≠ 0 := fun k => by
      simpa using Complex.ofReal_ne_zero.mpr (hlam_new_pos k).ne'
    obtain ⟨hunit0, heq0⟩ := hschur_all 0 hz_lam0 hz_mu0
    have heq0' : -partialInverse Q_V (purePoleEval lam C) 0 =
        B_new - ∑ k, (lam_new k : ℂ)⁻¹ • C_new k := by
      simpa using heq0
    rw [← heq0']
    let P₀ : Matrix (Fin σ) (Fin σ) ℂ := Q_Vᴴ * (∑ j, (lam j : ℂ)⁻¹ • C j) * Q_V
    have hP₀_eq : Q_Vᴴ * purePoleEval lam C 0 * Q_V = -P₀ := by
      simp only [P₀, purePoleEval, zero_add, Matrix.mul_neg, Matrix.neg_mul]
    have hP₀_unit : IsUnit P₀ := by
      rw [hP₀_eq] at hunit0
      simpa using hunit0.neg
    have hP₀_det_unit : IsUnit P₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hP₀_unit
    have hP₀_pos : P₀.PosSemidef := by
      have hsum_pos : (∑ j, (lam j : ℂ)⁻¹ • C j).PosSemidef :=
        Matrix.posSemidef_sum _ fun j _ => by
          simpa using posSemidef_smul_real (hC_pos j) (inv_nonneg.mpr (hlam_pos j).le)
      exact posSemidef_conjTranspose_mul_mul hsum_pos Q_V
    have hP₀_inv_pos : P₀⁻¹.PosSemidef := by
      have hP₀_inv_herm : P₀⁻¹.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hP₀_pos.isHermitian]
      refine posSemidef_of_isHermitian_of_forall_dotProduct hP₀_inv_herm fun x => ?_
      set y := P₀⁻¹ *ᵥ x
      have hPy : P₀ *ᵥ y = x := by
        calc P₀ *ᵥ y = P₀ *ᵥ (P₀⁻¹ *ᵥ x) := rfl
          _ = (P₀ * P₀⁻¹) *ᵥ x := Matrix.mulVec_mulVec x P₀ P₀⁻¹
          _ = (1 : Matrix (Fin σ) (Fin σ) ℂ) *ᵥ x := by
                rw [Matrix.mul_nonsing_inv _ hP₀_det_unit]
          _ = x := Matrix.one_mulVec x
      have hdot : star x ⬝ᵥ (P₀⁻¹ *ᵥ x) = star y ⬝ᵥ (P₀ *ᵥ y) := by
        calc star x ⬝ᵥ (P₀⁻¹ *ᵥ x)
            = star (P₀ *ᵥ y) ⬝ᵥ y := by rw [hPy]
          _ = (star y ᵥ* P₀ᴴ) ⬝ᵥ y := by rw [Matrix.star_mulVec]
          _ = star y ⬝ᵥ (P₀ᴴ *ᵥ y) := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star y ⬝ᵥ (P₀ *ᵥ y) := by rw [hP₀_pos.isHermitian]
      rw [hdot]
      exact posSemidef_dotProduct_mulVec_nonneg hP₀_pos y
    have hinv_neg : (-P₀)⁻¹ = -P₀⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.nonsing_inv_mul _ hP₀_det_unit]
    have hneg_eq : -partialInverse Q_V (purePoleEval lam C) 0 = Q_V * P₀⁻¹ * Q_Vᴴ := by
      simp only [partialInverse, hP₀_eq, hinv_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [hneg_eq]
    exact posSemidef_mul_mul_conjTranspose hP₀_inv_pos Q_V
  let repInv : ClassGRep n m' :=
    { A := A_new
      B := B_new
      lam := lam_new
      C := C_new
      A_posSemidef := hA_new_pos
      B_posSemidef := hB_new_pos
      lam_pos := hlam_new_pos
      lam_injective := hlam_new_inj
      C_posSemidef := hC_new_pos
      at_zero_posSemidef := hat_zero }
  have hArank : repInv.A.rank = σ := by
    have hD_inv_rank : D_inv_sqrt.rank = σ := by
      have h1 : (D_inv_sqrt * D_sqrt).rank = D_inv_sqrt.rank :=
        Matrix.rank_mul_eq_left_of_isUnit_det _ _
          ((Matrix.isUnit_iff_isUnit_det _).mp hD_sqrt_unit)
      rw [← h1, hD_inv_mul_sqrt, Matrix.rank_one, Fintype.card_fin]
    have hD2_rank : (D_inv_sqrt * D_inv_sqrt).rank = σ := by
      have hu := (Matrix.isUnit_iff_isUnit_det _).mp hD_inv_unit
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu, hD_inv_rank]
    have hQAQ : Q_Vᴴ * A_new * Q_V = D_inv_sqrt * D_inv_sqrt := by
      calc Q_Vᴴ * (Q_V * D_inv_sqrt * D_inv_sqrt * Q_Vᴴ) * Q_V
          = (Q_Vᴴ * Q_V) * (D_inv_sqrt * D_inv_sqrt) * (Q_Vᴴ * Q_V) := by
              simp only [Matrix.mul_assoc]
        _ = D_inv_sqrt * D_inv_sqrt := by rw [hQ_orth, Matrix.one_mul, Matrix.mul_one]
    dsimp only [repInv]
    apply le_antisymm
    · have h1 : A_new = (Q_V * D_inv_sqrt) * (D_inv_sqrt * Q_Vᴴ) := by
        simp only [A_new, Matrix.mul_assoc]
      rw [h1]
      simpa using (Matrix.rank_mul_le_left (Q_V * D_inv_sqrt) (D_inv_sqrt * Q_Vᴴ)).trans
        (Matrix.rank_le_card_width (Q_V * D_inv_sqrt))
    · rw [← hD2_rank, ← hQAQ]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hdeg_bound : repInv.partialMcMillanDegree + σ ≤ ∑ j, (C j).rank := by
    have hsum_C_new : repInv.partialMcMillanDegree ≤ m := by
      have hcard_fib :
          (∑ k : Fin m', (Finset.univ.filter (fun r : Fin m => μ r = lam_new k)).card) = m := by
        let g : Fin m → Fin m' := fun r =>
          eμ.symm ⟨μ r, Finset.mem_image_of_mem μ (Finset.mem_univ r)⟩
        have hfib := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
          (f := g) (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_univ, Fintype.card_fin] at hfib
        symm
        refine hfib.trans (Finset.sum_congr rfl fun k _ => ?_)
        congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, lam_new]
        constructor
        · intro h
          have := congrArg (fun u => (eμ u).1) h
          simpa using this
        · intro h
          apply eμ.injective
          ext
          simpa using h
      calc repInv.partialMcMillanDegree
          = ∑ k : Fin m', (C_new k).rank := rfl
        _ ≤ ∑ k : Fin m', (Finset.univ.filter (fun r : Fin m => μ r = lam_new k)).card :=
              Finset.sum_le_sum fun k _ =>
                rank_sum_weighted_cols_le _ (fun r => (μ r)⁻¹) M_col
        _ = m := hcard_fib
    have hmp : m + σ ≤ Fintype.card ℋ := by
      have : p + σ = Fintype.card ℋ := Nat.sub_add_cancel hσ_le_ℋ
      omega
    omega
  refine ⟨σ, m', Q_V, repInv, hσ_rank, hQ_orth, hQ_Cj, hArank, hdeg_bound, ?_⟩
  intro z hz_lam hz_pole
  have hz_mu : ∀ k, z + (lam_new k : ℂ) ≠ 0 := by
    intro k hk
    apply hz_pole
    exact ⟨k, (eq_neg_of_add_eq_zero_left hk).symm⟩
  exact hschur_all z hz_lam hz_mu

/-- **Lemma 3.3 (`\ref{inversion}`)**: For `R(z) = -∑_{j=1}^d C_j / (z + λ_j)` with `λ_j > 0` and
`C_j ≥ 0`, the negative range-compressed partial inverse `-[R]⁻¹(z)` belongs to the class `𝒢`
(its rational continuation `repInv.eval` belongs to `𝒢`, the compressed matrix `Q_Vᴴ R(z) Q_V` is
invertible, and `-[R]⁻¹(z) = repInv.eval z` away from `{-λ_1, …, -λ_d}` and `repInv.poleSet`). -/
theorem isInClassG_neg_partialInverse {n : Type*} [Fintype n]
    {d : ℕ} (lam : Fin d → ℝ) (C : Fin d → Matrix n n ℂ)
    (hlam_pos : ∀ j, 0 < lam j) (hC_pos : ∀ j, (C j).PosSemidef) :
    ∃ (σ m : ℕ) (Q_V : Matrix n (Fin σ) ℂ) (repInv : ClassGRep n m),
      σ = (∑ j, C j).rank ∧
      Q_Vᴴ * Q_V = 1 ∧
      (∀ j, Q_V * Q_Vᴴ * C j = C j ∧ C j * (Q_V * Q_Vᴴ) = C j) ∧
      IsInClassG repInv.eval ∧
      ∀ z : ℂ, (∀ j, z + (lam j : ℂ) ≠ 0) → z ∉ repInv.poleSet →
        IsUnit (Q_Vᴴ * purePoleEval lam C z * Q_V) ∧
        -partialInverse Q_V (purePoleEval lam C) z = repInv.eval z := by
  obtain ⟨σ, m', Q_V, repInv, hσ, hQ, hQC, _, _, hEval⟩ :=
    exists_negPartialInverse_rep lam C hlam_pos hC_pos
  exact ⟨σ, m', Q_V, repInv, hσ, hQ, hQC, ⟨m', repInv, fun _ _ => rfl⟩, hEval⟩

/-- Corollary of **Lemma 3.3 (`\ref{inversion}`)**: the negative Moore–Penrose inverse
`-(R(z))⁺` of `R(z) = -∑_{j=1}^d C_j / (z + λ_j)` coincides off the poles with a rational
function in `𝒢`. -/
theorem isInClassG_neg_moorePenroseInverse {n : Type*} [Fintype n] [DecidableEq n]
    {d : ℕ} (lam : Fin d → ℝ) (C : Fin d → Matrix n n ℂ)
    (hlam_pos : ∀ j, 0 < lam j) (hC_pos : ∀ j, (C j).PosSemidef) :
    ∃ (m : ℕ) (repInv : ClassGRep n m),
      IsInClassG repInv.eval ∧
      ∀ z : ℂ, (∀ j, z + (lam j : ℂ) ≠ 0) → z ∉ repInv.poleSet →
        -(purePoleEval lam C z).toEuclideanLin.moorePenroseInverse =
          (repInv.eval z).toEuclideanLin := by
  obtain ⟨_, m, Q_V, repInv, _, hQ, hQC, _, _, hEval⟩ :=
    exists_negPartialInverse_rep lam C hlam_pos hC_pos
  refine ⟨m, repInv, ⟨m, repInv, fun _ _ => rfl⟩, fun z hz1 hz2 => ?_⟩
  obtain ⟨hunit, heq⟩ := hEval z hz1 hz2
  have hleft : Q_V * Q_Vᴴ * purePoleEval lam C z = purePoleEval lam C z := by
    simp only [purePoleEval_def, Matrix.mul_neg, Matrix.mul_sum, Matrix.mul_smul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [(hQC j).1]
  have hright : purePoleEval lam C z * (Q_V * Q_Vᴴ) = purePoleEval lam C z := by
    simp only [purePoleEval_def, Matrix.neg_mul, Matrix.sum_mul, Matrix.smul_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [(hQC j).2]
  have hmp := partialInverse_isMoorePenroseInverse hQ hleft hright hunit
  rw [← hmp, ← map_neg, heq]

/-- **Lemma 3.4 (`\ref{delta}`)**: When `δ(R) = ∑_{j=1}^d rank C_j > 0`, the partial McMillan
degree strictly decreases under range-compressed negative inversion onto `V = range(∑ C_j)`:
`δ(-[R]⁻¹) + rank(C_1 + ... + C_d) ≤ δ(R)`, hence `δ(-[R]⁻¹) < δ(R)`. -/
theorem partialMcMillanDegree_negPartialInverse_lt {n : Type*} [Fintype n]
    {d : ℕ} (lam : Fin d → ℝ) (C : Fin d → Matrix n n ℂ)
    (hlam_pos : ∀ j, 0 < lam j) (hC_pos : ∀ j, (C j).PosSemidef)
    (hpos : 0 < ∑ j, (C j).rank) :
    ∃ (σ m : ℕ) (Q_V : Matrix n (Fin σ) ℂ) (repInv : ClassGRep n m),
      σ = (∑ j, C j).rank ∧
      0 < σ ∧
      Q_Vᴴ * Q_V = 1 ∧
      (∀ j, Q_V * Q_Vᴴ * C j = C j ∧ C j * (Q_V * Q_Vᴴ) = C j) ∧
      repInv.partialMcMillanDegree + σ ≤ ∑ j, (C j).rank ∧
      repInv.partialMcMillanDegree < ∑ j, (C j).rank ∧
      (∀ z : ℂ, (∀ j, z + (lam j : ℂ) ≠ 0) → z ∉ repInv.poleSet →
        IsUnit (Q_Vᴴ * purePoleEval lam C z * Q_V) ∧
        -partialInverse Q_V (purePoleEval lam C) z = repInv.eval z) := by
  classical
  obtain ⟨σ, m, Q_V, repInv, hσ, hQ, hQC, _, hdeg, hEval⟩ :=
    exists_negPartialInverse_rep lam C hlam_pos hC_pos
  have hσ_pos : 0 < σ := by
    by_contra h0
    have hσ0 : σ = 0 := Nat.eq_zero_of_not_pos h0
    have hsum_zero : ∑ j, C j = 0 := by
      have hrank0 : (∑ j, C j).rank = 0 := hσ.symm.trans hσ0
      obtain ⟨r, _, L, hr, _, hfac, _⟩ :=
        posSemidef_factor (Matrix.posSemidef_sum _ fun j _ => hC_pos j)
      have hr0 : r = 0 := hr.trans hrank0
      rw [hfac]
      ext i j
      simp [Matrix.mul_apply, hr0]
    have hCj_zero : ∀ j, C j = 0 := by
      intro j
      ext u v
      have hdiff : ((∑ i, C i) - C j).PosSemidef := by
        have hsub : (∑ i, C i) - C j = ∑ i ∈ Finset.univ.erase j, C i := by
          rw [← Finset.add_sum_erase Finset.univ C (Finset.mem_univ j), add_sub_cancel_left]
        rw [hsub]
        exact Matrix.posSemidef_sum _ fun i _ => hC_pos i
      rw [hsum_zero, zero_sub] at hdiff
      have hq1 := posSemidef_dotProduct_mulVec_nonneg (hC_pos j) (Pi.single u 1)
      have hq2 := posSemidef_dotProduct_mulVec_nonneg hdiff (Pi.single u 1)
      simp only [Matrix.neg_mulVec, dotProduct_neg, Left.nonneg_neg_iff] at hq2
      have hquad0 : star (Pi.single u (1 : ℂ)) ⬝ᵥ (C j *ᵥ Pi.single u 1) = 0 :=
        le_antisymm hq2 hq1
      have hcol0 := posSemidef_mulVec_eq_zero_of_quad_eq_zero (hC_pos j) hquad0
      have hvu : C j v u = 0 := by simpa using congrFun hcol0 v
      have hherm := congrFun (congrFun (hC_pos j).isHermitian u) v
      rw [Matrix.conjTranspose_apply, hvu, star_zero] at hherm
      exact hherm.symm
    have hrank0 : ∑ j, (C j).rank = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hCj_zero j, Matrix.rank_zero]
    omega
  exact ⟨σ, m, Q_V, repInv, hσ, hσ_pos, hQ, hQC, hdeg, by omega, hEval⟩

/-- Proper-subspace range-compression witness for Lemmas 3.3–3.4: on `ℂ²` with rank-1 residue
`C₀ = diag(1, 0)` and `λ₀ = 1`, `σ = 1 < 2`, `Π = Q_V Q_Vᴴ ≠ 1`, `Q_Vᴴ R(z) Q_V` is invertible
for `z ≠ -1`, and `δ(-[R]⁻¹) = 0 < 1 = δ(R)`. -/
theorem exists_proper_subspace_partialInverse_witness :
    let lam : Fin 1 → ℝ := fun _ => 1
    let C : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => !![1, 0; 0, 0]
    ∃ (σ m : ℕ) (Q_V : Matrix (Fin 2) (Fin σ) ℂ) (repInv : ClassGRep (Fin 2) m),
      σ = 1 ∧ Q_V * Q_Vᴴ ≠ 1 ∧ repInv.partialMcMillanDegree = 0 ∧
      (∀ j, Q_V * Q_Vᴴ * C j = C j ∧ C j * (Q_V * Q_Vᴴ) = C j) ∧
      (∀ z : ℂ, (∀ j, z + (lam j : ℂ) ≠ 0) → z ∉ repInv.poleSet →
        IsUnit (Q_Vᴴ * purePoleEval lam C z * Q_V) ∧
        -partialInverse Q_V (purePoleEval lam C) z = repInv.eval z) := by
  intro lam C
  have hC_fac : C 0 =
      (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ) * (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ)ᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hC_pos : ∀ j, (C j).PosSemidef := fun j => by
    fin_cases j; rw [hC_fac]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have hrank1 : (C 0).rank = 1 := by
    apply le_antisymm
    · rw [hC_fac]
      exact (Matrix.rank_mul_le_left _ _).trans
        (by simpa using Matrix.rank_le_card_width (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ))
    · by_contra hlt
      have hr0 : (C 0).rank = 0 := by omega
      obtain ⟨r, _, L, hr, _, hfac, _⟩ := posSemidef_factor (hC_pos 0)
      have hzero : C 0 0 0 = 0 := by rw [hfac]; simp [Matrix.mul_apply, hr.trans hr0]
      simp [C] at hzero
  have hsum_rank : ∑ j, (C j).rank = 1 := by simp [hrank1]
  obtain ⟨σ, m, Q_V, repInv, hσ, _, hQ, hQC, hdeg, hlt, hEval⟩ :=
    partialMcMillanDegree_negPartialInverse_lt lam C (fun _ => one_pos) hC_pos (by omega)
  have hσ1 : σ = 1 := by simpa [hrank1] using hσ
  have hne1 : Q_V * Q_Vᴴ ≠ 1 := by
    intro h1
    have htr := congrArg Matrix.trace h1
    have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
      simp [Matrix.trace]
    have htrQ : (Q_V * Q_Vᴴ).trace = (σ : ℂ) := by
      rw [Matrix.trace_mul_comm, hQ]
      simp [Matrix.trace]
    rw [htrQ, hσ1, htr1] at htr
    norm_num at htr
  exact ⟨σ, m, Q_V, repInv, hσ1, hne1, by omega, hQC, hEval⟩

end Papers.arxiv_2206_02926
