module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadym Koval, Patryk Pagacz, "Matrix pencils
   with the numerical range equal to the whole complex plane", arXiv:2205.05051 (v1),
   https://arxiv.org/abs/2205.05051, DOI: https://doi.org/10.1016/j.laa.2022.10.021. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SimultaneousCongruence
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2205_05051.Defs

/-!
# Block-Diagonal Hermitian Reduction and Indefinite Pencil Example

Formalizes the signed Thompson simultaneous $*$-congruence reduction and the $2 \times 2$
indefinite Hermitian pencil example from Section 3 of Koval and Pagacz, *Matrix pencils with the
numerical range equal to the whole complex plane* (`arXiv:2205.05051v1`), proved under standard
Lean axioms: reduction of non-isotropic Hermitian pairs to $(I_n \oplus (-I_m) \oplus 0_k,
B_1 \oplus B_2 \oplus B_3)$ with $m \le n$, definiteness and quadratic-form helpers, and
$W(\mathrm{diag}(1, -1)\lambda - \mathrm{diag}(2, -1)) = \mathbb{R} \setminus (1, 2)$.

## Main declarations (`Papers.arxiv_2205_05051.*`)

- `hermitianBlockDiag`, `hermitianBlockDiag_def`, `hermitianBlockDiag_apply`,
  `isHermitian_hermitianBlockDiag`, `hermitianBlockDiag_neg`, `numericalRange_diagonal_ofReal`,
  `numericalRange_diagonal_ofReal_eq_image_Icc_iff`, `signBlockDiag_ne_zero_iff_of_le`,
  `exists_sign_congruence_signBlockDiag_and_hermitianBlockDiag`.
- `inf_eq_of_const`, `inf_neg_eq_neg_sup`, `posSemidef_diagonal_ofReal_iff`,
  `posDef_diagonal_ofReal_iff`, `isUnit_diagonal_ofReal_iff`, `neg_diagonal_ofReal`,
  `posSemidef_signBlockDiag_iff`, `isUnit_signBlockDiag_iff`, `posDef_signBlockDiag_iff`,
  `isIndefinite_signBlockDiag_iff`, `inner_diagonal_ofReal`, `inner_signBlockDiag`,
  `inner_hermitianBlockDiag`, `exists_vec_of_nonneg_weights`, `forall_c_pos_or_forall_c_neg`,
  `not_hasCommonIsotropicVec_neg_right`, `mem_pencilNumericalRange_neg_right_iff`,
  `pencilNumericalRange_signBlockDiag_of_inf_add_pos`,
  `pencilNumericalRange_signBlockDiag_of_pos_pos`, `bebianoMatrixA`, `bebianoMatrixA_def`,
  `isHermitian_bebianoMatrixA`, `bebianoMatrixB`, `bebianoMatrixB_def`,
  `isHermitian_bebianoMatrixB`, `not_hasCommonIsotropicVec_bebiano`,
  `pencilNumericalRange_bebiano_eq`.

## Source correspondence (`numericalRange.tex`, `arXiv:2205.05051v1`)

- Section 3 (`\label{self-a}`, lines 271--272): `hermitianBlockDiag`,
  `numericalRange_diagonal_ofReal`, `exists_sign_congruence_signBlockDiag_and_hermitianBlockDiag`,
  and block-diagonal definiteness and numerical-range helpers.
- Section 3, Example 3.1 (`\label{forbebiano}`, lines 276--288): `bebianoMatrixA`,
  `bebianoMatrixB`, `not_hasCommonIsotropicVec_bebiano`, `pencilNumericalRange_bebiano_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_05051

open scoped InnerProductSpace Polynomial Matrix ComplexOrder MatrixOrder

/-! ### Block-Diagonal Hermitian Carrier and Diagonal Numerical Ranges -/

section BlockDiagAndReduction
/-- The real block-diagonal Hermitian matrix
`B₁ ⊕ B₂ ⊕ B₃ = diag(a₁, …, aₙ, b₁, …, bₘ, c₁, …, cₖ)` on `Fin n ⊕ Fin m ⊕ Fin k`. -/
def hermitianBlockDiag {n m k : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin k → ℝ) :
    Matrix (Fin n ⊕ Fin m ⊕ Fin k) (Fin n ⊕ Fin m ⊕ Fin k) ℂ :=
  Matrix.diagonal (Complex.ofReal ∘ Sum.elim a (Sum.elim b c))

/-- Definitional expansion of `Papers.arxiv_2205_05051.hermitianBlockDiag`. -/
theorem hermitianBlockDiag_def {n m k : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin k → ℝ) :
    hermitianBlockDiag a b c =
      Matrix.diagonal (Complex.ofReal ∘ Sum.elim a (Sum.elim b c)) := by rfl

@[simp, grind =]
theorem hermitianBlockDiag_apply {n m k : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin k → ℝ)
    (i j : Fin n ⊕ Fin m ⊕ Fin k) : hermitianBlockDiag a b c i j =
      if i = j then Complex.ofReal (Sum.elim a (Sum.elim b c) i) else 0 :=
  Matrix.diagonal_apply _ i j

private lemma isHermitian_diagonal_ofReal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal (Complex.ofReal ∘ d)).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

/-- `hermitianBlockDiag a b c` is Hermitian for all real diagonal blocks `a`, `b`, `c`. -/
theorem isHermitian_hermitianBlockDiag {n m k : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ)
    (c : Fin k → ℝ) : (hermitianBlockDiag a b c).IsHermitian :=
  isHermitian_diagonal_ofReal _

/-- Quadratic form of `Matrix.diagonal (Complex.ofReal ∘ d)` on `EuclideanSpace ℂ ι`. -/
theorem inner_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (v : EuclideanSpace ℂ ι) :
    ⟪v, (Matrix.diagonal (Complex.ofReal ∘ d)).toEuclideanLin v⟫_ℂ =
      ((∑ i : ι, d i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, RCLike.inner_apply,
    Function.comp_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]

/-- On a nonempty finite index type, the numerical range of a real diagonal matrix is
`[inf' d, sup' d]` embedded in `ℂ`. -/
theorem numericalRange_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ι → ℝ) : (Matrix.diagonal (Complex.ofReal ∘ d)).numericalRange = Complex.ofReal ''
      Set.Icc (Finset.univ.inf' Finset.univ_nonempty d)
        (Finset.univ.sup' Finset.univ_nonempty d) := by
  let m₀ := Finset.univ.inf' Finset.univ_nonempty d
  let M₀ := Finset.univ.sup' Finset.univ_nonempty d
  refine Set.Subset.antisymm ?_ ?_
  · rintro z hz
    obtain ⟨x, hx, rfl⟩ := Matrix.mem_numericalRange_iff.mp hz
    rw [inner_diagonal_ofReal]
    have hsum : ∑ i : ι, ‖x i‖ ^ 2 = 1 := by
      simpa [hx] using (EuclideanSpace.norm_sq_eq x).symm
    refine ⟨∑ i : ι, d i * ‖x i‖ ^ 2, ⟨?_, ?_⟩, rfl⟩
    · calc m₀ = ∑ i : ι, m₀ * ‖x i‖ ^ 2 := by rw [← Finset.mul_sum, hsum, mul_one]
        _ ≤ ∑ i : ι, d i * ‖x i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i)) (sq_nonneg _)
    · calc ∑ i : ι, d i * ‖x i‖ ^ 2 ≤ ∑ i : ι, M₀ * ‖x i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' d (Finset.mem_univ i)) (sq_nonneg _)
        _ = M₀ := by rw [← Finset.mul_sum, hsum, mul_one]
  · rintro _ ⟨r, ⟨hr₁, hr₂⟩, rfl⟩
    obtain ⟨i_min, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
    obtain ⟨i_max, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    have hm_mem : (m₀ : ℂ) ∈ (Matrix.diagonal (Complex.ofReal ∘ d)).numericalRange := by
      simpa [m₀, ← hmin] using (Matrix.diagonal (Complex.ofReal ∘ d)).diag_mem_numericalRange i_min
    have hM_mem : (M₀ : ℂ) ∈ (Matrix.diagonal (Complex.ofReal ∘ d)).numericalRange := by
      simpa [M₀, ← hmax] using (Matrix.diagonal (Complex.ofReal ∘ d)).diag_mem_numericalRange i_max
    by_cases hEq : m₀ = M₀
    · rwa [le_antisymm (hr₂.trans_eq hEq.symm) hr₁]
    · have hpos : 0 < M₀ - m₀ := sub_pos.mpr (lt_of_le_of_ne (hr₁.trans hr₂) hEq)
      let t : ℝ := (r - m₀) / (M₀ - m₀)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr₁) hpos.le
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hpos).mpr (sub_le_sub_right hr₂ m₀))
      have hconv := (Matrix.convex_numericalRange _) hm_mem hM_mem ht1 ht0 (by ring)
      have hcomb : (1 - t) • (m₀ : ℂ) + t • (M₀ : ℂ) = (r : ℂ) := by
        simp only [Complex.real_smul, t]
        norm_cast
        field_simp [hpos.ne']; ring
      rwa [hcomb] at hconv

private lemma image_ofReal_Icc_eq_iff {α₁ β₁ α₂ β₂ : ℝ} (h₁ : α₁ ≤ β₁) (h₂ : α₂ ≤ β₂) :
    Complex.ofReal '' Set.Icc α₁ β₁ = Complex.ofReal '' Set.Icc α₂ β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  rw [Set.image_eq_image Complex.ofReal_injective]
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have h1 : α₁ ∈ Set.Icc α₂ β₂ := h ▸ ⟨le_rfl, h₁⟩
  have h2 : β₁ ∈ Set.Icc α₂ β₂ := h ▸ ⟨h₁, le_rfl⟩
  have h3 : α₂ ∈ Set.Icc α₁ β₁ := h.symm ▸ ⟨le_rfl, h₂⟩
  have h4 : β₂ ∈ Set.Icc α₁ β₁ := h.symm ▸ ⟨h₂, le_rfl⟩
  exact ⟨le_antisymm h3.1 h1.1, le_antisymm h2.2 h4.2⟩

/-- Endpoint uniqueness for the numerical range of a real diagonal matrix (`α ≤ β`). -/
theorem numericalRange_diagonal_ofReal_eq_image_Icc_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (d : ι → ℝ) {α β : ℝ} (hαβ : α ≤ β) :
    (Matrix.diagonal (Complex.ofReal ∘ d)).numericalRange = Complex.ofReal '' Set.Icc α β ↔
      α = Finset.univ.inf' Finset.univ_nonempty d ∧
        β = Finset.univ.sup' Finset.univ_nonempty d := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hle := (Finset.inf'_le d (Finset.mem_univ i₀)).trans (Finset.le_sup' d (Finset.mem_univ i₀))
  rw [numericalRange_diagonal_ofReal, image_ofReal_Icc_eq_iff hle hαβ, eq_comm,
    and_congr_right_iff]
  exact fun _ ↦ eq_comm

/-- For a constant function `d i = v` on a nonempty finite index type, `inf' d = v` and
`sup' d = v`. -/
theorem inf_eq_of_const {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ) (v : ℝ)
    (hd : ∀ i, d i = v) : Finset.univ.inf' Finset.univ_nonempty d = v ∧
      Finset.univ.sup' Finset.univ_nonempty d = v := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨le_antisymm (by have h := Finset.inf'_le d (Finset.mem_univ i₀); linarith [hd i₀])
      ((Finset.le_inf'_iff Finset.univ_nonempty d).mpr fun i _ ↦ (hd i).ge),
    le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty d).mpr fun i _ ↦ (hd i).le)
      (by have h := Finset.le_sup' d (Finset.mem_univ i₀); linarith [hd i₀])⟩

/-- Under `m ≤ n`, `Matrix.signBlockDiag n m k` is nonzero if and only if `0 < n`. -/
theorem signBlockDiag_ne_zero_iff_of_le {n m k : ℕ} (hnm : m ≤ n) :
    Matrix.signBlockDiag n m k ≠ 0 ↔ 0 < n := by
  refine ⟨fun hne ↦ ?_, fun hn h0 ↦ ?_⟩
  · by_contra hn
    obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hnm
    refine hne ?_
    ext (i | i | i) j <;> [exact i.elim0; exact i.elim0; skip]
    by_cases hij : Sum.inr (Sum.inr i) = j <;> [subst hij; skip] <;> simp [*]
  · have h1 := congrFun (congrFun h0 (Sum.inl ⟨0, hn⟩)) (Sum.inl ⟨0, hn⟩)
    simp at h1

private def swapFirstTwoSum (p q r : ℕ) : Fin q ⊕ Fin p ⊕ Fin r ≃ Fin p ⊕ Fin q ⊕ Fin r where
  toFun | Sum.inl j => Sum.inr (Sum.inl j) | Sum.inr (Sum.inl i) => Sum.inl i
        | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr l)
  invFun | Sum.inl i => Sum.inr (Sum.inl i) | Sum.inr (Sum.inl j) => Sum.inl j
         | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr l)
  left_inv x := by rcases x with j | i | l <;> rfl
  right_inv x := by rcases x with i | j | l <;> rfl

/-- **Signed Thompson simultaneous $*$-congruence reduction**: if Hermitian matrices `A, B` have
no common nonzero isotropic vector, a sign `s ∈ {1, -1}` reduces `(s • A, s • B)` to
`(Matrix.signBlockDiag n m k, hermitianBlockDiag a b c)` with `m ≤ n` and `A ≠ 0 ↔ 0 < n`. -/
theorem exists_sign_congruence_signBlockDiag_and_hermitianBlockDiag
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hiso : ¬ HasCommonIsotropicVec ![A, B]) :
    ∃ (s : ℝ) (n m k : ℕ) (e : Fin n ⊕ Fin m ⊕ Fin k ≃ ι) (X : Matrix ι ι ℂ)
      (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin k → ℝ),
      (s = 1 ∨ s = -1) ∧ m ≤ n ∧ (A ≠ 0 ↔ 0 < n) ∧ IsUnit X ∧
        (Xᴴ * (s • A) * X).submatrix e e = Matrix.signBlockDiag n m k ∧
        (Xᴴ * (s • B) * X).submatrix e e = hermitianBlockDiag a b c ∧
        ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c] ∧
        pencilNumericalRange A (-B) =
          pencilNumericalRange (Matrix.signBlockDiag n m k) (-hermitianBlockDiag a b c) := by
  have hiso' : ∀ x : EuclideanSpace ℂ ι, x ≠ 0 →
      ⟪x, A.toEuclideanLin x⟫_ℂ ≠ 0 ∨ ⟪x, B.toEuclideanLin x⟫_ℂ ≠ 0 := fun x hx ↦ by
    by_contra hboth; push Not at hboth
    exact hiso (hasCommonIsotropicVec_pair_iff.mpr ⟨x, hx, hboth.1, hboth.2⟩)
  obtain ⟨p, q, r, e₀, X, d, hX, hXAX, hXBX⟩ :=
    Matrix.exists_congruence_signBlockDiag_and_diagonal_of_isHermitian hA hB hiso'
  have hUnit_conj_zero (M : Matrix ι ι ℂ) {n' m' k' : ℕ} (e' : Fin n' ⊕ Fin m' ⊕ Fin k' ≃ ι) :
      (Xᴴ * M * X).submatrix e' e' = 0 ↔ M = 0 := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
    have hXMX : Xᴴ * M * X = 0 := by
      ext i j; simpa using congrFun (congrFun h0 (e'.symm i)) (e'.symm j)
    have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
    have hdetH : IsUnit Xᴴ.det := Matrix.det_conjTranspose X ▸ hdet.star
    have hinv : Xᴴ⁻¹ * (Xᴴ * M * X) * X⁻¹ = M := by
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Xᴴ hdetH, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv X hdet, Matrix.mul_one]
    rw [← hinv, hXMX, Matrix.mul_zero, Matrix.zero_mul]
  have finish {s : ℝ} {n m k : ℕ} (e : Fin n ⊕ Fin m ⊕ Fin k ≃ ι)
      (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin k → ℝ) (hs : s = 1 ∨ s = -1) (hnm : m ≤ n)
      (hA_red : (Xᴴ * (s • A) * X).submatrix e e = Matrix.signBlockDiag n m k)
      (hB_red : (Xᴴ * (s • B) * X).submatrix e e = hermitianBlockDiag a b c) :
      (A ≠ 0 ↔ 0 < n) ∧ ¬ HasCommonIsotropicVec
          ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c] ∧
        pencilNumericalRange A (-B) =
          pencilNumericalRange (Matrix.signBlockDiag n m k) (-hermitianBlockDiag a b c) := by
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hA_ne_iff : A ≠ 0 ↔ 0 < n := by
      rw [← signBlockDiag_ne_zero_iff_of_le hnm, ← hA_red, not_iff_not, hUnit_conj_zero,
        smul_eq_zero_iff_right hs_ne]
    have hpair_eq : ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c] =
        fun idx ↦ (Xᴴ * (![s • A, s • B] idx) * X).submatrix e e := by
      ext idx u v
      fin_cases idx
      · exact congrFun (congrFun hA_red.symm u) v
      · exact congrFun (congrFun hB_red.symm u) v
    have hiso_red :
        ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c] := by
      rw [hpair_eq, hasCommonIsotropicVec_submatrix_equiv_iff,
        hasCommonIsotropicVec_conjTranspose_mul_mul_iff _ hX, hasCommonIsotropicVec_pair_iff]
      rintro ⟨v, hv, hvA, hvB⟩
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
      rw [← Complex.coe_smul, map_smul, LinearMap.smul_apply, inner_smul_right,
        mul_eq_zero] at hvA hvB
      exact hiso (hasCommonIsotropicVec_pair_iff.mpr
        ⟨v, hv, hvA.resolve_left hsC, hvB.resolve_left hsC⟩)
    have hnegB : -hermitianBlockDiag a b c = (Xᴴ * (-(s • B)) * X).submatrix e e := by
      rw [← hB_red]; ext u v; simp
    refine ⟨hA_ne_iff, hiso_red, ?_⟩
    rw [← hA_red, hnegB, pencilNumericalRange_submatrix_equiv,
      pencilNumericalRange_conjTranspose_mul_mul hX]
    rcases hs with rfl | rfl
    · simp
    · rw [neg_one_smul, neg_one_smul, pencilNumericalRange_neg_neg]
  by_cases hqp : q ≤ p
  · let a : Fin p → ℝ := fun i ↦ d (Sum.inl i)
    let b : Fin q → ℝ := fun j ↦ d (Sum.inr (Sum.inl j))
    let c : Fin r → ℝ := fun l ↦ d (Sum.inr (Sum.inr l))
    have hA1 : (Xᴴ * ((1 : ℝ) • A) * X).submatrix e₀ e₀ = Matrix.signBlockDiag p q r := by
      simpa using hXAX
    have hB1 : (Xᴴ * ((1 : ℝ) • B) * X).submatrix e₀ e₀ = hermitianBlockDiag a b c := by
      rw [one_smul, hXBX, hermitianBlockDiag_def]; congr 1; ext (i | j | l) <;> rfl
    obtain ⟨h1, h2, h3⟩ := finish e₀ a b c (Or.inl rfl) hqp hA1 hB1
    exact ⟨1, p, q, r, e₀, X, a, b, c, Or.inl rfl, hqp, h1, hX, hA1, hB1, h2, h3⟩
  · have hpq : p ≤ q := Nat.le_of_not_ge hqp
    let sw := swapFirstTwoSum p q r
    let e := sw.trans e₀
    let a : Fin q → ℝ := fun j ↦ -d (Sum.inr (Sum.inl j))
    let b : Fin p → ℝ := fun i ↦ -d (Sum.inl i)
    let c : Fin r → ℝ := fun l ↦ -d (Sum.inr (Sum.inr l))
    have hneg_sub (M : Matrix ι ι ℂ) : (Xᴴ * ((-1 : ℝ) • M) * X).submatrix e e =
        -((Xᴴ * M * X).submatrix e₀ e₀).submatrix sw sw := by ext u v; simp [e]
    have hA_neg : (Xᴴ * ((-1 : ℝ) • A) * X).submatrix e e = Matrix.signBlockDiag q p r := by
      rw [hneg_sub A, hXAX]; ext u v
      by_cases huv : u = v
      · subst huv; rcases u with j | i | l <;> simp [sw, swapFirstTwoSum]
      · simp [Matrix.submatrix_apply, huv, sw.injective.ne huv]
    have hB_neg : (Xᴴ * ((-1 : ℝ) • B) * X).submatrix e e = hermitianBlockDiag a b c := by
      rw [hneg_sub B, hXBX, hermitianBlockDiag_def]; ext u v
      by_cases huv : u = v
      · subst huv; rcases u with j | i | l <;> simp [sw, swapFirstTwoSum, a, b, c]
      · simp [huv]
    obtain ⟨h1, h2, h3⟩ := finish e a b c (Or.inr rfl) hpq hA_neg hB_neg
    exact ⟨-1, q, p, r, e, X, a, b, c, Or.inr rfl, hpq, h1, hX, hA_neg, hB_neg, h2, h3⟩
end BlockDiagAndReduction

/-! ### Block-Diagonal Definiteness and Quadratic-Form Weight Helpers -/

section BlockDiagHelpers
/-- A real diagonal matrix is positive semidefinite iff all diagonal entries are nonnegative. -/
theorem posSemidef_diagonal_ofReal_iff {ι : Type*} [Finite ι] [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal (Complex.ofReal ∘ d)).PosSemidef ↔ ∀ i, 0 ≤ d i := by
  cases nonempty_fintype ι; rw [Matrix.posSemidef_diagonal_iff]; simp [Complex.nonneg_iff]

/-- A real diagonal matrix is positive definite iff all diagonal entries are positive. -/
theorem posDef_diagonal_ofReal_iff {ι : Type*} [Finite ι] [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal (Complex.ofReal ∘ d)).PosDef ↔ ∀ i, 0 < d i := by
  cases nonempty_fintype ι; rw [Matrix.posDef_diagonal_iff]; simp [Complex.pos_iff]

/-- A real diagonal matrix is invertible iff all diagonal entries are nonzero. -/
theorem isUnit_diagonal_ofReal_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    IsUnit (Matrix.diagonal (Complex.ofReal ∘ d)) ↔ ∀ i, d i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp [Complex.ofReal_eq_zero]

/-- Negating a real diagonal matrix negates its real diagonal entries. -/
theorem neg_diagonal_ofReal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    -Matrix.diagonal (Complex.ofReal ∘ d) = Matrix.diagonal (Complex.ofReal ∘ fun i ↦ -d i) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private def signRealVec (n m k : ℕ) : Fin n ⊕ Fin m ⊕ Fin k → ℝ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -1) (fun _ ↦ 0))
private lemma signBlockDiag_eq_diagonal_ofReal (n m k : ℕ) :
    Matrix.signBlockDiag n m k = Matrix.diagonal (Complex.ofReal ∘ signRealVec n m k) := by
  rw [Matrix.signBlockDiag_def]; congr 1; ext (i | j | l) <;> simp [signRealVec]

/-- `Matrix.signBlockDiag n m k` is positive semidefinite if and only if `m = 0`. -/
theorem posSemidef_signBlockDiag_iff {n m k : ℕ} :
    (Matrix.signBlockDiag n m k).PosSemidef ↔ m = 0 := by
  rw [signBlockDiag_eq_diagonal_ofReal, posSemidef_diagonal_ofReal_iff]
  refine ⟨fun h ↦ by_contra fun hm ↦ ?_, fun hm idx ↦ ?_⟩
  · have h1 := h (Sum.inr (Sum.inl ⟨0, Nat.pos_of_ne_zero hm⟩))
    dsimp [signRealVec] at h1; linarith
  · subst hm
    rcases idx with i | j | l <;> [simp [signRealVec]; exact j.elim0; simp [signRealVec]]

/-- `Matrix.signBlockDiag n m k` is invertible if and only if `k = 0`. -/
theorem isUnit_signBlockDiag_iff {n m k : ℕ} :
    IsUnit (Matrix.signBlockDiag n m k) ↔ k = 0 := by
  rw [signBlockDiag_eq_diagonal_ofReal, isUnit_diagonal_ofReal_iff]
  refine ⟨fun h ↦ by_contra fun hk ↦ ?_, fun hk idx ↦ ?_⟩
  · exact h (Sum.inr (Sum.inr ⟨0, Nat.pos_of_ne_zero hk⟩)) (by simp [signRealVec])
  · subst hk
    rcases idx with i | j | l <;> [simp [signRealVec]; simp [signRealVec]; exact l.elim0]

/-- `Matrix.signBlockDiag n m k` is positive definite if and only if `m = 0 ∧ k = 0`. -/
theorem posDef_signBlockDiag_iff {n m k : ℕ} :
    (Matrix.signBlockDiag n m k).PosDef ↔ m = 0 ∧ k = 0 := by
  rw [signBlockDiag_eq_diagonal_ofReal, posDef_diagonal_ofReal_iff]
  refine ⟨fun h ↦ ⟨by_contra fun hm ↦ ?_, by_contra fun hk ↦ ?_⟩, fun ⟨hm, hk⟩ idx ↦ ?_⟩
  · have h1 := h (Sum.inr (Sum.inl ⟨0, Nat.pos_of_ne_zero hm⟩))
    dsimp [signRealVec] at h1; linarith
  · have h1 := h (Sum.inr (Sum.inr ⟨0, Nat.pos_of_ne_zero hk⟩))
    dsimp [signRealVec] at h1; linarith
  · subst hm hk
    rcases idx with i | j | l <;> [simp [signRealVec]; exact j.elim0; exact l.elim0]

private lemma neg_posSemidef_signBlockDiag_iff {n m k : ℕ} :
    (-Matrix.signBlockDiag n m k).PosSemidef ↔ n = 0 := by
  rw [signBlockDiag_eq_diagonal_ofReal, neg_diagonal_ofReal, posSemidef_diagonal_ofReal_iff]
  refine ⟨fun h ↦ by_contra fun hn ↦ ?_, fun hn idx ↦ ?_⟩
  · have h1 := h (Sum.inl ⟨0, Nat.pos_of_ne_zero hn⟩)
    dsimp [signRealVec] at h1; linarith
  · subst hn
    rcases idx with i | j | l <;> [exact i.elim0; simp [signRealVec]; simp [signRealVec]]

/-- `Matrix.signBlockDiag n m k` is indefinite if and only if `0 < n ∧ 0 < m`. -/
theorem isIndefinite_signBlockDiag_iff {n m k : ℕ} :
    IsIndefinite (Matrix.signBlockDiag n m k) ↔ 0 < n ∧ 0 < m := by
  rw [isIndefinite_iff, and_iff_right (Matrix.isHermitian_signBlockDiag n m k),
    posSemidef_signBlockDiag_iff, neg_posSemidef_signBlockDiag_iff]
  omega

/-- Quadratic form of `Matrix.signBlockDiag n m k` on `EuclideanSpace ℂ`. -/
theorem inner_signBlockDiag {n m k : ℕ} (v : EuclideanSpace ℂ (Fin n ⊕ Fin m ⊕ Fin k)) :
    ⟪v, (Matrix.signBlockDiag n m k).toEuclideanLin v⟫_ℂ =
      ((∑ i : Fin n, ‖v (Sum.inl i)‖ ^ 2 -
        ∑ j : Fin m, ‖v (Sum.inr (Sum.inl j))‖ ^ 2 : ℝ) : ℂ) := by
  rw [signBlockDiag_eq_diagonal_ofReal, inner_diagonal_ofReal, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp [signRealVec, sub_eq_add_neg]

/-- Quadratic form of `hermitianBlockDiag a b c` on `EuclideanSpace ℂ`. -/
theorem inner_hermitianBlockDiag {n m k : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin k → ℝ)
    (v : EuclideanSpace ℂ (Fin n ⊕ Fin m ⊕ Fin k)) :
    ⟪v, (hermitianBlockDiag a b c).toEuclideanLin v⟫_ℂ =
      ((∑ i : Fin n, a i * ‖v (Sum.inl i)‖ ^ 2 + ∑ j : Fin m, b j * ‖v (Sum.inr (Sum.inl j))‖ ^ 2
        + ∑ l : Fin k, c l * ‖v (Sum.inr (Sum.inr l))‖ ^ 2 : ℝ) : ℂ) := by
  rw [hermitianBlockDiag_def, inner_diagonal_ofReal, Fintype.sum_sum_type, Fintype.sum_sum_type,
    add_assoc]
  rfl

/-- Realization of nonnegative weights `p`, `q`, `r` with positive sum by a nonzero vector. -/
theorem exists_vec_of_nonneg_weights {n m k : ℕ} {p : Fin n → ℝ} {q : Fin m → ℝ}
    {r : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hr : ∀ l, 0 ≤ r l)
    (hpos : 0 < ∑ i, p i + ∑ j, q j + ∑ l, r l) :
    ∃ v : EuclideanSpace ℂ (Fin n ⊕ Fin m ⊕ Fin k), v ≠ 0 ∧ (∀ i, ‖v (Sum.inl i)‖ ^ 2 = p i) ∧
        (∀ j, ‖v (Sum.inr (Sum.inl j))‖ ^ 2 = q j) ∧
        (∀ l, ‖v (Sum.inr (Sum.inr l))‖ ^ 2 = r l) := by
  let v : EuclideanSpace ℂ (Fin n ⊕ Fin m ⊕ Fin k) := WithLp.toLp 2 (Sum.elim
    (fun i ↦ (Real.sqrt (p i) : ℂ)) (Sum.elim (fun j ↦ (Real.sqrt (q j) : ℂ))
      (fun l ↦ (Real.sqrt (r l) : ℂ))))
  have hsq_sqrt {x : ℝ} (hx : 0 ≤ x) : ‖(Real.sqrt x : ℂ)‖ ^ 2 = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx]
  have hvi (i : Fin n) : ‖v (Sum.inl i)‖ ^ 2 = p i := hsq_sqrt (hp i)
  have hvj (j : Fin m) : ‖v (Sum.inr (Sum.inl j))‖ ^ 2 = q j := hsq_sqrt (hq j)
  have hvl (l : Fin k) : ‖v (Sum.inr (Sum.inr l))‖ ^ 2 = r l := hsq_sqrt (hr l)
  refine ⟨v, fun h0 ↦ ?_, hvi, hvj, hvl⟩
  have hsq := EuclideanSpace.norm_sq_eq v
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsq
  simp only [hvi, hvj, hvl] at hsq
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith

private lemma not_isotropic_weights {n m k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {c : Fin k → ℝ}
    (hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c])
    {p : Fin n → ℝ} {q : Fin m → ℝ} {r : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hr : ∀ l, 0 ≤ r l)
    (hpos : 0 < ∑ i, p i + ∑ j, q j + ∑ l, r l) (hA : ∑ i, p i = ∑ j, q j)
    (hB : ∑ i, a i * p i + ∑ j, b j * q j + ∑ l, c l * r l = 0) : False := by
  obtain ⟨v, hv_ne, hvi, hvj, hvl⟩ := exists_vec_of_nonneg_weights hp hq hr hpos
  refine hiso (hasCommonIsotropicVec_pair_iff.mpr ⟨v, hv_ne, ?_, ?_⟩)
  · rw [inner_signBlockDiag]; simp only [hvi, hvj, hA, sub_self, Complex.ofReal_zero]
  · rw [inner_hermitianBlockDiag]; simp only [hvi, hvj, hvl, hB, Complex.ofReal_zero]
private lemma c_ne_zero_of_not_isotropic {n m k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {c : Fin k → ℝ}
    (hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c])
    (l : Fin k) : c l ≠ 0 := fun hcl ↦
  not_isotropic_weights hiso (p := 0) (q := 0) (r := fun l' ↦ if l' = l then 1 else 0)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by split_ifs <;> norm_num)
    (by simp) (by simp) (by simp [hcl])

/-- Without common nonzero isotropic vectors, the zero-block entries `c l` are either all
positive or all negative. -/
theorem forall_c_pos_or_forall_c_neg {n m k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ}
    {c : Fin k → ℝ}
    (hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c]) :
    (∀ l, 0 < c l) ∨ (∀ l, c l < 0) := by
  by_contra hboth; push Not at hboth
  obtain ⟨⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩ := hboth
  have hc₁ : c l₁ < 0 := lt_of_le_of_ne hl₁ (c_ne_zero_of_not_isotropic hiso l₁)
  have hc₂ : 0 < c l₂ := lt_of_le_of_ne hl₂ (c_ne_zero_of_not_isotropic hiso l₂).symm
  let r : Fin k → ℝ := fun l ↦
    c l₂ * (if l = l₁ then 1 else 0) + (-c l₁) * (if l = l₂ then 1 else 0)
  refine not_isotropic_weights hiso (p := 0) (q := 0) (r := r) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ by dsimp only [r]; split_ifs <;> linarith)
    (by simp [r, Finset.sum_add_distrib]; linarith) (by simp) ?_
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, r, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  ring

/-- Negating the diagonal blocks `a`, `b`, `c` negates `hermitianBlockDiag a b c`. -/
theorem hermitianBlockDiag_neg {n m k : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ)
    (c : Fin k → ℝ) : hermitianBlockDiag (-a) (-b) (-c) = -hermitianBlockDiag a b c := by
  ext u v
  by_cases huv : u = v <;> [subst huv; skip]
  · rcases u with i | j | l <;> simp
  · simp [huv]

/-- Negating the second matrix preserves the absence of a common nonzero isotropic vector. -/
theorem not_hasCommonIsotropicVec_neg_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hiso : ¬ HasCommonIsotropicVec ![A, B]) :
    ¬ HasCommonIsotropicVec ![A, -B] := by
  rw [hasCommonIsotropicVec_pair_iff]
  rintro ⟨v, hv, hA, hB⟩
  rw [map_neg, LinearMap.neg_apply, inner_neg_right, neg_eq_zero] at hB
  exact hiso (hasCommonIsotropicVec_pair_iff.mpr ⟨v, hv, hA, hB⟩)

private lemma forall_add_pos_of_c_pos {n m k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {c : Fin k → ℝ}
    (hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c])
    {l₀ : Fin k} (hcl : 0 < c l₀) (i : Fin n) (j : Fin m) : 0 < a i + b j := by
  by_contra hle; push Not at hle
  let t : ℝ := -(a i + b j) / c l₀
  refine not_isotropic_weights hiso (p := fun i' ↦ if i' = i then 1 else 0)
    (q := fun j' ↦ if j' = j then 1 else 0) (r := fun l' ↦ if l' = l₀ then t else 0)
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by split_ifs <;> norm_num)
    (fun _ ↦ by split_ifs <;> [exact div_nonneg (by linarith) hcl.le; norm_num])
    (by simp; linarith [div_nonneg (show 0 ≤ -(a i + b j) by linarith) hcl.le]) (by simp) ?_
  have h1 : (∑ i', a i' * if i' = i then 1 else 0) = a i := by simp
  have h2 : (∑ j', b j' * if j' = j then 1 else 0) = b j := by simp
  have h3 : (∑ l', c l' * if l' = l₀ then t else 0) = c l₀ * t := by simp
  rw [h1, h2, h3]; dsimp only [t]; field_simp [hcl.ne']; ring
private lemma forall_add_neg_of_c_neg {n m k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {c : Fin k → ℝ}
    (hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c])
    {l₀ : Fin k} (hcl : c l₀ < 0) (i : Fin n) (j : Fin m) : a i + b j < 0 := by
  have hiso' : ¬ HasCommonIsotropicVec
      ![Matrix.signBlockDiag n m k, hermitianBlockDiag (-a) (-b) (-c)] :=
    hermitianBlockDiag_neg a b c ▸ not_hasCommonIsotropicVec_neg_right hiso
  have hp := forall_add_pos_of_c_pos hiso' (l₀ := l₀) (neg_pos.mpr hcl) i j
  dsimp at hp; linarith
private lemma add_ne_zero_of_not_isotropic {n m k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ}
    {c : Fin k → ℝ}
    (hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c])
    (i : Fin n) (j : Fin m) : a i + b j ≠ 0 := fun h0 ↦
  not_isotropic_weights hiso (p := fun i' ↦ if i' = i then 1 else 0)
    (q := fun j' ↦ if j' = j then 1 else 0) (r := 0)
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ le_rfl)
    (by simp) (by simp) (by simp [h0])
private lemma forall_add_pos_or_forall_add_neg {n m k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ}
    {c : Fin k → ℝ}
    (hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c]) :
    (∀ i j, 0 < a i + b j) ∨ (∀ i j, a i + b j < 0) := by
  by_contra hboth; push Not at hboth
  obtain ⟨⟨i₁, j₁, h₁⟩, ⟨i₂, j₂, h₂⟩⟩ := hboth
  have hu₁ : a i₁ + b j₁ < 0 := lt_of_le_of_ne h₁ (add_ne_zero_of_not_isotropic hiso i₁ j₁)
  have hu₂ : 0 < a i₂ + b j₂ := lt_of_le_of_ne h₂ (add_ne_zero_of_not_isotropic hiso i₂ j₂).symm
  set u₁ := a i₁ + b j₁
  set u₂ := a i₂ + b j₂
  let p : Fin n → ℝ := fun i ↦ u₂ * (if i = i₁ then 1 else 0) + (-u₁) * (if i = i₂ then 1 else 0)
  let q : Fin m → ℝ := fun j ↦ u₂ * (if j = j₁ then 1 else 0) + (-u₁) * (if j = j₂ then 1 else 0)
  have hsump : ∑ i, p i = u₂ - u₁ := by simp [p, Finset.sum_add_distrib, sub_eq_add_neg]
  have hsumq : ∑ j, q j = u₂ - u₁ := by simp [q, Finset.sum_add_distrib, sub_eq_add_neg]
  refine not_isotropic_weights hiso (fun _ ↦ by dsimp only [p]; split_ifs <;> linarith)
    (fun _ ↦ by dsimp only [q]; split_ifs <;> linarith) (r := 0) (fun _ ↦ le_rfl)
    (by simp [hsump, hsumq]; linarith) (hsump.trans hsumq.symm) ?_
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, p, q, mul_add,
    Finset.sum_add_distrib, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  dsimp only [u₁, u₂]; ring

/-- Membership equivalence `z ∈ pencilNumericalRange A (-B) ↔ -z ∈ pencilNumericalRange A B`. -/
theorem mem_pencilNumericalRange_neg_right_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} {z : ℂ} :
    z ∈ pencilNumericalRange A (-B) ↔ -z ∈ pencilNumericalRange A B := by
  rw [mem_pencilNumericalRange_iff, mem_pencilNumericalRange_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  have hlin : -z • A + B = -(z • A + -B) := by ext i j; simp; ring
  rw [hlin, map_neg, LinearMap.neg_apply, inner_neg_right, neg_eq_zero]

/-- For an indefinite sign-block pencil with `0 < min a + min b`, `W(A z - B)` is
`ℝ \ (-min b, min a)`. -/
theorem pencilNumericalRange_signBlockDiag_of_inf_add_pos {n m k : ℕ}
    [Nonempty (Fin n)] [Nonempty (Fin m)] {a : Fin n → ℝ} {b : Fin m → ℝ} {c : Fin k → ℝ}
    (hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c])
    (hpos : 0 < Finset.univ.inf' Finset.univ_nonempty a +
      Finset.univ.inf' Finset.univ_nonempty b) :
    let α₁ := Finset.univ.inf' Finset.univ_nonempty a;
    let α₂ := Finset.univ.inf' Finset.univ_nonempty b;
    -α₂ < α₁ ∧
      pencilNumericalRange (Matrix.signBlockDiag n m k) (-hermitianBlockDiag a b c) =
        Complex.ofReal '' (Set.univ \ Set.Ioo (-α₂) α₁) := by
  dsimp only
  set α₁ := Finset.univ.inf' Finset.univ_nonempty a
  set α₂ := Finset.univ.inf' Finset.univ_nonempty b
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b
  have hmem_iff (z : ℂ) :
      z ∈ pencilNumericalRange (Matrix.signBlockDiag n m k) (-hermitianBlockDiag a b c) ↔
        ∃ v : EuclideanSpace ℂ (Fin n ⊕ Fin m ⊕ Fin k), v ≠ 0 ∧
          z * ((∑ i, ‖v (Sum.inl i)‖ ^ 2 - ∑ j, ‖v (Sum.inr (Sum.inl j))‖ ^ 2 : ℝ) : ℂ) =
            ((∑ i, a i * ‖v (Sum.inl i)‖ ^ 2 + ∑ j, b j * ‖v (Sum.inr (Sum.inl j))‖ ^ 2 +
              ∑ l, c l * ‖v (Sum.inr (Sum.inr l))‖ ^ 2 : ℝ) : ℂ) := by
    rw [mem_pencilNumericalRange_iff]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    rw [map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      inner_add_right, inner_smul_right, inner_neg_right, inner_signBlockDiag,
      inner_hermitianBlockDiag, ← sub_eq_add_neg, sub_eq_zero]
  have hc_pos : ∀ l : Fin k, 0 < c l := fun l ↦ by
    by_contra hle
    have hneg := forall_add_neg_of_c_neg hiso
      (lt_of_le_of_ne (not_lt.mp hle) (c_ne_zero_of_not_isotropic hiso l)) i_min j_min
    rw [← hi_min, ← hj_min] at hneg; linarith
  refine ⟨by linarith, Set.Subset.antisymm ?_ ?_⟩
  · rintro z hz
    obtain ⟨v, hv_ne, hv_eq⟩ := (hmem_iff z).mp hz
    set P : ℝ := ∑ i, ‖v (Sum.inl i)‖ ^ 2
    set Q : ℝ := ∑ j, ‖v (Sum.inr (Sum.inl j))‖ ^ 2
    set R : ℝ := ∑ l, ‖v (Sum.inr (Sum.inr l))‖ ^ 2
    have hPQR : 0 < P + Q + R := by
      have hv_sq := EuclideanSpace.norm_sq_eq v
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc] at hv_sq
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv_ne)]
    have hPQ_ne : P ≠ Q := fun heq ↦ by
      rw [heq, sub_self, Complex.ofReal_zero, mul_zero] at hv_eq
      exact not_isotropic_weights hiso (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
        (fun _ ↦ sq_nonneg _) hPQR heq (Complex.ofReal_eq_zero.mp hv_eq.symm)
    have him := congrArg Complex.im hv_eq
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him
    have hzim : z.im = 0 := (mul_eq_zero.mp him).resolve_right (sub_ne_zero.mpr hPQ_ne)
    have hzre := congrArg Complex.re hv_eq
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hzre
    refine ⟨z.re, ⟨trivial, fun ⟨h1, h2⟩ ↦ ?_⟩, Complex.ext rfl hzim.symm⟩
    have hlb_a : (α₁ - z.re) * P ≤ ∑ i, (a i - z.re) * ‖v (Sum.inl i)‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (by linarith [Finset.inf'_le a (Finset.mem_univ i)]) (sq_nonneg _)
    have hlb_b : (α₂ + z.re) * Q ≤ ∑ j, (b j + z.re) * ‖v (Sum.inr (Sum.inl j))‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (by linarith [Finset.inf'_le b (Finset.mem_univ j)]) (sq_nonneg _)
    have hP_nn : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_pos : 0 < ∑ i, (a i - z.re) * ‖v (Sum.inl i)‖ ^ 2 +
        ∑ j, (b j + z.re) * ‖v (Sum.inr (Sum.inl j))‖ ^ 2 +
        ∑ l, c l * ‖v (Sum.inr (Sum.inr l))‖ ^ 2 := by
      by_cases hR0 : R = 0
      · have hcR_nn : 0 ≤ ∑ l, c l * ‖v (Sum.inr (Sum.inr l))‖ ^ 2 :=
          Finset.sum_nonneg fun l _ ↦ mul_nonneg (hc_pos l).le (sq_nonneg _)
        rcases hP_nn.eq_or_lt with hP0 | hPp
        · rw [← hP0, mul_zero] at hlb_a
          linarith [mul_pos (show 0 < α₂ + z.re by linarith) (show 0 < Q by linarith)]
        · linarith [mul_pos (show 0 < α₁ - z.re by linarith) hPp,
            mul_nonneg (show 0 ≤ α₂ + z.re by linarith) hQ_nn]
      · obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin k, 0 < ‖v (Sum.inr (Sum.inr l₀))‖ ^ 2 := by
          by_contra hall; push Not at hall
          exact hR0 (le_antisymm
            (Finset.sum_nonpos fun l _ ↦ hall l) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hcR_pos : 0 < ∑ l, c l * ‖v (Sum.inr (Sum.inr l))‖ ^ 2 :=
          Finset.sum_pos' (fun l _ ↦ mul_nonneg (hc_pos l).le (sq_nonneg _))
            ⟨l₀, Finset.mem_univ l₀, mul_pos (hc_pos l₀) hl₀⟩
        linarith [mul_nonneg (show 0 ≤ α₁ - z.re by linarith) hP_nn,
          mul_nonneg (show 0 ≤ α₂ + z.re by linarith) hQ_nn]
    have hid : ∑ i, (a i - z.re) * ‖v (Sum.inl i)‖ ^ 2 +
        ∑ j, (b j + z.re) * ‖v (Sum.inr (Sum.inl j))‖ ^ 2 =
        ∑ i, a i * ‖v (Sum.inl i)‖ ^ 2 + ∑ j, b j * ‖v (Sum.inr (Sum.inl j))‖ ^ 2 -
          z.re * (P - Q) := by
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, P, Q]; ring
    linarith
  · rintro _ ⟨r, hr, rfl⟩
    rw [hmem_iff]
    have hsplit : r ≤ -α₂ ∨ α₁ ≤ r := by
      by_contra h; push Not at h; exact hr.2 ⟨h.1, h.2⟩
    let s := if r ≤ -α₂ then -α₂ - r else α₂ + r
    let t := if r ≤ -α₂ then α₁ - r else r - α₁
    obtain ⟨v, hv_ne, hvi, hvj, hvl⟩ := exists_vec_of_nonneg_weights
      (p := fun i ↦ if i = i_min then s else 0) (q := fun j ↦ if j = j_min then t else 0)
      (r := 0) (fun _ ↦ by dsimp only [s]; split_ifs <;> rcases hsplit with h | h <;> linarith)
      (fun _ ↦ by dsimp only [t]; split_ifs <;> rcases hsplit with h | h <;> linarith)
      (fun _ ↦ le_rfl)
      (by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply,
            Finset.sum_const_zero, add_zero]
          dsimp only [s, t]; split_ifs <;> rcases hsplit with h | h <;> linarith)
    refine ⟨v, hv_ne, ?_⟩
    simp only [hvi, hvj, hvl, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.zero_apply, Finset.sum_const_zero, add_zero, ← hi_min, ← hj_min]
    norm_cast; dsimp only [s, t]; split_ifs <;> ring

/-- Infimum of a negated real function on a nonempty finite index type equals `-sup' f`. -/
theorem inf_neg_eq_neg_sup {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ -f i) =
      -Finset.univ.sup' Finset.univ_nonempty f := by
  refine le_antisymm ?_ ((Finset.le_inf'_iff Finset.univ_nonempty (fun i ↦ -f i)).mpr
    fun i _ ↦ neg_le_neg (Finset.le_sup' f (Finset.mem_univ i)))
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  rw [hi₀]; exact Finset.inf'_le (fun i ↦ -f i) (Finset.mem_univ i₀)

/-- General punctured-line numerical range `W(A z - B) = ℝ \ (α, β)` (`α < β`) for an indefinite
sign-block pencil without common nonzero isotropic vectors. -/
theorem pencilNumericalRange_signBlockDiag_of_pos_pos {n m k : ℕ}
    [Nonempty (Fin n)] [Nonempty (Fin m)] {a : Fin n → ℝ} {b : Fin m → ℝ} {c : Fin k → ℝ}
    (hiso : ¬ HasCommonIsotropicVec ![Matrix.signBlockDiag n m k, hermitianBlockDiag a b c]) :
    let α₁ := Finset.univ.inf' Finset.univ_nonempty a;
    let β₁ := Finset.univ.sup' Finset.univ_nonempty a;
    let α₂ := Finset.univ.inf' Finset.univ_nonempty b;
    let β₂ := Finset.univ.sup' Finset.univ_nonempty b;
    let α := if 0 < α₁ + α₂ then -α₂ else β₁; let β := if 0 < α₁ + α₂ then α₁ else -β₂;
    α < β ∧ pencilNumericalRange (Matrix.signBlockDiag n m k) (-hermitianBlockDiag a b c) =
      Complex.ofReal '' (Set.univ \ Set.Ioo α β) := by
  dsimp only
  set α₁ := Finset.univ.inf' Finset.univ_nonempty a
  set β₁ := Finset.univ.sup' Finset.univ_nonempty a
  set α₂ := Finset.univ.inf' Finset.univ_nonempty b
  set β₂ := Finset.univ.sup' Finset.univ_nonempty b
  by_cases hpos : 0 < α₁ + α₂
  · simpa only [hpos, ↓reduceIte] using pencilNumericalRange_signBlockDiag_of_inf_add_pos hiso hpos
  · simp only [hpos, ↓reduceIte]
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
    obtain ⟨j_min, _, hj_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b
    obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty b
    have hall_neg : ∀ i j, a i + b j < 0 :=
      (forall_add_pos_or_forall_add_neg hiso).resolve_left fun hall_p ↦ by
        have hp := hall_p i_min j_min; rw [← hi_min, ← hj_min] at hp; exact hpos hp
    have hβ_neg : β₁ + β₂ < 0 := by simpa only [← hi_max, ← hj_max] using hall_neg i_max j_max
    have hiso_neg : ¬ HasCommonIsotropicVec
        ![Matrix.signBlockDiag n m k, hermitianBlockDiag (-a) (-b) (-c)] :=
      hermitianBlockDiag_neg a b c ▸ not_hasCommonIsotropicVec_neg_right hiso
    have hinf_a : Finset.univ.inf' Finset.univ_nonempty (-a) = -β₁ := inf_neg_eq_neg_sup a
    have hinf_b : Finset.univ.inf' Finset.univ_nonempty (-b) = -β₂ := inf_neg_eq_neg_sup b
    obtain ⟨_, hW_neg⟩ := pencilNumericalRange_signBlockDiag_of_inf_add_pos hiso_neg
      (by rw [hinf_a, hinf_b]; linarith)
    rw [hermitianBlockDiag_neg, neg_neg, hinf_a, hinf_b, neg_neg] at hW_neg
    refine ⟨by linarith, ?_⟩
    ext z; rw [mem_pencilNumericalRange_neg_right_iff, hW_neg]
    exact ⟨fun ⟨r, hr, hzr⟩ ↦ ⟨-r, ⟨trivial, fun ⟨h1, h2⟩ ↦ hr.2 ⟨by linarith, by linarith⟩⟩,
        by rw [Complex.ofReal_neg, hzr, neg_neg]⟩,
      fun ⟨r, hr, hzr⟩ ↦ ⟨-r, ⟨trivial, fun ⟨h1, h2⟩ ↦ hr.2 ⟨by linarith, by linarith⟩⟩,
        by rw [Complex.ofReal_neg, hzr]⟩⟩
end BlockDiagHelpers

/-! ### Concrete $2 \times 2$ Indefinite Hermitian Example -/

section BebianoExample
/-- The $2 \times 2$ indefinite Hermitian matrix `diag(1, -1)`. -/
def bebianoMatrixA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
/-- Definitional expansion of `Papers.arxiv_2205_05051.bebianoMatrixA`. -/
theorem bebianoMatrixA_def : bebianoMatrixA = Matrix.diagonal ![1, -1] := by rfl
/-- `bebianoMatrixA` is Hermitian. -/
theorem isHermitian_bebianoMatrixA : bebianoMatrixA.IsHermitian := by
  rw [bebianoMatrixA_def, Matrix.IsHermitian]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The $2 \times 2$ indefinite Hermitian matrix `diag(2, -1)`. -/
def bebianoMatrixB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, -1]
/-- Definitional expansion of `Papers.arxiv_2205_05051.bebianoMatrixB`. -/
theorem bebianoMatrixB_def : bebianoMatrixB = Matrix.diagonal ![2, -1] := by rfl
/-- `bebianoMatrixB` is Hermitian. -/
theorem isHermitian_bebianoMatrixB : bebianoMatrixB.IsHermitian := by
  rw [bebianoMatrixB_def, Matrix.IsHermitian]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private def finTwoBlockEquiv : Fin 1 ⊕ Fin 1 ⊕ Fin 0 ≃ Fin 2 where
  toFun | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr l) => l.elim0
  invFun | 0 => Sum.inl 0 | 1 => Sum.inr (Sum.inl 0)
  left_inv x := by rcases x with i | j | l <;> [fin_cases i; fin_cases j; exact l.elim0] <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma bebiano_submatrix_eq :
    bebianoMatrixA.submatrix finTwoBlockEquiv finTwoBlockEquiv = Matrix.signBlockDiag 1 1 0 ∧
      bebianoMatrixB.submatrix finTwoBlockEquiv finTwoBlockEquiv =
        hermitianBlockDiag ![2] ![-1] Fin.elim0 := by
  refine ⟨?_, ?_⟩ <;>
    (ext (i | j | l) (i' | j' | l') <;>
      [ (fin_cases i; fin_cases i'); (fin_cases i; fin_cases j'); exact l'.elim0;
        (fin_cases j; fin_cases i'); (fin_cases j; fin_cases j'); exact l'.elim0;
        exact l.elim0; exact l.elim0; exact l.elim0 ] <;>
      simp [bebianoMatrixA_def, bebianoMatrixB_def, finTwoBlockEquiv])

private lemma bebiano_submatrix_pair_eq :
    (fun idx ↦ (![bebianoMatrixA, bebianoMatrixB] idx).submatrix
      finTwoBlockEquiv finTwoBlockEquiv) =
      ![Matrix.signBlockDiag 1 1 0, hermitianBlockDiag ![2] ![-1] Fin.elim0] := by
  ext idx u v; fin_cases idx
  · exact congrFun (congrFun bebiano_submatrix_eq.1 u) v
  · exact congrFun (congrFun bebiano_submatrix_eq.2 u) v

/-- `bebianoMatrixA` and `bebianoMatrixB` have no common nonzero isotropic vector. -/
theorem not_hasCommonIsotropicVec_bebiano :
    ¬ HasCommonIsotropicVec ![bebianoMatrixA, bebianoMatrixB] := by
  rw [← hasCommonIsotropicVec_submatrix_equiv_iff _ finTwoBlockEquiv, bebiano_submatrix_pair_eq,
    hasCommonIsotropicVec_pair_iff]
  rintro ⟨v, hv, hA, hB⟩
  rw [inner_signBlockDiag, Complex.ofReal_eq_zero, sub_eq_zero] at hA
  rw [inner_hermitianBlockDiag, Complex.ofReal_eq_zero] at hB
  have hv_sq := EuclideanSpace.norm_sq_eq v
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hv_sq
  simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, Matrix.cons_val_zero,
    add_zero] at hA hB hv_sq
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]

/-- For `A = diag(1, -1)` and `B = diag(2, -1)`, `W(A z - B) = ℝ \ (1, 2)`. -/
theorem pencilNumericalRange_bebiano_eq :
    pencilNumericalRange bebianoMatrixA (-bebianoMatrixB) =
      Complex.ofReal '' (Set.univ \ Set.Ioo 1 2) := by
  rw [← pencilNumericalRange_submatrix_equiv _ _ finTwoBlockEquiv]
  have hneg : (-bebianoMatrixB).submatrix finTwoBlockEquiv finTwoBlockEquiv =
      -hermitianBlockDiag ![2] ![-1] Fin.elim0 := by
    rw [← bebiano_submatrix_eq.2]; ext u v; simp
  have hiso : ¬ HasCommonIsotropicVec
      ![Matrix.signBlockDiag 1 1 0, hermitianBlockDiag ![2] ![-1] Fin.elim0] := by
    rw [← bebiano_submatrix_pair_eq, hasCommonIsotropicVec_submatrix_equiv_iff]
    exact not_hasCommonIsotropicVec_bebiano
  have hinf2 := (inf_eq_of_const (![2] : Fin 1 → ℝ) 2 fun i ↦ by fin_cases i; simp).1
  have hinf1 := (inf_eq_of_const (![-1] : Fin 1 → ℝ) (-1) fun i ↦ by fin_cases i; simp).1
  obtain ⟨_, hW⟩ := pencilNumericalRange_signBlockDiag_of_inf_add_pos hiso
    (by rw [hinf2, hinf1]; norm_num)
  rw [bebiano_submatrix_eq.1, hneg, hW, hinf2, hinf1, neg_neg]
end BebianoExample

end Papers.arxiv_2205_05051
