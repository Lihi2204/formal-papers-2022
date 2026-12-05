module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
O. G. Styrt, "Orthogonality graphs of matrices over commutative rings", arXiv:2208.03039
(2022-08-05), https://arxiv.org/abs/2208.03039. Original paper copyright (c) 2022 O. G. Styrt,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2208_03039.Defs

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Matrix Ideals, Orthogonality, and Zero-Divisor Equivalences

This module formalizes Section 3 (`Theorem \ref{ide}`, `Corollary \ref{orde}`, `Lemma \ref{eqi}`,
and its unlabelled corollary) of `main.tex` inside
`Papers.arxiv_2208_03039`:

- `Papers.arxiv_2208_03039.exists_notMem_matrix_of_det_mem`: for any square matrix `A` over a
  commutative ring `R` and proper ideal `I` of `R` containing `A.det`, there exists a matrix
  `B ∉ I.matrix` such that `A * B ∈ I.matrix` and `B * A ∈ I.matrix`.
- `Papers.arxiv_2208_03039.exists_orthogonal_in_smul_of_mem_detAnnihilator`: if `c ∈ I_A^*`,
  then there exists a nonzero matrix `B` in `c • M_n(R)` orthogonal to `A`.
- `Papers.arxiv_2208_03039.zeroDivisor_tfae`: five-way equivalence (`List.TFAE`) between
  `A.det ∈ Z_R`, `detAnnihilator A ≠ ⊥`, existence of a nonzero matrix orthogonal to `A`, `A`
  being a two-sided zero-divisor, and `A` being a zero-divisor.
- `Papers.arxiv_2208_03039.matrix_isTwoSidedZeroDivisor_iff_isZeroDivisor`,
  `Papers.arxiv_2208_03039.matrix_isLeftZeroDivisor_iff_isRightZeroDivisor`,
  `Papers.arxiv_2208_03039.mem_twoSidedZeroDivisors_iff_det_mem`,
  `Papers.arxiv_2208_03039.mem_nonZeroTwoSidedZeroDivisors_iff_det_mem`,
  `Papers.arxiv_2208_03039.mem_nonZeroTwoSidedZeroDivisors_iff_detAnnihilator_ne_bot`: every
  zero-divisor in `Matrix ι ι R` is two-sided, and characterization of `Z_S` and `Z_S^*` via
  determinants.

## Source correspondence

- `Theorem \ref{ide}` (`main.tex`, lines 725–760):
  `Papers.arxiv_2208_03039.exists_notMem_matrix_of_det_mem`.
- `Corollary \ref{orde}` (`main.tex`, lines 762–767):
  `Papers.arxiv_2208_03039.exists_orthogonal_in_smul_of_mem_detAnnihilator`.
- `Lemma \ref{eqi}` (`main.tex`, lines 769–784): `Papers.arxiv_2208_03039.zeroDivisor_tfae`.
- Unlabelled `Corollary` (`main.tex`, line 786):
  `Papers.arxiv_2208_03039.matrix_isTwoSidedZeroDivisor_iff_isZeroDivisor`,
  `Papers.arxiv_2208_03039.matrix_isLeftZeroDivisor_iff_isRightZeroDivisor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_03039

open scoped Matrix

section TheoremIde

private lemma extend_inj_fin_to_equiv {ι : Type*} [Fintype ι]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (f : Fin k → ι) (hf : Function.Injective f) :
    ∃ σ : Fin (Fintype.card ι) ≃ ι, ∀ i : Fin k, σ (Fin.castLE hk i) = f i := by
  classical
  let s : Finset (Fin (Fintype.card ι)) := Finset.univ.image (Fin.castLE hk)
  let t : Finset ι := Finset.univ.image f
  have hs : s.card = k := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]
  have ht : t.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hcard : (sᶜ : Finset (Fin (Fintype.card ι))).card = (tᶜ : Finset ι).card := by
    rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, hs, ht]
  let g : (sᶜ : Finset (Fin (Fintype.card ι))) ≃ (tᶜ : Finset ι) := Finset.equivOfCardEq hcard
  have hmem_s : ∀ x : Fin (Fintype.card ι), ¬ x.1 < k → x ∈ sᶜ := by
    intro x hx
    rw [Finset.mem_compl, Finset.mem_image]
    rintro ⟨i, _, hi⟩
    apply hx
    have hlt := i.isLt
    rw [← hi]
    exact hlt
  let toFun : Fin (Fintype.card ι) → ι :=
    fun x ↦ if hx : x.1 < k then f ⟨x.1, hx⟩ else (g ⟨x, hmem_s x hx⟩).1
  have hinj : Function.Injective toFun := by
    intro x y hxy
    by_cases hx : x.1 < k <;> by_cases hy : y.1 < k
    · simp only [toFun, hx, hy, ↓reduceDIte] at hxy
      exact Fin.ext (Fin.mk.inj (hf hxy))
    · simp only [toFun, hx, hy, ↓reduceDIte] at hxy
      exfalso
      have hmem_t : f ⟨x.1, hx⟩ ∈ t := Finset.mem_image_of_mem f (Finset.mem_univ _)
      have hnot_t : (g ⟨y, hmem_s y hy⟩).1 ∉ t :=
        Finset.mem_compl.mp (g ⟨y, hmem_s y hy⟩).2
      exact hnot_t (hxy ▸ hmem_t)
    · simp only [toFun, hx, hy, ↓reduceDIte] at hxy
      exfalso
      have hmem_t : f ⟨y.1, hy⟩ ∈ t := Finset.mem_image_of_mem f (Finset.mem_univ _)
      have hnot_t : (g ⟨x, hmem_s x hx⟩).1 ∉ t :=
        Finset.mem_compl.mp (g ⟨x, hmem_s x hx⟩).2
      exact hnot_t (hxy.symm ▸ hmem_t)
    · simp only [toFun, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (g.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr
    ⟨hinj, Fintype.card_fin _⟩), fun i ↦ ?_⟩
  change toFun (Fin.castLE hk i) = f i
  simp only [toFun, Fin.val_castLE, i.isLt, ↓reduceDIte]

private lemma injective_row_col_of_det_notMem {R ι : Type*} [CommRing R] {k : ℕ}
    {A : Matrix ι ι R} {I : Ideal R} {P' P'' : Fin k → ι}
    (hdet : (A.submatrix P' P'').det ∉ I) :
    Function.Injective P' ∧ Function.Injective P'' := by
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · by_contra hne
    apply hdet
    rw [Matrix.det_zero_of_row_eq hne (funext fun c ↦ by simp [hij])]
    exact I.zero_mem
  · by_contra hne
    apply hdet
    rw [Matrix.det_zero_of_column_eq hne (fun r ↦ by simp [hij])]
    exact I.zero_mem

private lemma card_lt_of_det_notMem {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {k : ℕ} {A : Matrix ι ι R} {I : Ideal R} (hdet_mem : A.det ∈ I) {P' P'' : Fin k → ι}
    (hdet : (A.submatrix P' P'').det ∉ I) :
    k < Fintype.card ι := by
  obtain ⟨hP', hP''⟩ := injective_row_col_of_det_notMem hdet
  have hle : k ≤ Fintype.card ι := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective P' hP'
  refine lt_of_le_of_ne hle fun hcard ↦ hdet ?_
  have hb₁ : Function.Bijective P' :=
    (Fintype.bijective_iff_injective_and_card P').mpr ⟨hP', by simpa using hcard⟩
  have hb₂ : Function.Bijective P'' :=
    (Fintype.bijective_iff_injective_and_card P'').mpr ⟨hP'', by simpa using hcard⟩
  let e₁ : Fin k ≃ ι := Equiv.ofBijective P' hb₁
  let e₂ : Fin k ≃ ι := Equiv.ofBijective P'' hb₂
  let σ : Equiv.Perm (Fin k) := e₂.trans e₁.symm
  have hsub : A.submatrix P' P'' = (A.submatrix e₁ e₁).submatrix id σ := by
    ext i j
    change A (P' i) (P'' j) = A (e₁ i) (e₁ (e₁.symm (e₂ j)))
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hsub, Matrix.det_permute', Matrix.det_submatrix_equiv_self e₁]
  exact I.mul_mem_left _ hdet_mem

private lemma adjugate_last_last_eq_det_castSucc {R : Type*} [CommRing R] {k : ℕ}
    (C : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    C.adjugate (Fin.last k) (Fin.last k) = (C.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ (Fin.last k)]
  rw [Finset.sum_eq_single (Fin.last k)]
  · have hsign : ((-1 : R) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ))) = 1 := by
      rw [← two_mul]
      simp
    have hsub : (C.updateRow (Fin.last k) (Pi.single (Fin.last k) 1)).submatrix
        (Fin.last k).succAbove (Fin.last k).succAbove =
        C.submatrix Fin.castSucc Fin.castSucc := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply,
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last i),
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last j),
        Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne]
    rw [hsign, one_mul, Matrix.updateRow_self, Pi.single_eq_same, one_mul, hsub]
  · intro j _ hj
    rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
  · intro hj
    exact (hj (Finset.mem_univ _)).elim

private lemma exists_max_submatrix_det_notMem {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι R} {I : Ideal R} (hI : I ≠ ⊤) (hdet : A.det ∈ I) :
    ∃ k < Fintype.card ι, ∃ P' P'' : Fin k → ι,
      (A.submatrix P' P'').det ∉ I ∧
        ∀ Q' Q'' : Fin (k + 1) → ι, (A.submatrix Q' Q'').det ∈ I := by
  classical
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra h0
    have hcard0 : Fintype.card ι = 0 := Nat.eq_zero_of_not_pos h0
    have hdet1 : A.det = 1 := by
      let _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
      exact Matrix.det_isEmpty
    exact hI (I.eq_top_of_isUnit_mem (hdet1 ▸ hdet) isUnit_one)
  let T : Finset ℕ := (Finset.range (Fintype.card ι)).filter
    fun k ↦ ∃ P' P'' : Fin k → ι, (A.submatrix P' P'').det ∉ I
  have h0 : 0 ∈ T := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hcard_pos, Fin.elim0, Fin.elim0, ?_⟩
    rw [Matrix.det_isEmpty]
    exact fun h1 ↦ hI (I.eq_top_of_isUnit_mem h1 isUnit_one)
  let k := T.max' ⟨0, h0⟩
  have hk_mem : k ∈ T := Finset.max'_mem T ⟨0, h0⟩
  rw [Finset.mem_filter, Finset.mem_range] at hk_mem
  obtain ⟨hk_lt, P', P'', hP_notMem⟩ := hk_mem
  refine ⟨k, hk_lt, P', P'', hP_notMem, fun Q' Q'' ↦ ?_⟩
  by_contra hQ_notMem
  have hQ_lt : k + 1 < Fintype.card ι := card_lt_of_det_notMem hdet hQ_notMem
  have hk1_mem : k + 1 ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hQ_lt, Q', Q'', hQ_notMem⟩
  have hle := Finset.le_max' T (k + 1) hk1_mem
  omega

/-- For any square matrix `A : Matrix ι ι R` over a commutative ring `R` and any proper ideal `I`
of `R` containing `A.det`, there exists a matrix `B ∉ I.matrix` such that `A * B ∈ I.matrix` and
`B * A ∈ I.matrix`. -/
theorem exists_notMem_matrix_of_det_mem {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι R} {I : Ideal R} (hI : I ≠ ⊤) (hdet : A.det ∈ I) :
    ∃ B : Matrix ι ι R, B ∉ I.matrix ∧ A * B ∈ I.matrix ∧ B * A ∈ I.matrix := by
  classical
  obtain ⟨k, hk_lt, P', P'', hP_notMem, hmax⟩ := exists_max_submatrix_det_notMem hI hdet
  obtain ⟨hP'_inj, hP''_inj⟩ := injective_row_col_of_det_notMem hP_notMem
  obtain ⟨σ, hσ⟩ := extend_inj_fin_to_equiv hk_lt.le P' hP'_inj
  obtain ⟨τ, hτ⟩ := extend_inj_fin_to_equiv hk_lt.le P'' hP''_inj
  let N := Fintype.card ι
  let m := k + 1
  have hm : m ≤ N := hk_lt
  let A₀ : Matrix (Fin N) (Fin N) R := A.submatrix σ τ
  let C : Matrix (Fin m) (Fin m) R := A₀.submatrix (Fin.castLE hm) (Fin.castLE hm)
  let B₀ : Matrix (Fin N) (Fin N) R := Matrix.of fun i j ↦
    if hi : i.1 < m then if hj : j.1 < m then C.adjugate ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
  have hB₀_notMem : B₀ ∉ I.matrix := by
    intro hB₀_mem
    apply hP_notMem
    have hent : B₀ ⟨k, hk_lt⟩ ⟨k, hk_lt⟩ ∈ I := hB₀_mem ⟨k, hk_lt⟩ ⟨k, hk_lt⟩
    have hkm : k < m := Nat.lt_succ_self k
    have hB_eq : B₀ ⟨k, hk_lt⟩ ⟨k, hk_lt⟩ = C.adjugate (Fin.last k) (Fin.last k) := by
      simp only [B₀, Matrix.of_apply, hkm, ↓reduceDIte]
      rfl
    rw [hB_eq, adjugate_last_last_eq_det_castSucc] at hent
    have hsub : C.submatrix Fin.castSucc Fin.castSucc = A.submatrix P' P'' := by
      ext i j
      simp only [C, A₀, Matrix.submatrix_apply, Fin.castLE_castSucc]
      rw [hσ i, hτ j]
    rwa [hsub] at hent
  let castImg : Finset (Fin N) := Finset.univ.image (Fin.castLE hm)
  have hsum_cast : ∀ f : Fin N → R, (∀ r : Fin N, ¬ r.1 < m → f r = 0) →
      ∑ r : Fin N, f r = ∑ i : Fin m, f (Fin.castLE hm i) := by
    intro f hf
    rw [← Finset.sum_add_sum_compl castImg f]
    have hcompl : ∑ r ∈ castImgᶜ, f r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ hf r fun hrm ↦ ?_
      rw [Finset.mem_compl] at hr
      apply hr
      exact Finset.mem_image.mpr ⟨⟨r.1, hrm⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hcompl, add_zero, Finset.sum_image]
    intro a _ b _ hab
    exact Fin.castLE_injective hm hab
  have hAB₀ : A₀ * B₀ ∈ I.matrix := by
    intro p q
    rw [Matrix.mul_apply]
    by_cases hq : q.1 < m
    · let q' : Fin m := ⟨q.1, hq⟩
      have hzero : ∀ r : Fin N, ¬ r.1 < m → A₀ p r * B₀ r q = 0 := fun r hr ↦ by
        simp [B₀, hr]
      rw [hsum_cast _ hzero]
      have hsum_eq : ∑ i : Fin m, A₀ p (Fin.castLE hm i) * B₀ (Fin.castLE hm i) q =
          ∑ i : Fin m, A₀ p (Fin.castLE hm i) * C.adjugate i q' := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [B₀, Matrix.of_apply, Fin.val_castLE, i.isLt, hq, ↓reduceDIte]
        rfl
      rw [hsum_eq]
      let v : Fin m → R := fun i ↦ A₀ p (Fin.castLE hm i)
      have hvec : (∑ i : Fin m, v i * C.adjugate i q') = (Cᵀ.adjugate *ᵥ v) q' := by
        simp [Matrix.mulVec, dotProduct, ← Matrix.adjugate_transpose, mul_comm]
      have hcramer : (Cᵀ.adjugate *ᵥ v) q' = (C.updateRow q' v).det := by
        rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_transpose_apply]
      have hupd : C.updateRow q' v =
          A.submatrix (σ ∘ Function.update (Fin.castLE hm) q' p) (τ ∘ Fin.castLE hm) := by
        ext i j
        by_cases hi : i = q'
        · subst hi
          simp [C, A₀, v]
        · simp [C, A₀, Matrix.updateRow_ne hi, Function.update_of_ne hi]
      rw [show (∑ i : Fin m, A₀ p (Fin.castLE hm i) * C.adjugate i q') = (Cᵀ.adjugate *ᵥ v) q'
        from hvec, hcramer, hupd]
      exact hmax _ _
    · refine Submodule.sum_mem I fun r _ ↦ ?_
      simp only [B₀, Matrix.of_apply, hq, ↓reduceDIte]
      split_ifs <;> simp [I.zero_mem]
  have hBA₀ : B₀ * A₀ ∈ I.matrix := by
    intro p q
    rw [Matrix.mul_apply]
    by_cases hp : p.1 < m
    · let p' : Fin m := ⟨p.1, hp⟩
      have hzero : ∀ r : Fin N, ¬ r.1 < m → B₀ p r * A₀ r q = 0 := fun r hr ↦ by
        simp [B₀, hr]
      rw [hsum_cast _ hzero]
      have hsum_eq : ∑ j : Fin m, B₀ p (Fin.castLE hm j) * A₀ (Fin.castLE hm j) q =
          ∑ j : Fin m, C.adjugate p' j * A₀ (Fin.castLE hm j) q := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [B₀, Matrix.of_apply, Fin.val_castLE, hp, j.isLt, ↓reduceDIte]
        rfl
      rw [hsum_eq]
      let w : Fin m → R := fun j ↦ A₀ (Fin.castLE hm j) q
      have hvec : (∑ j : Fin m, C.adjugate p' j * w j) = (C.adjugate *ᵥ w) p' := by
        simp [Matrix.mulVec, dotProduct]
      have hcramer : (C.adjugate *ᵥ w) p' = (C.updateCol p' w).det := by
        rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
      have hupd : C.updateCol p' w =
          A.submatrix (σ ∘ Fin.castLE hm) (τ ∘ Function.update (Fin.castLE hm) p' q) := by
        ext i j
        by_cases hj : j = p'
        · subst hj
          simp [C, A₀, w]
        · simp [C, A₀, Matrix.updateCol_ne hj, Function.update_of_ne hj]
      rw [show (∑ j : Fin m, C.adjugate p' j * A₀ (Fin.castLE hm j) q) = (C.adjugate *ᵥ w) p'
        from hvec, hcramer, hupd]
      exact hmax _ _
    · refine Submodule.sum_mem I fun r _ ↦ ?_
      simp only [B₀, Matrix.of_apply, hp, ↓reduceDIte, zero_mul, I.zero_mem]
  let B : Matrix ι ι R := B₀.submatrix τ.symm σ.symm
  refine ⟨B, ?_, ?_, ?_⟩
  · intro hB
    apply hB₀_notMem
    have hB_eq : B₀ = B.submatrix τ σ := by
      ext i j
      simp [B]
    rw [hB_eq]
    exact Matrix.submatrix_mem_matrix hB
  · have hAB_sub : (A * B).submatrix σ σ = A₀ * B₀ := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, A₀, B]
      rw [← τ.sum_comp]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp
    exact (Matrix.submatrix_mem_matrix_iff σ.surjective σ.surjective).mp (hAB_sub ▸ hAB₀)
  · have hBA_sub : (B * A).submatrix τ τ = B₀ * A₀ := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, A₀, B]
      rw [← σ.sum_comp]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp
    exact (Matrix.submatrix_mem_matrix_iff τ.surjective τ.surjective).mp (hBA_sub ▸ hBA₀)

end TheoremIde

section CorollaryOrdeAndLemmaEqi

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- If `A : Matrix ι ι R` and `c ∈ (I_A)^*`, then in the subset `(cS)^* ⊆ S`, there exists a
matrix orthogonal to `A`. -/
theorem exists_orthogonal_in_smul_of_mem_detAnnihilator {A : Matrix ι ι R} {c : R}
    (hc0 : c ≠ 0) (hc : c ∈ detAnnihilator A) :
    ∃ B : Matrix ι ι R, (∃ M : Matrix ι ι R, B = c • M) ∧ B ≠ 0 ∧ IsOrthogonal A B := by
  let I : Ideal R := annihilatorIdeal c
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    rw [mem_annihilatorIdeal_iff, mul_one] at h1
    exact hc0 h1
  have hdet : A.det ∈ I := by
    rw [mem_annihilatorIdeal_iff, mul_comm]
    exact mem_detAnnihilator_iff.mp hc
  obtain ⟨M, hM_notMem, hAM, hMA⟩ := exists_notMem_matrix_of_det_mem hI hdet
  refine ⟨c • M, ⟨M, rfl⟩, ?_, ?_⟩
  · intro hcM
    apply hM_notMem
    intro i j
    change M i j ∈ I
    rw [mem_annihilatorIdeal_iff]
    have hij := congrFun (congrFun hcM i) j
    simpa [Matrix.smul_apply, smul_eq_mul] using hij
  · rw [isOrthogonal_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      have hij : (A * M) i j ∈ I := hAM i j
      rw [mem_annihilatorIdeal_iff] at hij
      simpa [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] using hij
    · ext i j
      have hij : (M * A) i j ∈ I := hMA i j
      rw [mem_annihilatorIdeal_iff] at hij
      simpa [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] using hij

/-- For any square matrix `A : Matrix ι ι R` over a commutative ring `R`, the following five
conditions are equivalent:
1. `A.det ∈ Z_R`;
2. `I_A ≠ 0`;
3. there exists a nonzero matrix in `Matrix ι ι R` orthogonal to `A`;
4. `A` is a two-sided zero-divisor;
5. `A` is a zero-divisor. -/
theorem zeroDivisor_tfae (A : Matrix ι ι R) :
    List.TFAE
      [ A.det ∈ twoSidedZeroDivisors R,
        detAnnihilator A ≠ ⊥,
        ∃ B : Matrix ι ι R, B ≠ 0 ∧ IsOrthogonal A B,
        IsTwoSidedZeroDivisor A,
        IsZeroDivisor A ] := by
  tfae_have 1 ↔ 2 := by
    rw [detAnnihilator_def]
    exact mem_twoSidedZeroDivisors_iff_annihilatorIdeal_ne_bot
  tfae_have 2 → 3 := by
    intro hne
    rw [Submodule.ne_bot_iff] at hne
    obtain ⟨c, hc, hc0⟩ := hne
    obtain ⟨B, -, hB0, hAB⟩ := exists_orthogonal_in_smul_of_mem_detAnnihilator hc0 hc
    exact ⟨B, hB0, hAB⟩
  tfae_have 3 → 4 := by
    rintro ⟨B, hB0, hAB⟩
    rw [isOrthogonal_iff] at hAB
    rw [isTwoSidedZeroDivisor_iff, isLeftZeroDivisor_iff, isRightZeroDivisor_iff]
    exact ⟨⟨B, hB0, hAB.1⟩, ⟨B, hB0, hAB.2⟩⟩
  tfae_have 4 → 5 := fun h ↦ h.isZeroDivisor
  tfae_have 5 → 1 := by
    intro hzd
    rw [mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor,
      isLeftZeroDivisor_iff]
    rw [isZeroDivisor_iff, isLeftZeroDivisor_iff, isRightZeroDivisor_iff] at hzd
    rcases hzd with ⟨B, hB0, hAB⟩ | ⟨B, hB0, hBA⟩
    · have hdetB : A.det • B = 0 := by
        calc
          A.det • B = (A.det • (1 : Matrix ι ι R)) * B := by simp
          _ = (A.adjugate * A) * B := by rw [Matrix.adjugate_mul]
          _ = A.adjugate * (A * B) := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [hAB, Matrix.mul_zero]
      have hex : ∃ i j : ι, B i j ≠ 0 := by
        by_contra! hall
        exact hB0 (Matrix.ext hall)
      obtain ⟨i, j, hij⟩ := hex
      refine ⟨B i j, hij, ?_⟩
      have he := congrFun (congrFun hdetB i) j
      simpa [Matrix.smul_apply, smul_eq_mul] using he
    · have hdetB : A.det • B = 0 := by
        calc
          A.det • B = B * (A.det • (1 : Matrix ι ι R)) := by simp
          _ = B * (A * A.adjugate) := by rw [Matrix.mul_adjugate]
          _ = (B * A) * A.adjugate := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [hBA, Matrix.zero_mul]
      have hex : ∃ i j : ι, B i j ≠ 0 := by
        by_contra! hall
        exact hB0 (Matrix.ext hall)
      obtain ⟨i, j, hij⟩ := hex
      refine ⟨B i j, hij, ?_⟩
      have he := congrFun (congrFun hdetB i) j
      simpa [Matrix.smul_apply, smul_eq_mul] using he
  tfae_finish

/-- Every zero-divisor in `Matrix ι ι R` is a two-sided zero-divisor. -/
theorem matrix_isTwoSidedZeroDivisor_iff_isZeroDivisor (A : Matrix ι ι R) :
    IsTwoSidedZeroDivisor A ↔ IsZeroDivisor A :=
  (zeroDivisor_tfae A).out 4 5

/-- Left and right zero-divisors coincide in `Matrix ι ι R`. -/
theorem matrix_isLeftZeroDivisor_iff_isRightZeroDivisor (A : Matrix ι ι R) :
    IsLeftZeroDivisor A ↔ IsRightZeroDivisor A := by
  have h := matrix_isTwoSidedZeroDivisor_iff_isZeroDivisor A
  rw [isTwoSidedZeroDivisor_iff, isZeroDivisor_iff] at h
  exact ⟨fun hl ↦ (h.mpr (Or.inl hl)).2, fun hr ↦ (h.mpr (Or.inr hr)).1⟩

/-- Membership characterization of `Z_S` (`twoSidedZeroDivisors (Matrix ι ι R)`). -/
@[grind =]
theorem mem_twoSidedZeroDivisors_iff_det_mem {A : Matrix ι ι R} :
    A ∈ twoSidedZeroDivisors (Matrix ι ι R) ↔ A.det ∈ twoSidedZeroDivisors R := by
  rw [mem_twoSidedZeroDivisors_iff]
  exact ((zeroDivisor_tfae A).out 1 4).symm

/-- Membership characterization of `Z_S^*` (`nonZeroTwoSidedZeroDivisors (Matrix ι ι R)`). -/
@[grind =]
theorem mem_nonZeroTwoSidedZeroDivisors_iff_det_mem {A : Matrix ι ι R} :
    A ∈ nonZeroTwoSidedZeroDivisors (Matrix ι ι R) ↔
      A ≠ 0 ∧ A.det ∈ twoSidedZeroDivisors R := by
  rw [mem_nonZeroTwoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff]
  have heq : IsTwoSidedZeroDivisor A ↔ A.det ∈ twoSidedZeroDivisors R :=
    ((zeroDivisor_tfae A).out 1 4).symm
  rw [← isTwoSidedZeroDivisor_iff, heq]

/-- A matrix `A` lies in `Z_S^*` iff `A ≠ 0` and `I_A ≠ ⊥`. -/
theorem mem_nonZeroTwoSidedZeroDivisors_iff_detAnnihilator_ne_bot {A : Matrix ι ι R} :
    A ∈ nonZeroTwoSidedZeroDivisors (Matrix ι ι R) ↔ A ≠ 0 ∧ detAnnihilator A ≠ ⊥ := by
  rw [mem_nonZeroTwoSidedZeroDivisors_iff_det_mem,
    mem_twoSidedZeroDivisors_iff_annihilatorIdeal_ne_bot, detAnnihilator_def]

end CorollaryOrdeAndLemmaEqi

end Papers.arxiv_2208_03039
