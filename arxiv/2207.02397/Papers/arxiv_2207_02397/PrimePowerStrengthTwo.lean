module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahim Rahim, Nicholas J. Cavenagh,
   "Row-column factorial designs with strength at least 2", arXiv:2207.02397,
   https://arxiv.org/abs/2207.02397, DOI: https://doi.org/10.1016/j.laa.2023.02.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02397.Closure
public import Papers.arxiv_2207_02397.Abelian
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Prime-Power Strength-2 Designs `I_k(q^M, q^N, q, 2)` and Composite Extensions

Formalization of Section 4 of Fahim Rahim and Nicholas J. Cavenagh, *Row-column factorial
designs with strength at least $2$* (`arXiv:2207.02397`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_02397.exists_tIndependent_two_block_matrices_of_field`,
  `Papers.arxiv_2207_02397.exists_tIndependent_two_block_matrices`: Lemma 11 (`lines 628–734`).
- `Papers.arxiv_2207_02397.not_existsRCFD_three_four_four_mul_odd`,
  `Papers.arxiv_2207_02397.not_existsRCFD_three_four_mul_odd_four`: Lemma 12 (`lines 737–782`).
- `Papers.arxiv_2207_02397.existsAbelianRCFD_pow_two`,
  `Papers.arxiv_2207_02397.existsRCFD_pow_two_iff`,
  `Papers.arxiv_2207_02397.erratum_biggerthanelvis_counterexample`: Theorem 5
  (, `lines 609–614`) and Erratum 6 counterexample.
- `Papers.arxiv_2207_02397.existsRCFD_prod_primePow_two`,
  `Papers.arxiv_2207_02397.erratum_cor3_counterexample`: Corollary 3 (`lines 618–622`) +
  Erratum 7.

## Formalization Notes

- Theorem 5 (, `lines 611–612`) excludes `(k, M, q) = (3, 2, 2)` instead
  of `(k, M, N, q) = (3, 2, 2, 2)`; refuted at `(3, 2, 3, 2)`
  (`erratum_biggerthanelvis_counterexample`).
- Corollary 3 (`lines 618–622`) writes `q₁ ≠ 4` instead of excluding `(3, 2, 2, 2)`
  (`erratum_cor3_counterexample`), and denominator `q - 1` instead of `q₁ - 1`.
- Lemma 11 (`lines 720–734`) omits `M = 2` in Case IV (`q = 2^l ≥ 4`), proved explicitly below.
-/

public section

namespace Papers.arxiv_2207_02397

open OrthogonalArray Matrix RowColFactorialDesign

/-! ### Helper algebra for the block matrix `L` and `2`-independence checks -/

section BlockMatrixHelpers

private lemma isTIndependent_two_of_ne_zero {F I C : Type*} [DivisionRing F] [Fintype C]
    (hC : 2 ≤ Fintype.card C) {v : C → I → F} (hv0 : ∀ c : C, v c ≠ 0)
    (hnp : ∀ c₁ c₂ : C, c₁ ≠ c₂ → ∀ a : F, a • v c₁ ≠ v c₂) : IsTIndependent F 2 v :=
  isTIndependent_two_iff.mpr ⟨hC, hv0, fun c₁ c₂ hne ⟨a, ha⟩ ↦ hnp c₁ c₂ hne a ha⟩

private lemma not_parallel_zero {F I : Type*} [DivisionRing F] {u v : I → F}
    (i : I) (hiu : u i = 0) (hiv : v i ≠ 0) (a : F) (ha : a • u = v) : False :=
  hiv (by simpa [hiu] using (congrFun ha i).symm)

private lemma not_parallel_ratio {F I : Type*} [DivisionRing F] {u v : I → F}
    (i j : I) (hui : u i = 1) (huj : u j = 1) (hv : v i ≠ v j) (a : F) (ha : a • u = v) :
    False := by
  have hi := congrFun ha i; have hj := congrFun ha j
  simp only [Pi.smul_apply, smul_eq_mul, hui, huj, mul_one] at hi hj; exact hv (hi.symm.trans hj)

private lemma not_parallel_fin2 {F : Type*} [Field F] {u v : Fin 2 → F}
    (hdiff : v 0 * u 1 ≠ u 0 * v 1) (a : F) (ha : a • u = v) : False := by
  have h0 := congrFun ha 0; have h1 := congrFun ha 1
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1; apply hdiff
  calc v 0 * u 1 = (a * u 0) * u 1 := by rw [← h0]
    _ = u 0 * (a * u 1) := by ring
    _ = u 0 * v 1 := by rw [h1]

private lemma isTIndependent_two_fromRows_one {F : Type*} [DivisionRing F] {M : ℕ}
    (hM : 1 ≤ M) {V : Matrix (Fin M) (Fin M) F}
    (hwt : ∀ i : Fin M, ∃ j₁ j₂ : Fin M, j₁ ≠ j₂ ∧ V i j₁ ≠ 0 ∧ V i j₂ ≠ 0)
    (hnp : ∀ i₁ i₂ : Fin M, i₁ ≠ i₂ → ∀ a : F, a • V.row i₁ ≠ V.row i₂) :
    IsTIndependent F 2 (Matrix.fromRows (1 : Matrix (Fin M) (Fin M) F) V).row := by
  have h1V : ∀ i₁ i₂ : Fin M, ∀ a : F,
      a • (1 : Matrix (Fin M) (Fin M) F).row i₁ ≠ V.row i₂ := fun i₁ i₂ a ha ↦ by
    obtain ⟨j₁, j₂, hne, hv1, hv2⟩ := hwt i₂
    by_cases h1 : i₁ = j₁
    · exact hv2 (by simpa [show i₁ ≠ j₂ from fun h' ↦ hne (h1.symm.trans h')] using
        (congrFun ha j₂).symm)
    · exact hv1 (by simpa [h1] using (congrFun ha j₁).symm)
  have h01 : ∀ i : Fin M, (1 : Matrix (Fin M) (Fin M) F).row i ≠ 0 := fun i hi ↦ by
    have h := congrFun hi i; simp at h
  have h0V : ∀ i : Fin M, V.row i ≠ 0 := fun i hi ↦ by
    obtain ⟨j₁, _, _, hv1, _⟩ := hwt i
    exact hv1 (by simpa only [Matrix.row_apply, Pi.zero_apply] using congrFun hi j₁)
  refine isTIndependent_two_of_ne_zero (by simp; omega)
    (fun r ↦ by rcases r with i | i; exacts [h01 i, h0V i]) (fun r₁ r₂ hne a ↦ ?_)
  rcases r₁ with i₁ | i₁ <;> rcases r₂ with i₂ | i₂
  · intro ha; exact absurd (congrFun ha i₂)
      (by simp [show i₁ ≠ i₂ from fun h' ↦ hne (congrArg Sum.inl h')])
  · exact h1V i₁ i₂ a
  · intro ha; change a • V.row i₁ = (1 : Matrix (Fin M) (Fin M) F).row i₂ at ha
    rcases eq_or_ne a 0 with rfl | ha0
    · simp only [zero_smul] at ha; exact h01 i₂ ha.symm
    · exact h1V i₂ i₁ a⁻¹ (by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul])
  · exact hnp i₁ i₂ (fun h ↦ hne (congrArg Sum.inr h)) a

private lemma linearIndependent_blockL {F : Type*} [Field F] {M N : ℕ}
    (C : Matrix (Fin M) (Fin M) F) (S : Matrix (Fin (N - M)) (Fin M) F) :
    let A : Matrix ((Fin M ⊕ Fin M) ⊕ Fin (N - M)) (Fin M) F :=
      Matrix.fromRows (Matrix.fromRows 1 (C - 1)) S
    let B : Matrix ((Fin M ⊕ Fin M) ⊕ Fin (N - M)) (Fin M ⊕ Fin (N - M)) F :=
      Matrix.fromRows (Matrix.fromBlocks 1 0 C 0) (Matrix.fromCols 0 1)
    LinearIndependent F (Matrix.fromCols A B).row := by
  intro A B; rw [← Matrix.vecMul_injective_iff]; intro x y hxy; rw [← sub_eq_zero]; set z := x - y
  have hdiff : z ᵥ* Matrix.fromCols A B = 0 := by
    change x ᵥ* Matrix.fromCols A B = y ᵥ* Matrix.fromCols A B at hxy
    rw [Matrix.sub_vecMul, hxy, sub_self]
  have hz₃ : ∀ j : Fin (N - M), z (Sum.inr j) = 0 := fun j ↦ by
    simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, B, Matrix.one_apply] using
      congrFun hdiff (Sum.inr (Sum.inr j))
  have hs1 : ∀ (v : Fin M → F) (i : Fin M),
      (∑ r : Fin M, v r * (1 : Matrix (Fin M) (Fin M) F) r i) = v i := fun v i ↦ by
    simp [Matrix.one_apply]
  have hcol1 : ∀ i : Fin M, z (Sum.inl (Sum.inl i)) +
      ∑ r : Fin M, z (Sum.inl (Sum.inr r)) *
        (C r i - (1 : Matrix (Fin M) (Fin M) F) r i) = 0 := fun i ↦ by
    have hi := congrFun hdiff (Sum.inl i)
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, B, Matrix.fromCols_apply_inl,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.sub_apply, Pi.zero_apply] at hi
    have hs0 : ∑ j : Fin (N - M), z (Sum.inr j) * S j i = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hz₃ j, zero_mul]
    rwa [hs0, add_zero, hs1] at hi
  have hcol2 : ∀ i : Fin M,
      z (Sum.inl (Sum.inl i)) + ∑ r : Fin M, z (Sum.inl (Sum.inr r)) * C r i = 0 := fun i ↦ by
    have hi := congrFun hdiff (Sum.inr (Sum.inl i))
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, B, Matrix.fromCols_apply_inr,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, Matrix.fromCols_apply_inl, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, Pi.zero_apply] at hi
    rwa [hs1] at hi
  have hz₂ : ∀ i : Fin M, z (Sum.inl (Sum.inr i)) = 0 := fun i ↦ by
    have hsub := congrArg₂ (· - ·) (hcol2 i) (hcol1 i)
    simp only [sub_self, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub,
      sub_sub_cancel, hs1] at hsub; exact hsub
  have hz₁ : ∀ i : Fin M, z (Sum.inl (Sum.inl i)) = 0 := fun i ↦ by
    have hi := hcol2 i
    rwa [Finset.sum_eq_zero (fun r _ ↦ by rw [hz₂ r, zero_mul]), add_zero] at hi
  ext ((i | i) | j); exacts [hz₁ i, hz₂ i, hz₃ j]

private lemma isTIndependent_two_blockB {F : Type*} [DivisionRing F] {M N : ℕ} (hM : 1 ≤ M)
    (C : Matrix (Fin M) (Fin M) F)
    (hC : IsTIndependent F 2 (Matrix.fromRows (1 : Matrix (Fin M) (Fin M) F) C).row) :
    let B : Matrix ((Fin M ⊕ Fin M) ⊕ Fin (N - M)) (Fin M ⊕ Fin (N - M)) F :=
      Matrix.fromRows (Matrix.fromBlocks 1 0 C 0) (Matrix.fromCols 0 1)
    IsTIndependent F 2 B.row := by
  intro B; have hC0 := (isTIndependent_two_iff.mp hC).2.1
  have hCnp := (isTIndependent_two_iff.mp hC).2.2
  refine isTIndependent_two_of_ne_zero (by simp; omega) (fun r ↦ ?_) (fun r₁ r₂ hne a ↦ ?_)
  · rcases r with (i | i) | j
    · exact fun h0 ↦ hC0 (Sum.inl i) (by ext c; simpa [B] using congrFun h0 (Sum.inl c))
    · exact fun h0 ↦ hC0 (Sum.inr i) (by ext c; simpa [B] using congrFun h0 (Sum.inl c))
    · exact fun h0 ↦ by have h := congrFun h0 (Sum.inr j); simp [B] at h
  · rcases r₁ with x₁ | j₁ <;> rcases r₂ with x₂ | j₂
    · intro ha; apply hCnp x₁ x₂ (fun h ↦ hne (congrArg Sum.inl h)); refine ⟨a, ?_⟩; ext c
      have hc := congrFun ha (Sum.inl c)
      rcases x₁ with i₁ | i₁ <;> rcases x₂ with i₂ | i₂ <;> simpa [B] using hc
    · refine not_parallel_zero (Sum.inr j₂) ?_ (by simp [B]) a
      rcases x₁ with i₁ | i₁ <;> simp [B]
    · intro ha; rcases x₂ with i₂ | i₂
      · have hi := congrFun ha (Sum.inl i₂); simp [B] at hi
      · obtain ⟨c, hc⟩ : ∃ c : Fin M, C i₂ c ≠ 0 := by
          by_contra hall; push Not at hall; exact hC0 (Sum.inr i₂) (by ext c; simpa using hall c)
        have h := congrFun ha (Sum.inl c); simp [B] at h; exact hc h.symm
    · exact not_parallel_zero (Sum.inr j₂)
        (by simp [B, show j₁ ≠ j₂ from fun h ↦ hne (congrArg Sum.inr h)]) (by simp [B]) a

private lemma linearIndependent_submatrix_equiv {F R₀ R₁ C₀ C₁ : Type*} [Field F]
    {M : Matrix R₀ C₀ F} (hM : LinearIndependent F M.row) (σR : R₁ ≃ R₀) (σC : C₁ ≃ C₀) :
    LinearIndependent F (M.submatrix σR σC).row := by
  let ψ : (C₀ → F) ≃ₗ[F] (C₁ → F) := LinearEquiv.funCongrLeft F F σC
  rw [show (M.submatrix σR σC).row = ⇑ψ ∘ M.row ∘ σR from rfl]
  exact (hM.comp σR σR.injective).map' ψ.toLinearMap ψ.ker

private lemma exists_block_matrices_of_C {F : Type*} [Field F] [Fintype F] {M N : ℕ}
    (hM : 1 ≤ M) (hMN : M ≤ N) (hbound : M + N ≤ (Fintype.card F ^ M - 1) / (Fintype.card F - 1))
    (C : Matrix (Fin M) (Fin M) F)
    (hB_top : IsTIndependent F 2 (Matrix.fromRows (1 : Matrix (Fin M) (Fin M) F) C).row)
    (hA_top : IsTIndependent F 2 (Matrix.fromRows (1 : Matrix (Fin M) (Fin M) F) (C - 1)).row) :
    ∃ (A : Matrix (Fin (M + N)) (Fin M) F) (B : Matrix (Fin (M + N)) (Fin N) F),
      LinearIndependent F (Matrix.fromCols A B).row ∧
        IsTIndependent F 2 A.row ∧ IsTIndependent F 2 B.row := by
  let σ₂ : Fin M ⊕ Fin M ≃ Fin (2 * M) :=
    finSumFinEquiv.trans (Fin.castOrderIso (by omega : M + M = 2 * M)).toEquiv
  let σ₃ : (Fin M ⊕ Fin M) ⊕ Fin (N - M) ≃ Fin (M + N) := (σ₂.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (Fin.castOrderIso (by omega : 2 * M + (N - M) = M + N)).toEquiv)
  let σC : Fin M ⊕ Fin (N - M) ≃ Fin N :=
    finSumFinEquiv.trans (Fin.castOrderIso (by omega : M + (N - M) = N)).toEquiv
  obtain ⟨W, hW_ext, hW⟩ :=
    (hA_top.comp_equiv σ₂.symm).exists_extension_two (by omega : 2 * M ≤ M + N) hbound
  let S : Matrix (Fin (N - M)) (Fin M) F := Matrix.of fun j c ↦ W (σ₃ (Sum.inr j)) c
  let A0 := Matrix.fromRows (Matrix.fromRows (1 : Matrix (Fin M) (Fin M) F) (C - 1)) S
  let B0 : Matrix ((Fin M ⊕ Fin M) ⊕ Fin (N - M)) (Fin M ⊕ Fin (N - M)) F :=
    Matrix.fromRows (Matrix.fromBlocks 1 0 C 0) (Matrix.fromCols 0 1)
  refine ⟨A0.submatrix σ₃.symm id, B0.submatrix σ₃.symm σC.symm, ?_, ?_, ?_⟩
  · have hcol : Matrix.fromCols (A0.submatrix σ₃.symm id) (B0.submatrix σ₃.symm σC.symm) =
        (Matrix.fromCols A0 B0).submatrix σ₃.symm (Equiv.sumCongr (Equiv.refl _) σC.symm) := by
      ext r (c | c) <;> rfl
    rw [hcol]; exact linearIndependent_submatrix_equiv (linearIndependent_blockL C S)
      σ₃.symm (Equiv.sumCongr (Equiv.refl _) σC.symm)
  · have hA_eq : (A0.submatrix σ₃.symm id).row = W := by
      ext r c; obtain ⟨y, rfl⟩ := σ₃.surjective r; rcases y with x | j
      · have hσ : σ₃ (Sum.inl x) = Fin.castLE (by omega : 2 * M ≤ M + N) (σ₂ x) :=
          Fin.ext (by simp [σ₃, finSumFinEquiv_apply_left])
        change A0 (σ₃.symm (σ₃ (Sum.inl x))) c = W (σ₃ (Sum.inl x)) c
        rw [σ₃.symm_apply_apply, hσ]; simpa [A0] using (congrFun (hW_ext (σ₂ x)) c).symm
      · change A0 (σ₃.symm (σ₃ (Sum.inr j))) c = W (σ₃ (Sum.inr j)) c
        rw [σ₃.symm_apply_apply]; rfl
    rw [hA_eq]; exact hW
  · let φ : (Fin M ⊕ Fin (N - M) → F) ≃ₗ[F] (Fin N → F) := LinearEquiv.funCongrLeft F F σC.symm
    rw [show (B0.submatrix σ₃.symm σC.symm).row = ⇑φ ∘ B0.row ∘ σ₃.symm from rfl]
    exact ((isTIndependent_two_blockB (N := N) hM C hB_top).comp_equiv σ₃.symm).map_linearEquiv φ

end BlockMatrixHelpers

/-! ### Case I (`M = 3, q = 2`) and Cases II–IV of Lemma 11 -/

section Lemma11Cases

private def caseIL7 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦ match i.val with
  | 0 => ![1, 0, 0, 0, 1, 1, 0] j | 1 => ![0, 1, 0, 1, 1, 0, 0] j
  | 2 => ![0, 0, 1, 1, 1, 1, 0] j | 3 => ![1, 1, 0, 1, 0, 0, 0] j
  | 4 => ![0, 1, 1, 0, 1, 0, 0] j | 5 => ![1, 0, 1, 0, 0, 1, 0] j
  | _ => ![1, 1, 1, 0, 0, 0, 1] j

private def caseIL7Inv : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦ match i.val with
  | 0 => ![1, 1, 1, 0, 1, 0, 0] j | 1 => ![1, 0, 0, 0, 1, 1, 0] j
  | 2 => ![0, 0, 1, 1, 1, 1, 0] j | 3 => ![0, 1, 1, 1, 0, 1, 0] j
  | 4 => ![1, 0, 1, 1, 1, 0, 0] j | 5 => ![1, 1, 0, 1, 0, 0, 0] j
  | _ => ![0, 1, 0, 1, 1, 0, 1] j

private lemma ringEquiv_zmod_two_of_card_eq_two {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) : Nonempty (ZMod 2 ≃+* F) := by
  classical
  have huniv : ({0, 1} : Finset F) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hcard])
  have h01 : ∀ x : F, x = 0 ∨ x = 1 := fun x ↦ by
    have hx : x ∈ ({0, 1} : Finset F) := by rw [huniv]; exact Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  have h2 : (1 : F) + 1 = 0 := (h01 (1 + 1)).resolve_right fun h ↦
    one_ne_zero (add_left_cancel (a := (1 : F)) (by simpa using h.symm))
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by revert a; decide
  refine ⟨{
    toFun := fun a ↦ if a = 0 then 0 else 1, invFun := fun x ↦ if x = 0 then 0 else 1
    left_inv := fun a ↦ by rcases hz a with rfl | rfl <;> dsimp only <;> simp
    right_inv := fun x ↦ by rcases h01 x with rfl | rfl <;> dsimp only <;> simp
    map_mul' := fun a b ↦ by rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> simp
    map_add' := fun a b ↦ by
      rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;>
        simp [show (1 : ZMod 2) + 1 = 0 by decide, h2] }⟩

private lemma two_ne_zero_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : (2 : F) ≠ 0 := fun h2 ↦ by
  have hord : addOrderOf (1 : F) = 2 := (addOrderOf_eq_iff (by decide)).mpr
    ⟨by simpa using h2, fun m hm0 hm ↦ by
      obtain rfl : m = 1 := by omega
      intro h; simp only [one_nsmul] at h; exact one_ne_zero h⟩
  exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (hord ▸ addOrderOf_dvd_card))) hodd

private lemma two_eq_zero_of_even_card {F : Type*} [Field F] [Fintype F]
    (heven : Even (Fintype.card F)) : (2 : F) = 0 := by
  classical
  by_contra h2
  have hne : (-1 : Fˣ) ≠ 1 := fun h ↦ h2 (by
    have hval : (-1 : F) = 1 := congrArg Units.val h
    calc (2 : F) = (-1) + 1 := by rw [← one_add_one_eq_two, hval]
      _ = 0 := neg_add_cancel 1)
  have hord : orderOf (-1 : Fˣ) = 2 := (orderOf_eq_iff (by decide)).mpr
    ⟨by ext; simp, fun m hm0 hm ↦ by
      obtain rfl : m = 1 := by omega
      intro h; exact hne (by simpa using h)⟩
  have hdvd : 2 ∣ Fintype.card Fˣ := hord ▸ orderOf_dvd_card
  rw [Fintype.card_units] at hdvd; obtain ⟨k, hk⟩ := heven
  have hpos := Fintype.card_pos (α := F); omega

private lemma exists_tIndependent_two_caseI {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) {N : ℕ} (hN3 : 3 ≤ N)
    (hbound : 3 + N ≤ (Fintype.card F ^ 3 - 1) / (Fintype.card F - 1)) :
    ∃ (A : Matrix (Fin (3 + N)) (Fin 3) F) (B : Matrix (Fin (3 + N)) (Fin N) F),
      LinearIndependent F (Matrix.fromCols A B).row ∧
        IsTIndependent F 2 A.row ∧ IsTIndependent F 2 B.row := by
  have hN4 : N ≤ 4 := by rw [hcard] at hbound; omega
  obtain ⟨φ⟩ := ringEquiv_zmod_two_of_card_eq_two hcard
  have hfinish : ∀ {N' : ℕ} (M Ninv : Matrix (Fin (3 + N')) (Fin (3 + N')) (ZMod 2))
      (A0 : Matrix (Fin (3 + N')) (Fin 3) (ZMod 2)) (B0 : Matrix (Fin (3 + N')) (Fin N') (ZMod 2))
      (e : Fin 3 ⊕ Fin N' ≃ Fin (3 + N')),
      (∀ i j, (M * Ninv) i j = if i = j then (1 : ZMod 2) else 0) →
      Matrix.fromCols A0 B0 = M.submatrix id e →
      IsTIndependent (ZMod 2) 2 A0.row → IsTIndependent (ZMod 2) 2 B0.row →
      ∃ (A : Matrix (Fin (3 + N')) (Fin 3) F) (B : Matrix (Fin (3 + N')) (Fin N') F),
        LinearIndependent F (Matrix.fromCols A B).row ∧
          IsTIndependent F 2 A.row ∧ IsTIndependent F 2 B.row :=
    fun {N'} M Ninv A0 B0 e hmul hfc hA0 hB0 ↦ by
      have hmul' : M * Ninv = 1 := Matrix.ext hmul
      have hlinM : LinearIndependent (ZMod 2) M.row := by
        rw [← Matrix.vecMul_injective_iff]; intro x y hxy
        have h' := congrArg (fun v ↦ v ᵥ* Ninv) hxy; dsimp only at h'
        rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hmul', Matrix.vecMul_one,
          Matrix.vecMul_one] at h'
      have hL0 := hfc ▸ linearIndependent_submatrix_equiv hlinM (Equiv.refl _) e
      have hmap_lin : LinearIndependent F ((Matrix.fromCols A0 B0).map φ).row := by
        rw [← Matrix.vecMul_injective_iff] at hL0 ⊢; intro x y hxy; ext r; apply φ.symm.injective
        exact congrFun (hL0 (by
          ext j; simpa [Matrix.vecMul, dotProduct, map_sum, map_mul] using
            congrArg φ.symm (congrFun hxy j))) r
      have hmap_ind : ∀ {c : ℕ} (X : Matrix (Fin (3 + N')) (Fin c) (ZMod 2)),
          IsTIndependent (ZMod 2) 2 X.row → IsTIndependent F 2 (X.map φ).row := fun X hX ↦ by
        obtain ⟨hk2, hX0, hXinj⟩ := isTIndependent_two_zmod_two_iff.mp hX
        refine isTIndependent_two_of_ne_zero hk2 (fun r h0 ↦ hX0 r (by
          ext j; exact φ.injective (by simpa [map_zero] using congrFun h0 j)))
          fun r₁ r₂ hne a ha ↦ ?_
        have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by revert z; decide
        rcases hz (φ.symm a) with h0 | h1
        · have ha0 : a = 0 := φ.symm.injective (by simpa using h0); subst ha0
          simp only [zero_smul] at ha
          exact hX0 r₂ (by
            ext j; exact φ.injective (by simpa [map_zero] using (congrFun ha j).symm))
        · have ha1 : a = 1 := φ.symm.injective (by simpa using h1); subst ha1
          exact hne (hXinj (by
            ext j; exact φ.injective (by simpa [one_smul] using congrFun ha j)))
      have hfcMap : Matrix.fromCols (A0.map φ) (B0.map φ) = (Matrix.fromCols A0 B0).map φ := by
        ext i (j | j) <;> rfl
      exact ⟨A0.map φ, B0.map φ, hfcMap ▸ hmap_lin, hmap_ind A0 hA0, hmap_ind B0 hB0⟩
  let A7 : Matrix (Fin 7) (Fin 3) (ZMod 2) := caseIL7.submatrix id (Fin.castAdd 4)
  let B7 : Matrix (Fin 7) (Fin 4) (ZMod 2) := caseIL7.submatrix id (fun j : Fin 4 ↦ Fin.natAdd 3 j)
  rcases eq_or_lt_of_le hN4 with rfl | hlt
  · exact hfinish caseIL7 caseIL7Inv A7 B7 finSumFinEquiv (by decide) (by ext i (j | j) <;> rfl)
      (isTIndependent_two_zmod_two_iff.mpr ⟨by decide, by decide, by decide⟩)
      (isTIndependent_two_zmod_two_iff.mpr ⟨by decide, by decide, by decide⟩)
  · obtain rfl : N = 3 := by omega
    let A6 := A7.submatrix Fin.castSucc id; let B6 := B7.submatrix Fin.castSucc Fin.castSucc
    have hfc : Matrix.fromCols A6 B6 =
        (caseIL7.submatrix Fin.castSucc Fin.castSucc).submatrix id finSumFinEquiv := by
      ext i (j | j)
      · rfl
      · exact congrArg (caseIL7 i.castSucc) (Fin.ext (by
          change 3 + j.val = (finSumFinEquiv (Sum.inr j)).val; simp [finSumFinEquiv, Nat.add_comm]))
    exact hfinish (caseIL7.submatrix Fin.castSucc Fin.castSucc)
      (caseIL7Inv.submatrix Fin.castSucc Fin.castSucc) A6 B6 finSumFinEquiv (by decide) hfc
      (isTIndependent_two_zmod_two_iff.mpr ⟨by decide, by decide, by decide⟩)
      (isTIndependent_two_zmod_two_iff.mpr ⟨by decide, by decide, by decide⟩)

private lemma exists_tIndependent_two_caseII {F : Type*} [Field F] [Fintype F]
    {M N : ℕ} (hM : 4 ≤ M) (hMN : M ≤ N)
    (hbound : M + N ≤ (Fintype.card F ^ M - 1) / (Fintype.card F - 1)) :
    ∃ (A : Matrix (Fin (M + N)) (Fin M) F) (B : Matrix (Fin (M + N)) (Fin N) F),
      LinearIndependent F (Matrix.fromCols A B).row ∧
        IsTIndependent F 2 A.row ∧ IsTIndependent F 2 B.row := by
  have : NeZero M := ⟨by omega⟩
  have hfin : ∀ a b : ℕ, a < M → b < M → a ≠ b → Fin.ofNat M a ≠ Fin.ofNat M b :=
    fun a b ha hb hne heq ↦ hne (by
      simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg Fin.val heq)
  have h10 : (1 : Fin M) ≠ 0 := hfin 1 0 (by omega) (by omega) (by decide)
  have h20 : (2 : Fin M) ≠ 0 := hfin 2 0 (by omega) (by omega) (by decide)
  have h21 : (2 : Fin M) ≠ 1 := hfin 2 1 (by omega) (by omega) (by decide)
  have h30 : (3 : Fin M) ≠ 0 := hfin 3 0 (by omega) (by omega) (by decide)
  have h31 : (3 : Fin M) ≠ 1 := hfin 3 1 (by omega) (by omega) (by decide)
  have h32 : (3 : Fin M) ≠ 2 := hfin 3 2 (by omega) (by omega) (by decide)
  have h11 : (1 : Fin M) + 1 = 2 := Fin.ext (by
    change ((1 : Fin M).val + (1 : Fin M).val) % M = (2 : Fin M).val
    simp [Nat.mod_eq_of_lt (by omega : 2 < M)])
  have add_ne_self : ∀ (i : Fin M) {d : Fin M}, d ≠ 0 → i ≠ i + d := fun i d hd h ↦
    hd (add_left_cancel (b := (0 : Fin M)) (a := i) (by simpa using h)).symm
  let C : Matrix (Fin M) (Fin M) F := Matrix.of fun i j ↦ if j = i + 1 then 0 else 1
  have hCm1 : ∀ i j : Fin M, (C - 1) i j = if j = i + 1 ∨ i = j then 0 else 1 := fun i j ↦ by
    rw [Matrix.sub_apply, Matrix.one_apply]
    change (if j = i + 1 then (0 : F) else 1) - (if i = j then (1 : F) else 0) = _
    by_cases h1 : j = i + 1 <;> by_cases h2 : i = j
    · subst h2; exact (add_ne_self i h10 h1).elim
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl h1)).elim), sub_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr h2)).elim), sub_self]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (not_or.mpr ⟨h1, h2⟩ h).elim), sub_zero]
  have hB_top : IsTIndependent F 2 (Matrix.fromRows (1 : Matrix (Fin M) (Fin M) F) C).row := by
    refine isTIndependent_two_fromRows_one (by omega)
      (fun i ↦ ⟨i, i + 2, add_ne_self i h20, ?_, ?_⟩)
      fun i₁ i₂ hne ↦ not_parallel_zero (i₁ + 1) (by simp [C]) ?_
    · change (if i = i + 1 then (0 : F) else 1) ≠ 0
      rw [ite_eq_right_iff.mpr fun h ↦ (add_ne_self i h10 h).elim]; exact one_ne_zero
    · change (if i + 2 = i + 1 then (0 : F) else 1) ≠ 0
      rw [ite_eq_right_iff.mpr fun h ↦ (h21 (add_left_cancel (a := i) h)).elim]; exact one_ne_zero
    · change (if i₁ + 1 = i₂ + 1 then (0 : F) else 1) ≠ 0
      rw [ite_eq_right_iff.mpr fun h ↦ (hne (add_right_cancel h)).elim]; exact one_ne_zero
  have hA_top :
      IsTIndependent F 2 (Matrix.fromRows (1 : Matrix (Fin M) (Fin M) F) (C - 1)).row := by
    refine isTIndependent_two_fromRows_one (by omega)
      (fun i ↦ ⟨i + 2, i + 3, fun h ↦ h32 (add_left_cancel (a := i) h).symm, ?_, ?_⟩) ?_
    · rw [hCm1, ite_eq_right_iff.mpr fun h ↦
        (not_or.mpr ⟨fun h' ↦ h21 (add_left_cancel (a := i) h'), add_ne_self i h20⟩ h).elim]
      exact one_ne_zero
    · rw [hCm1, ite_eq_right_iff.mpr fun h ↦
        (not_or.mpr ⟨fun h' ↦ h31 (add_left_cancel (a := i) h'), add_ne_self i h30⟩ h).elim]
      exact one_ne_zero
    · intro i₁ i₂ hne; by_cases hmem : i₁ = i₂ + 1
      · refine not_parallel_zero (i₁ + 1)
          (by rw [Matrix.row_apply, hCm1, ite_eq_left_iff.mpr fun h ↦ (h (Or.inl rfl)).elim]) ?_
        have hn2 : i₂ ≠ i₁ + 1 := fun h ↦
          add_ne_self i₂ h20 (by simpa [hmem, add_assoc, h11] using h)
        rw [Matrix.row_apply, hCm1, ite_eq_right_iff.mpr fun h ↦
          (not_or.mpr ⟨fun h' ↦ hne (add_right_cancel h'), hn2⟩ h).elim]; exact one_ne_zero
      · refine not_parallel_zero i₁
          (by rw [Matrix.row_apply, hCm1, ite_eq_left_iff.mpr fun h ↦ (h (Or.inr rfl)).elim]) ?_
        rw [Matrix.row_apply, hCm1, ite_eq_right_iff.mpr fun h ↦
          (not_or.mpr ⟨hmem, hne.symm⟩ h).elim]; exact one_ne_zero
  exact exists_block_matrices_of_C (by omega) hMN hbound C hB_top hA_top

private lemma isTIndependent_two_circ3_shift {F : Type*} [DivisionRing F] {d : F} (hd : d ≠ 0) :
    let V : Matrix (Fin 3) (Fin 3) F := !![d, 0, 1; 1, d, 0; 0, 1, d]
    IsTIndependent F 2 (Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) F) V).row := by
  intro V; refine isTIndependent_two_fromRows_one (by decide) (fun i ↦ ?_) (fun i₁ i₂ hne ↦ ?_)
  · fin_cases i
    · exact ⟨0, 2, by decide, by simp [V, hd], by simp [V]⟩
    · exact ⟨0, 1, by decide, by simp [V], by simp [V, hd]⟩
    · exact ⟨1, 2, by decide, by simp [V], by simp [V, hd]⟩
  · fin_cases i₁ <;> fin_cases i₂
    · exact (hne rfl).elim
    · exact not_parallel_zero 1 (by simp [V]) (by simp [V, hd])
    · exact not_parallel_zero 1 (by simp [V]) (by simp [V])
    · exact not_parallel_zero 2 (by simp [V]) (by simp [V])
    · exact (hne rfl).elim
    · exact not_parallel_zero 2 (by simp [V]) (by simp [V, hd])
    · exact not_parallel_zero 0 (by simp [V]) (by simp [V, hd])
    · exact not_parallel_zero 0 (by simp [V]) (by simp [V])
    · exact (hne rfl).elim

private lemma isTIndependent_two_circ3_symm {F : Type*} [DivisionRing F] {d : F}
    (hd0 : d ≠ 0) (hd1 : d ≠ 1) :
    let V : Matrix (Fin 3) (Fin 3) F := !![d, 1, 1; 1, d, 1; 1, 1, d]
    IsTIndependent F 2 (Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) F) V).row := by
  intro V
  refine isTIndependent_two_fromRows_one (by decide) (fun i ↦ ⟨0, 1, by decide,
    by fin_cases i <;> simp [V, hd0], by fin_cases i <;> simp [V, hd0]⟩) (fun i₁ i₂ hne ↦ ?_)
  fin_cases i₁ <;> fin_cases i₂
  · exact (hne rfl).elim
  · exact not_parallel_ratio 1 2 (by simp [V]) (by simp [V]) (by simpa [V] using hd1)
  · exact not_parallel_ratio 1 2 (by simp [V]) (by simp [V]) (by simpa [V] using hd1.symm)
  · exact not_parallel_ratio 0 2 (by simp [V]) (by simp [V]) (by simpa [V] using hd1)
  · exact (hne rfl).elim
  · exact not_parallel_ratio 0 2 (by simp [V]) (by simp [V]) (by simpa [V] using hd1.symm)
  · exact not_parallel_ratio 0 1 (by simp [V]) (by simp [V]) (by simpa [V] using hd1)
  · exact not_parallel_ratio 0 1 (by simp [V]) (by simp [V]) (by simpa [V] using hd1.symm)
  · exact (hne rfl).elim

private lemma isTIndependent_two_twoByTwo {F : Type*} [Field F] (a₀₀ a₀₁ a₁₀ a₁₁ : F)
    (ha₀₀ : a₀₀ ≠ 0) (ha₀₁ : a₀₁ ≠ 0) (ha₁₀ : a₁₀ ≠ 0) (ha₁₁ : a₁₁ ≠ 0)
    (hdet : a₁₀ * a₀₁ ≠ a₀₀ * a₁₁) :
    IsTIndependent F 2 (Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) F)
      !![a₀₀, a₀₁; a₁₀, a₁₁]).row := by
  refine isTIndependent_two_fromRows_one (by decide)
    (fun i ↦ ⟨0, 1, by decide, by fin_cases i <;> simp [ha₀₀, ha₁₀],
      by fin_cases i <;> simp [ha₀₁, ha₁₁]⟩) (fun i₁ i₂ hne ↦ ?_)
  fin_cases i₁ <;> fin_cases i₂ <;> first
    | exact (hne rfl).elim
    | exact not_parallel_fin2 (by simp only [Matrix.row_apply]; exact hdet)
    | exact not_parallel_fin2 (by simp only [Matrix.row_apply]; exact hdet.symm)

private lemma exists_tIndependent_two_caseIII_or_IV {F : Type*} [Field F] [Fintype F]
    {M N : ℕ} (hM23 : M = 2 ∨ M = 3) (hMN : M ≤ N) (hne22 : ¬ (M = 3 ∧ Fintype.card F = 2))
    (hbound : M + N ≤ (Fintype.card F ^ M - 1) / (Fintype.card F - 1)) :
    ∃ (A : Matrix (Fin (M + N)) (Fin M) F) (B : Matrix (Fin (M + N)) (Fin N) F),
      LinearIndependent F (Matrix.fromCols A B).row ∧
        IsTIndependent F 2 A.row ∧ IsTIndependent F 2 B.row := by
  classical
  rcases Nat.even_or_odd (Fintype.card F) with heven | hodd
  · have hneg1 : (-1 : F) = 1 := neg_eq_iff_add_eq_zero.mpr (by
      simpa [one_add_one_eq_two] using two_eq_zero_of_even_card heven)
    have h4 : 4 ≤ Fintype.card F := by
      rcases heven with ⟨k, hk⟩; by_contra hlt
      have hcard2 : Fintype.card F = 2 := by have := Fintype.one_lt_card (α := F); omega
      rcases hM23 with rfl | rfl
      · have h3 : (2 ^ 2 - 1) / (2 - 1) = 3 := by decide
        rw [hcard2, h3] at hbound; omega
      · exact hne22 ⟨rfl, hcard2⟩
    have hlt : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
      rw [Finset.card_pair zero_ne_one, Finset.card_univ]; omega
    obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    obtain ⟨hα0, hα1⟩ := hα
    have hαp0 : α + 1 ≠ 0 := fun h ↦ hα1 (by rw [eq_neg_of_add_eq_zero_left h, hneg1])
    have hαp1 : α + 1 ≠ 1 := fun h ↦ hα0 (by simpa using h)
    have hα_sub : α - 1 = α + 1 := by rw [sub_eq_add_neg, hneg1]
    have hα_ne : α ≠ α + 1 := fun h ↦
      one_ne_zero (add_left_cancel (a := α) (by simpa using h.symm))
    rcases hM23 with rfl | rfl
    · let C : Matrix (Fin 2) (Fin 2) F := !![α, α; α + 1, α]
      have hCm1 : C - 1 = !![α + 1, α; α + 1, α + 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [C, hα_sub]
      exact exists_block_matrices_of_C (by decide) hMN hbound C
        (isTIndependent_two_twoByTwo α α (α + 1) α hα0 hα0 hαp0 hα0
          (fun h ↦ hα_ne (mul_right_cancel₀ hα0 h.symm)))
        (hCm1 ▸ isTIndependent_two_twoByTwo (α + 1) α (α + 1) (α + 1) hαp0 hα0 hαp0 hαp0
          (fun h ↦ hα_ne (mul_left_cancel₀ hαp0 h)))
    · let C : Matrix (Fin 3) (Fin 3) F := !![α + 1, 1, 1; 1, α + 1, 1; 1, 1, α + 1]
      have hCm1 : C - 1 = !![α, 1, 1; 1, α, 1; 1, 1, α] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [C]
      exact exists_block_matrices_of_C (by decide) hMN hbound C
        (isTIndependent_two_circ3_symm hαp0 hαp1) (hCm1 ▸ isTIndependent_two_circ3_symm hα0 hα1)
  · have h20 := two_ne_zero_of_odd_card hodd
    have h2sub1 : (2 : F) - 1 = 1 := by ring
    have h21 : (2 : F) ≠ 1 := fun h ↦ one_ne_zero (by rw [← h2sub1, h, sub_self])
    rcases hM23 with rfl | rfl
    · let C : Matrix (Fin 2) (Fin 2) F := !![2, 2; 1, 2]
      have hCm1 : C - 1 = !![1, 2; 1, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [C, h2sub1]
      exact exists_block_matrices_of_C (by decide) hMN hbound C
        (isTIndependent_two_twoByTwo 2 2 1 2 h20 h20 one_ne_zero h20
          (fun h ↦ h21 (mul_right_cancel₀ h20 (by simpa [mul_comm] using h.symm))))
        (hCm1 ▸ isTIndependent_two_twoByTwo 1 2 1 1 one_ne_zero h20 one_ne_zero one_ne_zero
          (by simpa using h21))
    · let C : Matrix (Fin 3) (Fin 3) F := !![2, 0, 1; 1, 2, 0; 0, 1, 2]
      have hCm1 : C - 1 = !![1, 0, 1; 1, 1, 0; 0, 1, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [C, h2sub1]
      exact exists_block_matrices_of_C (by decide) hMN hbound C
        (isTIndependent_two_circ3_shift h20) (hCm1 ▸ isTIndependent_two_circ3_shift one_ne_zero)

end Lemma11Cases

/-! ### Lemma 11: Block Matrix Construction over Finite Fields -/

section Lemma11

/-- **Lemma 11 (Finite-field version)**: Let `2 ≤ M ≤ N`, let `F` be a finite field with
`(M, Fintype.card F) ≠ (2, 2)`, and assume `M + N ≤ (|F|^M - 1) / (|F| - 1)`. Then there exist
`(M + N) × M` and `(M + N) × N` matrices `A, B` over `F` such that `[A | B]` has linearly
independent rows (`rank = M + N`), `A.row` is `2`-independent, and `B.row` is `2`-independent. -/
theorem exists_tIndependent_two_block_matrices_of_field (F : Type*) [Field F] [Fintype F]
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) (hMq : (M, Fintype.card F) ≠ (2, 2))
    (hbound : M + N ≤ (Fintype.card F ^ M - 1) / (Fintype.card F - 1)) :
    ∃ (A : Matrix (Fin (M + N)) (Fin M) F) (B : Matrix (Fin (M + N)) (Fin N) F),
      LinearIndependent F (Matrix.fromCols A B).row ∧
        IsTIndependent F 2 A.row ∧ IsTIndependent F 2 B.row := by
  by_cases hM4 : 4 ≤ M
  · exact exists_tIndependent_two_caseII hM4 hMN hbound
  · by_cases h32 : M = 3 ∧ Fintype.card F = 2
    · obtain ⟨rfl, hcard⟩ := h32; exact exists_tIndependent_two_caseI hcard hMN hbound
    · exact exists_tIndependent_two_caseIII_or_IV (by omega) hMN h32 hbound

/-- **Lemma 11 (Prime-power version)**: Whenever `2 ≤ M ≤ N`, `IsPrimePow q`, `(M, q) ≠ (2, 2)`,
and `M + N ≤ (q^M - 1) / (q - 1)`, over `F = GaloisField p e` (`|F| = q`) there exist matrices
`A : Matrix (Fin (M + N)) (Fin M) F` and `B : Matrix (Fin (M + N)) (Fin N) F` such that `[A | B]`
has linearly independent rows and both `A.row` and `B.row` are `2`-independent. -/
theorem exists_tIndependent_two_block_matrices {q M N : ℕ} (hq : IsPrimePow q) (hM : 2 ≤ M)
    (hMN : M ≤ N) (hMq : (M, q) ≠ (2, 2)) (hbound : M + N ≤ (q ^ M - 1) / (q - 1)) :
    ∃ (p e : ℕ) (_ : Fact p.Prime) (_ : e ≠ 0),
      @Fintype.card (GaloisField p e) (Fintype.ofFinite (GaloisField p e)) = q ∧
      ∃ (A : Matrix (Fin (M + N)) (Fin M) (GaloisField p e))
        (B : Matrix (Fin (M + N)) (Fin N) (GaloisField p e)),
        LinearIndependent (GaloisField p e) (Matrix.fromCols A B).row ∧
          IsTIndependent (GaloisField p e) 2 A.row ∧
          IsTIndependent (GaloisField p e) 2 B.row := by
  rw [isPrimePow_nat_iff] at hq; obtain ⟨p, e, hp, he, hpe⟩ := hq
  have : Fact p.Prime := ⟨hp⟩; let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hcard : @Fintype.card (GaloisField p e) (Fintype.ofFinite (GaloisField p e)) = q := by
    rw [← @Nat.card_eq_fintype_card (GaloisField p e) (Fintype.ofFinite _),
      GaloisField.card p e he.ne', hpe]
  obtain ⟨A, B, hL, hA, hB⟩ := exists_tIndependent_two_block_matrices_of_field (GaloisField p e)
    hM hMN (hcard ▸ hMq) (hcard ▸ hbound)
  exact ⟨p, e, ⟨hp⟩, he.ne', hcard, A, B, hL, hA, hB⟩

end Lemma11

/-! ### Lemma 12: Nonexistence of `I_3(4, 4b, 2, 2)` for Odd `b` -/

section Lemma12

private lemma binary_oa_four_three_const_parity {A : Fin 4 → Fin 3 → Fin 2}
    (hA : IsStrengthOA 2 A) :
    ∀ i : Fin 4, A i 0 + A i 1 + A i 2 = A 0 0 + A 0 1 + A 0 2 := by
  have hdisj : ∀ {c₁ c₂ : Fin 3} {i : Fin 4}, c₁ ≠ c₂ → i ≠ 0 →
      ¬ (A i c₁ = A 0 c₁ ∧ A i c₂ = A 0 c₂) := fun {c₁ c₂ i} hc hne ⟨h1, h2⟩ ↦ by
    have hcard := hA.card_filter_pair_mul_eq hc (A 0 c₁) (A 0 c₂)
    have hle : ({0, i} : Finset (Fin 4)).card ≤
        (Finset.univ.filter (fun j : Fin 4 ↦ A j c₁ = A 0 c₁ ∧ A j c₂ = A 0 c₂)).card :=
      Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp
        · rw [Finset.mem_singleton.mp hx]; simp [h1, h2]
    simp only [Fintype.card_fin] at hcard; rw [Finset.card_pair hne.symm] at hle; omega
  let S (c : Fin 3) : Finset (Fin 4) := (Finset.univ.filter (fun j : Fin 4 ↦ A j c = A 0 c)).erase 0
  have hScard : ∀ c : Fin 3, (S c).card = 1 := fun c ↦ by
    have h1 := (hA.mono (by decide : 1 ≤ 2)).card_filter_col_mul_eq c (A 0 c)
    simp only [Fintype.card_fin] at h1
    have h0m : (0 : Fin 4) ∈ Finset.univ.filter (fun j : Fin 4 ↦ A j c = A 0 c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩
    have hc := Finset.card_erase_of_mem h0m
    change (S c).card = _ at hc; omega
  have hSdisj : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → Disjoint (S c₁) (S c₂) := fun c₁ c₂ hc ↦
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ hdisj hc (Finset.mem_erase.mp hj1).1
      ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp hj1).2).2,
       (Finset.mem_filter.mp (Finset.mem_erase.mp hj2).2).2⟩
  have hU : S 0 ∪ S 1 ∪ S 2 = (Finset.univ : Finset (Fin 4)).erase 0 := by
    refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
    · rcases Finset.mem_union.mp hj with hj01 | hj2
      · rcases Finset.mem_union.mp hj01 with hj0 | hj1 <;>
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ‹_›).1, Finset.mem_univ j⟩
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj2).1, Finset.mem_univ j⟩
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨hSdisj 0 2 (by decide), hSdisj 1 2 (by decide)⟩),
        Finset.card_union_of_disjoint (hSdisj 0 1 (by decide)),
        hScard 0, hScard 1, hScard 2, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, Fintype.card_fin]
  intro i; by_cases hi0 : i = 0
  · subst hi0; rfl
  · have hmem : i ∈ S 0 ∨ i ∈ S 1 ∨ i ∈ S 2 := by
      have hiU : i ∈ S 0 ∪ S 1 ∪ S 2 := hU ▸ Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
      rcases Finset.mem_union.mp hiU with hi01 | hi2
      · rcases Finset.mem_union.mp hi01 with hi0' | hi1'
        exacts [Or.inl hi0', Or.inr (Or.inl hi1')]
      · exact Or.inr (Or.inr hi2)
    have hflip : ∀ {c₁ c₂ : Fin 3}, c₁ ≠ c₂ → A i c₁ = A 0 c₁ → A i c₂ = A 0 c₂ + 1 :=
      fun {c₁ c₂} hne h1 ↦ by
        have hne' : A i c₂ ≠ A 0 c₂ := fun h2 ↦ hdisj hne hi0 ⟨h1, h2⟩
        generalize ha : A 0 c₂ = a; generalize hb : A i c₂ = b
        rw [ha, hb] at hne'; fin_cases a <;> fin_cases b <;> first | exact (hne' rfl).elim | rfl
    rcases hmem with hc0 | hc1 | hc2
    · have h0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hc0).2).2
      rw [h0, hflip (by decide : (0 : Fin 3) ≠ 1) h0, hflip (by decide : (0 : Fin 3) ≠ 2) h0]
      generalize A 0 0 = x; generalize A 0 1 = y; generalize A 0 2 = z
      fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
    · have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hc1).2).2
      rw [hflip (by decide : (1 : Fin 3) ≠ 0) h1, h1, hflip (by decide : (1 : Fin 3) ≠ 2) h1]
      generalize A 0 0 = x; generalize A 0 1 = y; generalize A 0 2 = z
      fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
    · have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hc2).2).2
      rw [hflip (by decide : (2 : Fin 3) ≠ 0) h2, hflip (by decide : (2 : Fin 3) ≠ 1) h2, h2]
      generalize A 0 0 = x; generalize A 0 1 = y; generalize A 0 2 = z
      fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl

/-- **Lemma 12**: For any odd `b : ℕ`, there is no binary strength-`2`
row-column factorial design of type $I_3(4, 4b, 2, 2)$. -/
theorem not_existsRCFD_three_four_four_mul_odd {b : ℕ} (hb : Odd b) :
    ¬ ExistsRCFD 3 4 (4 * b) 2 2 := by
  intro h; obtain ⟨D, hD⟩ := existsRCFD_iff.mp h
  let S : Finset (Fin (4 * b)) :=
    Finset.univ.filter (fun j : Fin (4 * b) ↦ D 0 j 0 + D 0 j 1 + D 0 j 2 = 0)
  have hrep : hD.isRowColFactorialDesign.replicationIndex = 2 * b := by
    rw [IsRowColFactorialDesign.replicationIndex_apply]; simp only [Fintype.card_fin]; omega
  let V : Finset (Fin 3 → Fin 2) := Finset.univ.filter (fun v ↦ v 0 + v 1 + v 2 = 0)
  have hS_eq : S.card = 2 * b := by
    have h4 : (Finset.univ.filter (fun p : Fin 4 × Fin (4 * b) ↦
        D p.1 p.2 0 + D p.1 p.2 1 + D p.1 p.2 2 = 0)).card = 4 * S.card := by
      rw [show Finset.univ.filter (fun p : Fin 4 × Fin (4 * b) ↦
          D p.1 p.2 0 + D p.1 p.2 1 + D p.1 p.2 2 = 0) = (Finset.univ : Finset (Fin 4)) ×ˢ S from
        Finset.ext fun ⟨i, j⟩ ↦ by simp [S, binary_oa_four_three_const_parity (hD.col_oa j) i],
        Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h8 : (Finset.univ.filter (fun p : Fin 4 × Fin (4 * b) ↦
        D p.1 p.2 0 + D p.1 p.2 1 + D p.1 p.2 2 = 0)).card = 8 * b := by
      rw [show (Finset.univ.filter (fun p : Fin 4 × Fin (4 * b) ↦
          D p.1 p.2 0 + D p.1 p.2 1 + D p.1 p.2 2 = 0)) = V.biUnion fun v ↦
          Finset.univ.filter (fun p : Fin 4 × Fin (4 * b) ↦ D p.1 p.2 = v) from
        Finset.ext fun ⟨i, j⟩ ↦ by simp [V], Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦ by
          rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2; exact hne (hp1.2.symm.trans hp2.2))]
      rw [Finset.sum_congr rfl fun v _ ↦ by
        rw [← cellFiberCount_eq_card_filter,
          hD.isRowColFactorialDesign.cellFiberCount_eq_replicationIndex, hrep],
        Finset.sum_const, show V.card = 4 by decide, smul_eq_mul]; omega
    omega
  let r := D 0; have hr : IsStrengthOA 2 r := hD.row_oa 0
  let cnt (v : Fin 3 → Fin 2) := (Finset.univ.filter (fun j : Fin (4 * b) ↦ r j = v)).card
  have hsplit : ∀ (c₁ c₂ c₃ : Fin 3) (_ : c₁ ≠ c₂) (s₁ s₂ : Fin 2),
      (Finset.univ.filter (fun j : Fin (4 * b) ↦ r j c₁ = s₁ ∧ r j c₂ = s₂ ∧ r j c₃ = 0)).card +
      (Finset.univ.filter
        (fun j : Fin (4 * b) ↦ r j c₁ = s₁ ∧ r j c₂ = s₂ ∧ r j c₃ = 1)).card = b :=
    fun c₁ c₂ c₃ hc12 s₁ s₂ ↦ by
      have hcard := hr.card_filter_pair_mul_eq hc12 s₁ s₂; simp only [Fintype.card_fin] at hcard
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦
        absurd (h1.2.2.symm.trans h2.2.2) (by decide)),
        show Finset.univ.filter (fun j : Fin (4 * b) ↦ r j c₁ = s₁ ∧ r j c₂ = s₂ ∧ r j c₃ = 0) ∪
          Finset.univ.filter (fun j : Fin (4 * b) ↦ r j c₁ = s₁ ∧ r j c₂ = s₂ ∧ r j c₃ = 1) =
          Finset.univ.filter (fun j : Fin (4 * b) ↦ r j c₁ = s₁ ∧ r j c₂ = s₂) from
        Finset.ext fun j ↦ by
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ by rcases h with h | h <;> exact ⟨h.1, h.2.1⟩, fun ⟨h1, h2⟩ ↦ by
            generalize hz : r j c₃ = z; fin_cases z
            exacts [Or.inl ⟨h1, h2, rfl⟩, Or.inr ⟨h1, h2, rfl⟩]⟩]
      omega
  have hcnt : ∀ a b₀ c : Fin 2, cnt ![a, b₀, c] = (Finset.univ.filter
      (fun j : Fin (4 * b) ↦ r j 0 = a ∧ r j 1 = b₀ ∧ r j 2 = c)).card := fun a b₀ c ↦
    congrArg Finset.card (Finset.ext fun j ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1,
        by simpa using congrFun h 2⟩,
        fun ⟨h0, h1, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩)
  have h_01 : cnt ![0, 1, 0] + cnt ![0, 1, 1] = b := by
    simpa only [hcnt] using hsplit 0 1 2 (by decide) 0 1
  have h_10 : cnt ![1, 0, 0] + cnt ![1, 0, 1] = b := by
    simpa only [hcnt] using hsplit 0 1 2 (by decide) 1 0
  have h_02 : cnt ![0, 0, 0] + cnt ![0, 1, 0] = b := by
    simpa only [hcnt, and_comm, and_left_comm, and_assoc] using hsplit 0 2 1 (by decide) 0 0
  have h_12_00 : cnt ![0, 0, 0] + cnt ![1, 0, 0] = b := by
    simpa only [hcnt, and_comm, and_left_comm, and_assoc] using hsplit 1 2 0 (by decide) 0 0
  have h_12_10 : cnt ![0, 1, 0] + cnt ![1, 1, 0] = b := by
    simpa only [hcnt, and_comm, and_left_comm, and_assoc] using hsplit 1 2 0 (by decide) 1 0
  have hS_four : S.card = ∑ v ∈ V, cnt v := by
    rw [show S = V.biUnion (fun v ↦ Finset.univ.filter (fun j : Fin (4 * b) ↦ r j = v)) from
      Finset.ext fun j ↦ by simp [S, V, r], Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦ by
        rw [Function.onFun, Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2))]
  have hV_sum : ∑ v ∈ V, cnt v =
      cnt ![0, 0, 0] + cnt ![0, 1, 1] + cnt ![1, 0, 1] + cnt ![1, 1, 0] := by
    rw [show V = ({![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]} : Finset (Fin 3 → Fin 2)) by
        decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; ring
  obtain ⟨k, hk⟩ := hb; omega

/-- Row-column symmetric companion to `not_existsRCFD_three_four_four_mul_odd`: for odd `b`,
`¬ ExistsRCFD 3 (4 * b) 4 2 2`. -/
theorem not_existsRCFD_three_four_mul_odd_four {b : ℕ} (hb : Odd b) :
    ¬ ExistsRCFD 3 (4 * b) 4 2 2 :=
  fun h ↦ not_existsRCFD_three_four_four_mul_odd hb h.symm

end Lemma12

/-! ### Theorem 5 and Corollary 3 (`lines 609–622`) + Errata 6 & 7 -/

section Theorem5AndCorollary3

private lemma geom_sum_div_eq_sum {q M : ℕ} (hq : 2 ≤ q) :
    (q ^ M - 1) / (q - 1) = ∑ i ∈ Finset.range M, q ^ i := by
  refine Nat.div_eq_of_eq_mul_left (by omega) ?_
  induction M with
  | zero => simp
  | succ M ih =>
    have hpow : 1 ≤ q ^ M := Nat.one_le_pow M q (by omega)
    have hq1 : q ^ M * (q - 1) = q ^ (M + 1) - q ^ M := by
      calc q ^ M * (q - 1) = q ^ M * q - q ^ M * 1 := Nat.mul_sub_left_distrib (q ^ M) q 1
        _ = q ^ (M + 1) - q ^ M := by rw [pow_succ, mul_one]
    have hle : q ^ M ≤ q ^ (M + 1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    rw [Finset.sum_range_succ, add_mul, ← ih, hq1]; omega

private lemma geom_div_mono_left {q₁ q₂ M : ℕ} (hq₁ : 2 ≤ q₁) (hle : q₁ ≤ q₂) :
    (q₁ ^ M - 1) / (q₁ - 1) ≤ (q₂ ^ M - 1) / (q₂ - 1) := by
  rw [geom_sum_div_eq_sum hq₁, geom_sum_div_eq_sum (le_trans hq₁ hle)]
  exact Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left hle i

private lemma two_mul_le_geom_div_of_ne {q M : ℕ} (hq : 2 ≤ q) (hM : 2 ≤ M)
    (hMq : (M, q) ≠ (2, 2)) : 2 * M ≤ (q ^ M - 1) / (q - 1) := by
  have hmono : (2 ^ M - 1) / (2 - 1) ≤ (q ^ M - 1) / (q - 1) := geom_div_mono_left (by decide) hq
  by_cases hM2 : M = 2
  · subst hM2
    have hq3 : 3 ≤ q := by
      by_contra hlt; obtain rfl : q = 2 := by omega
      exact hMq rfl
    have hmono3 := geom_div_mono_left (M := 2) (by decide : 2 ≤ 3) hq3
    have h3 : (3 ^ 2 - 1) / (3 - 1) = 4 := by decide
    rw [h3] at hmono3; omega
  · have hM3 : 3 ≤ M := by omega
    have hpow2 : 2 * M ≤ 2 ^ M - 1 := by
      clear hmono hM2 hM hMq hq; induction M with
      | zero => omega
      | succ k ih =>
        by_cases hk : 3 ≤ k
        · have hk1 := Nat.one_le_pow k 2 (by decide); have hstep := ih hk; rw [pow_succ]; omega
        · obtain rfl : k = 2 := by omega
          decide
    have h2 : (2 ^ M - 1) / (2 - 1) = 2 ^ M - 1 := by simp
    omega

private lemma linearIndependent_indicator_rows {k N : ℕ} (hkN : k ≤ N) :
    let B : Matrix (Fin k) (Fin N) (ZMod 2) := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
    LinearIndependent (ZMod 2) B.row := by
  intro B; rw [← Matrix.vecMul_injective_iff]; intro x y hxy; ext i
  have hi := congrFun hxy ⟨i.val, by omega⟩
  simp only [Matrix.vecMul, dotProduct, B, Matrix.of_apply] at hi
  have hsum : ∀ z : Fin k → ZMod 2,
      (∑ r : Fin k, z r * (if r.val = i.val then (1 : ZMod 2) else 0)) = z i := fun z ↦ by
    rw [show (fun r : Fin k ↦ z r * (if r.val = i.val then (1 : ZMod 2) else 0)) =
      fun r : Fin k ↦ if r = i then z r else 0 from funext fun r ↦ by
        by_cases hri : r = i
        · subst hri; simp
        · simp [hri, show r.val ≠ i.val from fun hv ↦ hri (Fin.ext hv)]]; simp
  rwa [hsum x, hsum y] at hi

private lemma existsAbelianRCFD_pow_two_m_two_q_two {N k : ℕ} (hN2 : 2 ≤ N) (hk2 : 2 ≤ k)
    (hk : k ≤ 3) (hne : (k, 2, N, 2) ≠ (3, 2, 2, 2)) :
    ExistsAbelianRCFD k (2 ^ 2) (2 ^ N) 2 2 := by
  by_cases hk3 : k = 3
  · subst hk3
    have hN3 : 3 ≤ N := by
      by_contra hlt; obtain rfl : N = 2 := by omega
      exact hne rfl
    let A : Matrix (Fin 3) (Fin 2) (ZMod 2) := !![1, 0; 0, 1; 1, 1]
    let B : Matrix (Fin 3) (Fin N) (ZMod 2) := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
    have hB_lin := linearIndependent_indicator_rows (k := 3) (N := N) hN3
    have hL_lin : LinearIndependent (ZMod 2) (Matrix.fromCols A B).row := by
      rw [← Matrix.vecMul_injective_iff]; intro x y hxy
      exact (Matrix.vecMul_injective_iff.mpr hB_lin) (by ext j; exact congrFun hxy (Sum.inr j))
    simpa [ZMod.card 2] using existsAbelianRCFD_of_tIndependent_row_of_card_eq (ZMod.card 2) hL_lin
      (isTIndependent_two_zmod_two_iff.mpr ⟨by decide, by decide, by decide⟩)
      (hB_lin.isTIndependent_of_le_card (t := 2) (by decide))
  · obtain rfl : k = 2 := by omega
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
    let B : Matrix (Fin 2) (Fin N) (ZMod 2) := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
    have hA_lin : LinearIndependent (ZMod 2) A.row := by
      rw [← Matrix.vecMul_injective_iff]; intro x y hxy; simpa [A] using hxy
    have hB_lin := linearIndependent_indicator_rows (k := 2) (N := N) hN2
    have hL_lin : LinearIndependent (ZMod 2) (Matrix.fromCols A B).row := by
      rw [← Matrix.vecMul_injective_iff]; intro x y hxy
      exact (Matrix.vecMul_injective_iff.mpr hA_lin) (by ext j; exact congrFun hxy (Sum.inl j))
    simpa [ZMod.card 2] using existsAbelianRCFD_of_tIndependent_row_of_card_eq (ZMod.card 2) hL_lin
      (hA_lin.isTIndependent_of_le_card (t := 2) (by decide))
      (hB_lin.isTIndependent_of_le_card (t := 2) (by decide))

/-- **Theorem 5 (Abelian sufficiency, )**: For `2 ≤ M ≤ N`, prime power
`q`, and `2 ≤ k` with `k ≤ M + N`, `k ≤ (q^M - 1) / (q - 1)`, and `(k, M, N, q) ≠ (3, 2, 2, 2)`,
there exists an **abelian** row-column factorial design of type $I_k(q^M, q^N, q, 2)$. -/
theorem existsAbelianRCFD_pow_two {q M N k : ℕ} (hq : IsPrimePow q) (hM : 2 ≤ M) (hMN : M ≤ N)
    (hk2 : 2 ≤ k) (hk_sum : k ≤ M + N) (hk_div : k ≤ (q ^ M - 1) / (q - 1))
    (hne : (k, M, N, q) ≠ (3, 2, 2, 2)) :
    ExistsAbelianRCFD k (q ^ M) (q ^ N) q 2 := by
  by_cases hMq : (M, q) = (2, 2)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hMq
    exact existsAbelianRCFD_pow_two_m_two_q_two hMN hk2
      ((by decide : (2 ^ 2 - 1) / (2 - 1) = 3) ▸ hk_div) hne
  · have h2M := two_mul_le_geom_div_of_ne hq.two_le hM hMq
    let cap : ℕ := (q ^ M - 1) / (q - 1) - M; let N₀ : ℕ := min N cap
    have hMN₀ : M ≤ N₀ := by dsimp [N₀, cap]; exact le_min hMN (by omega)
    have hN₀N : N₀ ≤ N := min_le_left N cap
    have hbound₀ : M + N₀ ≤ (q ^ M - 1) / (q - 1) := by have := min_le_right N cap; omega
    have hk_MN₀ : k ≤ M + N₀ := by
      have : M + N₀ = min (M + N) ((q ^ M - 1) / (q - 1)) := by omega
      rw [this]; exact le_min hk_sum hk_div
    obtain ⟨p, e, hp, he, hcard, A₀, B₀, hL₀, hA₀, hB₀⟩ :=
      exists_tIndependent_two_block_matrices hq hM hMN₀ hMq hbound₀
    let F := GaloisField p e; have : Fact p.Prime := hp; let _ : Fintype F := Fintype.ofFinite F
    let B₁ : Matrix (Fin (M + N₀)) (Fin N) F :=
      Matrix.of fun i j ↦ if hj : j.val < N₀ then B₀ i ⟨j.val, hj⟩ else 0
    have hL₁ : LinearIndependent F (Matrix.fromCols A₀ B₁).row := by
      rw [← Matrix.vecMul_injective_iff]; intro x y hxy
      refine (Matrix.vecMul_injective_iff.mpr hL₀) ?_
      ext (c | c)
      · exact congrFun hxy (Sum.inl c)
      · simpa [Matrix.vecMul, dotProduct, B₁, c.isLt] using
          congrFun hxy (Sum.inr ⟨c.val, lt_of_lt_of_le c.isLt hN₀N⟩)
    have hL : LinearIndependent F
        (Matrix.fromCols (A₀.submatrix (Fin.castLE hk_MN₀) id)
          (B₁.submatrix (Fin.castLE hk_MN₀) id)).row := by
      have hrow : (Matrix.fromCols (A₀.submatrix (Fin.castLE hk_MN₀) id)
            (B₁.submatrix (Fin.castLE hk_MN₀) id)).row =
          (Matrix.fromCols A₀ B₁).row ∘ Fin.castLE hk_MN₀ := by ext r (c | c) <;> rfl
      rw [hrow]; exact hL₁.comp (Fin.castLE hk_MN₀) (Fin.castLE_injective hk_MN₀)
    let pad : (Fin N₀ → F) →ₗ[F] (Fin N → F) :=
      { toFun := fun v j ↦ if hj : j.val < N₀ then v ⟨j.val, hj⟩ else 0
        map_add' := fun u v ↦ by ext j; by_cases hj : j.val < N₀ <;> simp [hj]
        map_smul' := fun c v ↦ by ext j; by_cases hj : j.val < N₀ <;> simp [hj] }
    have hB₁ : IsTIndependent F 2 B₁.row := by
      have hpad_inj : Function.Injective pad := fun u v huv ↦ by
        ext j; simpa [pad, j.isLt] using congrFun huv ⟨j.val, lt_of_lt_of_le j.isLt hN₀N⟩
      rw [show B₁.row = pad ∘ B₀.row from by ext i j; rfl]
      exact ⟨hB₀.nonempty_embedding, fun emb ↦
        (hB₀.linearIndependent_comp emb).map' pad (LinearMap.ker_eq_bot.mpr hpad_inj)⟩
    exact existsAbelianRCFD_of_tIndependent_row_of_card_eq hcard hL
      (hA₀.comp_embedding (Fin.castLEEmb hk_MN₀) (by simpa using hk2))
      (hB₁.comp_embedding (Fin.castLEEmb hk_MN₀) (by simpa using hk2))

/-- **Theorem 5 (, repaired equivalence)**: For `2 ≤ M ≤ N`, prime power
`q`, and `2 ≤ k`, `ExistsRCFD k (q^M) (q^N) q 2` holds iff `k ≤ M + N`,
`k ≤ (q^M - 1) / (q - 1)`, and `(k, M, N, q) ≠ (3, 2, 2, 2)`. -/
theorem existsRCFD_pow_two_iff {q M N k : ℕ} (hq : IsPrimePow q) (hM : 2 ≤ M) (hMN : M ≤ N)
    (hk2 : 2 ≤ k) :
    ExistsRCFD k (q ^ M) (q ^ N) q 2 ↔
      k ≤ M + N ∧ k ≤ (q ^ M - 1) / (q - 1) ∧ (k, M, N, q) ≠ (3, 2, 2, 2) := by
  refine ⟨fun h ↦ ⟨?_, ExistsRCFD.degree_le_div_two hq.two_le h, ?_⟩, fun ⟨h1, h2, h3⟩ ↦
    (existsAbelianRCFD_pow_two hq hM hMN hk2 h1 h2 h3).existsRCFD⟩
  · have hdvd : q ^ k ∣ q ^ (M + N) := by
      simpa [pow_add] using (ExistsRCFD.isAdmissible h).triviality.2.2.1
    exact (Nat.pow_dvd_pow_iff_le_right hq.two_le).mp hdvd
  · intro heq; rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩; rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
    exact not_existsRCFD_three_four_four_mul_odd (b := 1) (by decide) h

/-- **Erratum 6 counterexample**: At `(k, M, N, q) = (3, 2, 3, 2)`, the unguarded exclusion
`(k, M, q) ≠ (3, 2, 2)` in Theorem 5 (, `lines 611–612`) fails, whereas
an abelian $I_3(4, 8, 2, 2)$ design exists. -/
theorem erratum_biggerthanelvis_counterexample :
    (3, 2, 2) = (3, 2, 2) ∧ ExistsAbelianRCFD 3 (2 ^ 2) (2 ^ 3) 2 2 ∧
      ExistsRCFD 3 (2 ^ 2) (2 ^ 3) 2 2 := by
  have hab : ExistsAbelianRCFD 3 (2 ^ 2) (2 ^ 3) 2 2 :=
    existsAbelianRCFD_pow_two (by decide : IsPrimePow 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨rfl, hab, hab.existsRCFD⟩

/-- **Corollary 3 (repaired, `lines 618–622`)**: Given `1 ≤ α` prime powers `q : Fin α → ℕ`
(ordered monotonically `q 0 ≤ ... ≤ q (α - 1)`), `2 ≤ M ≤ N`, and `2 ≤ k` with
`k ≤ M + N`, `k ≤ (q 0 ^ M - 1) / (q 0 - 1)`, and `(k, M, N, q 0) ≠ (3, 2, 2, 2)`, there exists
a composite design $I_k(Q^M, Q^N, Q, 2)$ where $Q = \prod_i q_i$. -/
theorem existsRCFD_prod_primePow_two {α : ℕ} (hα : 1 ≤ α) {q : Fin α → ℕ}
    (hq : ∀ i : Fin α, IsPrimePow (q i))
    (hmono : Monotone q) {M N k : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) (hk2 : 2 ≤ k)
    (hk_sum : k ≤ M + N) (hk_div : k ≤ (q ⟨0, hα⟩ ^ M - 1) / (q ⟨0, hα⟩ - 1))
    (hne : (k, M, N, q ⟨0, hα⟩) ≠ (3, 2, 2, 2)) :
    ExistsRCFD k ((∏ i : Fin α, q i) ^ M) ((∏ i : Fin α, q i) ^ N) (∏ i : Fin α, q i) 2 := by
  have : NeZero α := ⟨by omega⟩
  have hsingle : ∀ i : Fin α, ExistsRCFD k (q i ^ M) (q i ^ N) (q i) 2 := fun i ↦ by
    have h0i : q ⟨0, hα⟩ ≤ q i := hmono (Fin.le_def.mpr (Nat.zero_le i.val))
    have hdiv_i := le_trans hk_div (geom_div_mono_left (hq ⟨0, hα⟩).two_le h0i)
    have hne_i : (k, M, N, q i) ≠ (3, 2, 2, 2) := fun heq ↦ hne (by
      rcases Prod.mk.inj heq with ⟨hk3, hrest⟩; rcases Prod.mk.inj hrest with ⟨hM2, hrest2⟩
      rcases Prod.mk.inj hrest2 with ⟨hN2, hqi2⟩
      have h2 := (hq ⟨0, hα⟩).two_le; have hq02 : q ⟨0, hα⟩ = 2 := by omega
      rw [hk3, hM2, hN2, hq02])
    exact (existsRCFD_pow_two_iff (hq i) hM hMN hk2).mpr ⟨hk_sum, hdiv_i, hne_i⟩
  clear hne hk_div hmono
  suffices hfin : ∀ (m : ℕ) (hm : 1 ≤ m) (f : Fin m → ℕ),
      (∀ i, ExistsRCFD k (f i ^ M) (f i ^ N) (f i) 2) →
      ExistsRCFD k ((∏ i, f i) ^ M) ((∏ i, f i) ^ N) (∏ i, f i) 2 from hfin α hα q hsingle
  intro m hm; induction m with
  | zero => omega
  | succ m ih =>
    intro f hf; rcases eq_or_lt_of_le hm with h1 | hgt
    · obtain rfl : m = 0 := by omega
      simpa using hf 0
    · have hprod := ExistsRCFD.mul
        (ih (by omega) (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)) (hf (Fin.last m))
      rw [Fin.prod_univ_castSucc, mul_pow, mul_pow]; exact hprod

/-- **Erratum 7 counterexample**: At `α = 1`, `q = ![2]` (`q 0 = 2 ≠ 4`), `M = 2`, `N = 2`,
`k = 3`, all printed hypotheses of Corollary 3 (`lines 618–622`) hold, yet
`¬ ExistsRCFD 3 ((∏ i, q i) ^ 2) ((∏ i, q i) ^ 2) (∏ i, q i) 2`. -/
theorem erratum_cor3_counterexample :
    ∃ (q : Fin 1 → ℕ),
      (∀ i, IsPrimePow (q i)) ∧ (Pairwise fun i j ↦ Nat.Coprime (q i) (q j)) ∧ Monotone q ∧
        q 0 ≠ 4 ∧ 2 ≤ 2 ∧ (2 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 3 ∧ (3 : ℕ) ≤ 2 + 2 ∧
        3 ≤ (q 0 ^ 2 - 1) / (q 0 - 1) ∧
        3 ≤ (q 0 ^ 2 - 1) / ((∏ i, q i) - 1) ∧
        ¬ ExistsRCFD 3 ((∏ i, q i) ^ 2) ((∏ i, q i) ^ 2) (∏ i, q i) 2 := by
  refine ⟨![2], fun i ↦ by fin_cases i; decide,
    fun i j h ↦ by fin_cases i; fin_cases j; exact (h rfl).elim,
    fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  simpa using not_existsRCFD_three_four_four_mul_odd (b := 1) (by decide)

end Theorem5AndCorollary3

end Papers.arxiv_2207_02397
