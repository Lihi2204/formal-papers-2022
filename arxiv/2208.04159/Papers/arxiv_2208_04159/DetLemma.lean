module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningning Wang, Guodong Li, Sihuang Hu, Min
   Ye, "Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes",
   arXiv:2208.04159 (v1), https://arxiv.org/abs/2208.04159, DOI:
   https://doi.org/10.1109/TIT.2023.3238759. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04159.QbarDefs

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Determinant Lemma for the $\overline{Q}$ Matrix in the $(n, k)$-MSR Code Construction

This module proves the explicit polynomial determinant factorization
`Papers.arxiv_2208_04159.det_qbarPoly` for $z_1 = k + 2$ and the characteristic-free
invertibility theorems for `Lemma \ref{lm:det}` of `arXiv:2208.04159v1`.

## Main declarations

* **Explicit polynomial determinant (`z₁ = k + 2`)**:
  `Papers.arxiv_2208_04159.det_qbarPoly`.
* **Characteristic-free invertibility**:
  `Papers.arxiv_2208_04159.det_qbarMatrix_ne_zero`,
  `Papers.arxiv_2208_04159.det_qbarMatrix_ne_zero_of_injective`,
  `Papers.arxiv_2208_04159.det_qbarMatrix_reindex_ne_zero`,
  `Papers.arxiv_2208_04159.eq_zero_of_qbarMatrix_mulVec_eq_zero`.

## Source correspondence

* `main.tex` (`arXiv:2208.04159v1`):
  - , , , ,
    , : `Papers.arxiv_2208_04159.det_qbarPoly`,
    `Papers.arxiv_2208_04159.det_qbarMatrix_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04159

open scoped Matrix

/-! ### Explicit polynomial determinant formula for `z₁ = k + 2` -/

section PolynomialDeterminant

private abbrev QbarCol (z₁ : ℕ) : Type := (Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))

private lemma det_mul_one_add_of_block {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M N : Matrix ι ι R) (S : Finset ι) (hN : ∀ r c, N r c ≠ 0 → r ∉ S ∧ c ∈ S) :
    (M * (1 + N)).det = M.det := by
  classical
  rw [Matrix.det_mul]
  have htri : (1 + N).det = 1 := by
    rw [Matrix.twoBlockTriangular_det (1 + N) (fun x ↦ x ∉ S)]
    · have h1 : (1 + N).toSquareBlockProp (fun x ↦ x ∉ S) = 1 := by
        ext r c
        have hrc : N r.1 c.1 = 0 := by
          by_contra hnz
          exact c.2 (hN r.1 c.1 hnz).2
        by_cases heq : r = c
        · subst heq; simp [Matrix.toSquareBlockProp, hrc]
        · simp [Matrix.toSquareBlockProp, hrc, heq, Subtype.val_injective.ne heq]
      have h2 : (1 + N).toSquareBlockProp (fun x ↦ ¬ x ∉ S) = 1 := by
        ext r c
        have hrc : N r.1 c.1 = 0 := by
          by_contra hnz
          exact r.2 (hN r.1 c.1 hnz).1
        by_cases heq : r = c
        · subst heq; simp [Matrix.toSquareBlockProp, hrc]
        · simp [Matrix.toSquareBlockProp, hrc, heq, Subtype.val_injective.ne heq]
      rw [h1, h2, Matrix.det_one, Matrix.det_one, mul_one]
    · intro r hr c hc
      have hrc : N r c = 0 := by
        by_contra hnz
        exact hr (hN r c hnz).1
      have hne : r ≠ c := fun h ↦ hr (h ▸ hc)
      simp [hne, hrc]
  rw [htri, mul_one]

private lemma ring_ite_cancel {R : Type*} [CommRing R] {P₁ P₂ Q₁ Q₂ : Prop}
    [Decidable P₁] [Decidable P₂] [Decidable Q₁] [Decidable Q₂] (V g₁ g₂ : R) :
    ((if P₁ then V else 0) + (if P₂ then g₁ * V else 0)) +
      g₂ * ((if Q₁ then V else 0) + (if Q₂ then g₁ * V else 0)) -
      ((if P₁ then V else 0) + (if Q₁ then g₂ * V else 0)) -
      g₁ * ((if P₂ then V else 0) + (if Q₂ then g₂ * V else 0)) = 0 := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> by_cases h3 : Q₁ <;> by_cases h4 : Q₂ <;>
    simp [h1, h2, h3, h4] <;> ring

private lemma eq_of_le_of_sum_eq {α : Type*} (s : Finset α) (f : α → ℕ) (c : ℕ)
    (hle : ∀ x ∈ s, f x ≤ c) (hsum : ∑ x ∈ s, f x = s.card * c) {x : α} (hx : x ∈ s) :
    f x = c := by
  by_contra hne
  have hlt : f x < c := lt_of_le_of_ne (hle x hx) hne
  have hsum_lt : ∑ y ∈ s, f y < ∑ _y ∈ s, c :=
    Finset.sum_lt_sum (fun y hy ↦ hle y hy) ⟨x, hx, hlt⟩
  rw [Finset.sum_const, smul_eq_mul] at hsum_lt
  omega

private lemma degreeOf_qbarSquarePoly_inl_le (k : ℕ) (i : Fin (k + 2)) (u : Bool) :
    (qbarSquarePoly (k + 2)).det.degreeOf (Sum.inl (i, u)) ≤ (k + 1) * 2 ^ (k + 1) := by
  let d : QbarCol (k + 2) → ℕ := fun c ↦ if c.1 = (i, u) then k + 1 else 0
  have hle : (qbarSquarePoly (k + 2)).det.degreeOf (Sum.inl (i, u)) ≤ ∑ c, d c := by
    refine degreeOf_det_le (qbarSquarePoly (k + 2)) (Sum.inl (i, u)) d fun r c ↦ ?_
    rcases c with ⟨⟨i', u'⟩, b'⟩
    simp only [qbarSquarePoly_apply, qbarPoly_apply]
    rcases (qbarRowEquiv (k + 2)).symm r with ⟨a, rowDeg⟩
    rw [qbarMatrix_apply_succ]
    have hdeg_pow :
        (MvPolynomial.X (Sum.inl (i', u')) ^ (rowDeg : ℕ) :
          MvPolynomial (QbarVar (k + 2)) ℤ).degreeOf (Sum.inl (i, u)) ≤
          if (i', u') = (i, u) then k + 1 else 0 := by
      refine (MvPolynomial.degreeOf_pow_le _ _ _).trans ?_
      by_cases hiu : (i', u') = (i, u)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hiu
        simp only [MvPolynomial.degreeOf_X_self, mul_one, ↓reduceIte]
        omega
      · have hne : (Sum.inl (i, u) : QbarVar (k + 2)) ≠ Sum.inl (i', u') := fun h ↦
          hiu (Sum.inl.inj h).symm
        simp only [MvPolynomial.degreeOf_X_of_ne hne, mul_zero, hiu, ↓reduceIte, le_refl]
    split_ifs with h1 h2
    · exact hdeg_pow
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      rw [MvPolynomial.degreeOf_X_of_ne Sum.inl_ne_inr, zero_add]
      exact hdeg_pow
    · exact Nat.zero_le _
  refine hle.trans_eq ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, u)]
  · simp [d, Nat.mul_comm]
  · intro p _ hp
    simp [d, hp]
  · intro hi
    exact absurd (Finset.mem_univ (i, u)) hi

private lemma degreeOf_qbarSquarePoly_inr_le (k : ℕ) (i : Fin (k + 2)) (u : Bool) :
    (qbarSquarePoly (k + 2)).det.degreeOf (Sum.inr (i, u)) ≤ 2 ^ (k + 1) := by
  let d : QbarCol (k + 2) → ℕ := fun c ↦ if c.1 = (i, u) then 1 else 0
  have hle : (qbarSquarePoly (k + 2)).det.degreeOf (Sum.inr (i, u)) ≤ ∑ c, d c := by
    refine degreeOf_det_le (qbarSquarePoly (k + 2)) (Sum.inr (i, u)) d fun r c ↦ ?_
    rcases c with ⟨⟨i', u'⟩, b'⟩
    simp only [qbarSquarePoly_apply, qbarPoly_apply]
    rcases (qbarRowEquiv (k + 2)).symm r with ⟨a, rowDeg⟩
    rw [qbarMatrix_apply_succ]
    have hdeg_pow :
        (MvPolynomial.X (Sum.inl (i', u')) ^ (rowDeg : ℕ) :
          MvPolynomial (QbarVar (k + 2)) ℤ).degreeOf (Sum.inr (i, u)) = 0 := by
      refine Nat.le_zero.mp ((MvPolynomial.degreeOf_pow_le _ _ _).trans ?_)
      simp [MvPolynomial.degreeOf_X_of_ne Sum.inr_ne_inl]
    split_ifs with h1 h2
    · simp [hdeg_pow]
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      rw [vandermondeCol_apply, hdeg_pow, add_zero]
      by_cases hiu : (i', u') = (i, u)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hiu
        simp [d]
      · have hne : (Sum.inr (i, u) : QbarVar (k + 2)) ≠ Sum.inr (i', u') := fun h ↦
          hiu (Sum.inr.inj h).symm
        simp [d, hiu, MvPolynomial.degreeOf_X_of_ne hne]
    · exact Nat.zero_le _
  refine hle.trans_eq ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, u)]
  · simp [d]
  · intro p _ hp
    simp [d, hp]
  · intro hi
    exact absurd (Finset.mem_univ (i, u)) hi

private lemma card_filter_msrBitAt_false (k : ℕ) (j' : Fin (k + 1)) :
    (Finset.univ.filter fun b : Fin (2 ^ (k + 1)) ↦ msrBitAt (k + 1) b j' = false).card =
      2 ^ k := by
  let S := Finset.univ.filter fun b : Fin (2 ^ (k + 1)) ↦ msrBitAt (k + 1) b j' = false
  let e : S ≃ Fin (2 ^ k) :=
    { toFun := fun b ↦ msrDropBitAt k j' b.1
      invFun := fun c ↦ ⟨msrInsertBitAt k j' false c, by simp [S]⟩
      left_inv := fun b ↦ Subtype.ext
        (msrInsertBitAt_msrDropBitAt_of_eq (Finset.mem_filter.mp b.2).2)
      right_inv := fun c ↦ msrDropBitAt_msrInsertBitAt k j' false c }
  rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_fin]

private lemma X_sub_X_inl_pow_dvd_det (k : ℕ) {i j : Fin (k + 2)} (hij : i < j)
    (u₁ u₂ : Bool) :
    (MvPolynomial.X (Sum.inl (i, u₁)) - MvPolynomial.X (Sum.inl (j, u₂)) :
      MvPolynomial (QbarVar (k + 2)) ℤ) ^ (2 ^ k) ∣ (qbarSquarePoly (k + 2)).det := by
  classical
  let j' : Fin (k + 1) := j.pred (Fin.ne_zero_of_lt hij)
  let i' : Fin (k + 1) := i.castPred (Fin.ne_last_of_lt hij)
  let S : Finset (QbarCol (k + 2)) :=
    Finset.univ.filter fun col ↦ col.1 = (i, u₁) ∧ msrBitAt (k + 1) col.2 j' = false
  let N : Matrix (QbarCol (k + 2)) (QbarCol (k + 2)) (MvPolynomial (QbarVar (k + 2)) ℤ) :=
    fun r col ↦
      if col ∈ S then
        let c := msrDropBitAt k j' col.2
        if r = ((i, u₁), msrInsertBitAt k j' true c) then MvPolynomial.X (Sum.inr (j, u₂))
        else if r = ((j, u₂), msrInsertBitAt k i' false c) then -1
        else if r = ((j, u₂), msrInsertBitAt k i' true c) then -MvPolynomial.X (Sum.inr (i, u₁))
        else 0
      else 0
  have hN : ∀ r col, N r col ≠ 0 → r ∉ S ∧ col ∈ S := by
    intro r col hnz
    dsimp [N] at hnz
    split_ifs at hnz with hcol h1 h2 h3
    · refine ⟨fun hr ↦ ?_, hcol⟩
      have hbit := (Finset.mem_filter.mp hr).2.2
      rw [h1] at hbit
      simp at hbit
    · exact ⟨fun hr ↦ hij.ne (congrArg Prod.fst (h2 ▸ (Finset.mem_filter.mp hr).2.1)).symm, hcol⟩
    · exact ⟨fun hr ↦ hij.ne (congrArg Prod.fst (h3 ▸ (Finset.mem_filter.mp hr).2.1)).symm, hcol⟩
    · exact absurd rfl hnz
    · exact absurd rfl hnz
  have hdet_eq : (qbarSquarePoly (k + 2) * (1 + N)).det = (qbarSquarePoly (k + 2)).det :=
    det_mul_one_add_of_block (qbarSquarePoly (k + 2)) N S hN
  have hScard : S.card = 2 ^ k := by
    let e : S ≃ Finset.univ.filter
        (fun b : Fin (2 ^ (k + 1)) ↦ msrBitAt (k + 1) b j' = false) :=
      { toFun := fun col ↦ ⟨col.1.2, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp col.2).2.2⟩⟩
        invFun := fun b ↦ ⟨((i, u₁), b.1), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp b.2).2⟩⟩
        left_inv := fun col ↦ Subtype.ext (Prod.ext (Finset.mem_filter.mp col.2).2.1.symm rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_coe]
    exact card_filter_msrBitAt_false k j'
  rw [← hdet_eq, ← hScard]
  refine X_sub_X_pow_dvd_det_of_cols S (qbarSquarePoly (k + 2) * (1 + N)) fun col hcol r ↦ ?_
  rcases col with ⟨⟨ic, uc⟩, b⟩
  obtain ⟨hcol_iu, hb⟩ := (Finset.mem_filter.mp hcol).2
  have hic : ic = i := congrArg Prod.fst hcol_iu
  have huc : uc = u₁ := congrArg Prod.snd hcol_iu
  subst ic
  subst uc
  let c := msrDropBitAt k j' b
  have hb_eq : msrInsertBitAt k j' false c = b := msrInsertBitAt_msrDropBitAt_of_eq hb
  let col1 : QbarCol (k + 2) := ((i, u₁), msrInsertBitAt k j' true c)
  let col2 : QbarCol (k + 2) := ((j, u₂), msrInsertBitAt k i' false c)
  let col3 : QbarCol (k + 2) := ((j, u₂), msrInsertBitAt k i' true c)
  have h12 : col1 ≠ col2 := fun h ↦ hij.ne (congrArg (fun x ↦ x.1.1) h)
  have h13 : col1 ≠ col3 := fun h ↦ hij.ne (congrArg (fun x ↦ x.1.1) h)
  have h23 : col2 ≠ col3 := fun h ↦ by
    have hs := congrArg (fun x ↦ msrBitAt (k + 1) x.2 i') h
    simp [col2, col3] at hs
  have hmul : (qbarSquarePoly (k + 2) * (1 + N)) r ((i, u₁), b) =
      qbarSquarePoly (k + 2) r ((i, u₁), b) +
        MvPolynomial.X (Sum.inr (j, u₂)) * qbarSquarePoly (k + 2) r col1 -
        qbarSquarePoly (k + 2) r col2 -
        MvPolynomial.X (Sum.inr (i, u₁)) * qbarSquarePoly (k + 2) r col3 := by
    rw [Matrix.mul_apply]
    have hN_at : ∀ x, N x ((i, u₁), b) =
        (if x = col1 then MvPolynomial.X (Sum.inr (j, u₂)) else 0) +
        (if x = col2 then -1 else 0) +
        (if x = col3 then -MvPolynomial.X (Sum.inr (i, u₁)) else 0) := fun x ↦ by
      dsimp [N]
      rw [ite_eq_left hcol]
      change (if x = col1 then MvPolynomial.X (Sum.inr (j, u₂)) else if x = col2 then -1
        else if x = col3 then -MvPolynomial.X (Sum.inr (i, u₁)) else 0) = _
      by_cases hx1 : x = col1
      · rw [ite_eq_left hx1, ite_eq_left hx1, ite_eq_right (hx1 ▸ h12), ite_eq_right (hx1 ▸ h13)]
        ring
      · rw [ite_eq_right hx1, ite_eq_right hx1]
        by_cases hx2 : x = col2
        · rw [ite_eq_left hx2, ite_eq_left hx2, ite_eq_right (hx2 ▸ h23)]; ring
        · rw [ite_eq_right hx2, ite_eq_right hx2]
          by_cases hx3 : x = col3
          · subst hx3; simp
          · rw [ite_eq_right hx3]; ring
    have hterm : ∀ x, qbarSquarePoly (k + 2) r x * (1 + N) x ((i, u₁), b) =
        (if x = ((i, u₁), b) then qbarSquarePoly (k + 2) r x else 0) +
        (if x = col1 then qbarSquarePoly (k + 2) r x * MvPolynomial.X (Sum.inr (j, u₂)) else 0) +
        (if x = col2 then -qbarSquarePoly (k + 2) r x else 0) +
        (if x = col3 then -(qbarSquarePoly (k + 2) r x * MvPolynomial.X (Sum.inr (i, u₁)))
          else 0) := fun x ↦ by
      simp only [Matrix.add_apply, Matrix.one_apply, hN_at x, mul_add, mul_ite, mul_zero,
        mul_one, mul_neg]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have huv : (Sum.inl (i, u₁) : QbarVar (k + 2)) ≠ Sum.inl (j, u₂) := fun h ↦
    hij.ne (congrArg Prod.fst (Sum.inl.inj h))
  rw [hmul, X_sub_X_dvd_iff huv]
  let subst : QbarVar (k + 2) → MvPolynomial (QbarVar (k + 2)) ℤ :=
    Function.update MvPolynomial.X (Sum.inl (i, u₁)) (MvPolynomial.X (Sum.inl (j, u₂)))
  let ψ := MvPolynomial.aeval (R := ℤ) subst
  change ψ _ = 0
  simp only [qbarSquarePoly_apply, qbarPoly_apply]
  rcases (qbarRowEquiv (k + 2)).symm r with ⟨a, rowDeg⟩
  dsimp only [col1, col2, col3]
  simp only [qbarMatrix_apply_succ, vandermondeCol_apply]
  have ha00 : msrInsertBitAt (k + 1) i false b =
      msrInsertBitAt (k + 1) j false (msrInsertBitAt k i' false c) := by
    conv_lhs => rw [← hb_eq]
    exact msrInsertBitAt_comm hij false false c
  have ha10 : msrInsertBitAt (k + 1) i true b =
      msrInsertBitAt (k + 1) j false (msrInsertBitAt k i' true c) := by
    conv_lhs => rw [← hb_eq]
    exact msrInsertBitAt_comm hij true false c
  have ha01 : msrInsertBitAt (k + 1) i false (msrInsertBitAt k j' true c) =
      msrInsertBitAt (k + 1) j true (msrInsertBitAt k i' false c) :=
    msrInsertBitAt_comm hij false true c
  have ha11 : msrInsertBitAt (k + 1) i true (msrInsertBitAt k j' true c) =
      msrInsertBitAt (k + 1) j true (msrInsertBitAt k i' true c) :=
    msrInsertBitAt_comm hij true true c
  have hsplit_insert : ∀ (a : Fin (2 ^ (k + 2))) (i' : Fin (k + 2)) (b' : Fin (2 ^ (k + 1)))
      (A B : MvPolynomial (QbarVar (k + 2)) ℤ),
      (if a = msrInsertBitAt (k + 1) i' false b' then A
       else if a = msrInsertBitAt (k + 1) i' true b' then B else 0) =
      (if a = msrInsertBitAt (k + 1) i' false b' then A else 0) +
        (if a = msrInsertBitAt (k + 1) i' true b' then B else 0) := fun a i' b' A B ↦ by
    by_cases h1 : a = msrInsertBitAt (k + 1) i' false b'
    · have h2 : a ≠ msrInsertBitAt (k + 1) i' true b' := fun h ↦ by
        have := h1.symm.trans h; simp at this
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, add_zero]
    · rw [ite_eq_right h1, ite_eq_right h1, zero_add]
  rw [hsplit_insert, hsplit_insert, hsplit_insert, hsplit_insert, ha00, ha10, ha01, ha11]
  have hψ_lam : ψ (MvPolynomial.X (Sum.inl (i, u₁))) = MvPolynomial.X (Sum.inl (j, u₂)) := by
    simp [ψ, subst]
  have hψ_lam_j : ψ (MvPolynomial.X (Sum.inl (j, u₂))) = MvPolynomial.X (Sum.inl (j, u₂)) := by
    have hne : (Sum.inl (j, u₂) : QbarVar (k + 2)) ≠ Sum.inl (i, u₁) := fun h ↦
      hij.ne (congrArg Prod.fst (Sum.inl.inj h)).symm
    simp [ψ, subst, Function.update_of_ne hne]
  have hψ_gi : ψ (MvPolynomial.X (Sum.inr (i, u₁))) = MvPolynomial.X (Sum.inr (i, u₁)) := by
    simp [ψ, subst, Function.update_of_ne]
  have hψ_gj : ψ (MvPolynomial.X (Sum.inr (j, u₂))) = MvPolynomial.X (Sum.inr (j, u₂)) := by
    simp [ψ, subst, Function.update_of_ne]
  simp only [map_sub, map_add, map_mul, map_pow, apply_ite ψ, map_zero, hψ_lam, hψ_lam_j,
    hψ_gi, hψ_gj]
  exact ring_ite_cancel _ _ _

private noncomputable def h1Poly (k : ℕ) : MvPolynomial (QbarVar (k + 2)) ℤ :=
  ∏ p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 }, ∏ u₁ : Bool, ∏ u₂ : Bool,
    (MvPolynomial.X (Sum.inl (p.1.1, u₁)) - MvPolynomial.X (Sum.inl (p.1.2, u₂))) ^ (2 ^ k)

private lemma h1Poly_eq_prod_triple (k : ℕ) :
    h1Poly k =
      ∏ t : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 } × Bool × Bool,
        (MvPolynomial.X (Sum.inl (t.1.1.1, t.2.1)) -
          MvPolynomial.X (Sum.inl (t.1.1.2, t.2.2))) ^ (2 ^ k) := by
  unfold h1Poly
  simp_rw [Fintype.prod_prod_type]

private lemma h1Poly_ne_zero (k : ℕ) : h1Poly k ≠ 0 := by
  rw [h1Poly_eq_prod_triple, Finset.prod_ne_zero_iff]
  intro t _
  refine pow_ne_zero _ (X_sub_X_ne_zero fun h ↦ t.1.2.ne (congrArg Prod.fst (Sum.inl.inj h)))

private lemma h1Poly_dvd_det (k : ℕ) : h1Poly k ∣ (qbarSquarePoly (k + 2)).det := by
  classical
  rw [h1Poly_eq_prod_triple]
  let ι := { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 } × Bool × Bool
  let s : Finset ι := Finset.univ
  let D := (qbarSquarePoly (k + 2)).det
  have h : (∏ t ∈ s, (MvPolynomial.X (Sum.inl (t.1.1.1, t.2.1)) -
      MvPolynomial.X (Sum.inl (t.1.1.2, t.2.2)) :
      MvPolynomial (QbarVar (k + 2)) ℤ) ^ (2 ^ k)) ∣ D := by
    refine prod_X_sub_X_pow_dvd s
      (fun t ↦ Sum.inl (t.1.1.1, t.2.1)) (fun t ↦ Sum.inl (t.1.1.2, t.2.2))
      (fun _ ↦ 2 ^ k) D ?_ ?_ (fun t _ ↦ X_sub_X_inl_pow_dvd_det k t.1.2 t.2.1 t.2.2)
    · intro t _ h
      exact t.1.2.ne (congrArg Prod.fst (Sum.inl.inj h))
    · intro t₁ _ t₂ _ heq
      dsimp only at heq
      have hmem : (Sum.inl (t₁.1.1.1, t₁.2.1) : QbarVar (k + 2)) ∈
          ({Sum.inl (t₂.1.1.1, t₂.2.1), Sum.inl (t₂.1.1.2, t₂.2.2)} : Set (QbarVar (k + 2))) := by
        rw [← heq]
        exact Set.mem_insert _ _
      have hmem' : (Sum.inl (t₁.1.1.2, t₁.2.2) : QbarVar (k + 2)) ∈
          ({Sum.inl (t₂.1.1.1, t₂.2.1), Sum.inl (t₂.1.1.2, t₂.2.2)} : Set (QbarVar (k + 2))) := by
        rw [← heq]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      rcases Set.mem_insert_iff.mp hmem with h1 | h2
      · obtain ⟨hi, hu₁⟩ := Prod.mk.inj (Sum.inl.inj h1)
        rcases Set.mem_insert_iff.mp hmem' with h3 | h4
        · obtain ⟨hj, _⟩ := Prod.mk.inj (Sum.inl.inj h3)
          exact absurd (hi.trans hj.symm) t₁.1.2.ne
        · obtain ⟨hj, hu₂⟩ := Prod.mk.inj (Sum.inl.inj (Set.mem_singleton_iff.mp h4))
          exact Prod.ext (Subtype.ext (Prod.ext hi hj)) (Prod.ext hu₁ hu₂)
      · obtain ⟨hi, _⟩ := Prod.mk.inj (Sum.inl.inj (Set.mem_singleton_iff.mp h2))
        rcases Set.mem_insert_iff.mp hmem' with h3 | h4
        · obtain ⟨hj, _⟩ := Prod.mk.inj (Sum.inl.inj h3)
          exact absurd t₂.1.2 (lt_asymm (by rw [← hi, ← hj]; exact t₁.1.2))
        · obtain ⟨hj, _⟩ := Prod.mk.inj (Sum.inl.inj (Set.mem_singleton_iff.mp h4))
          exact absurd (hi.trans hj.symm) t₁.1.2.ne
  exact h

private lemma card_fin_gt (n : ℕ) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ i < j).card = n - (i.1 + 1) := by
  let S := Finset.univ.filter fun j : Fin n ↦ i < j
  let e : S ≃ Fin (n - (i.1 + 1)) :=
    { toFun := fun j ↦ ⟨j.1.1 - (i.1 + 1), by
        have hj : i < j.1 := (Finset.mem_filter.mp j.2).2; omega⟩
      invFun := fun t ↦ ⟨⟨i.1 + 1 + t.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩⟩
      left_inv := fun j ↦ Subtype.ext (Fin.ext (by
        have hj : i.1 < j.1.1 := (Finset.mem_filter.mp j.2).2; dsimp; omega))
      right_inv := fun t ↦ Fin.ext (by dsimp; omega) }
  rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_fin]

private lemma card_fin_lt (n : ℕ) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ j < i).card = i.1 := by
  let S := Finset.univ.filter fun j : Fin n ↦ j < i
  let e : S ≃ Fin i.1 :=
    { toFun := fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
      invFun := fun t ↦ ⟨⟨t.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr t.2⟩⟩
      left_inv := fun j ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun t ↦ Fin.ext rfl }
  rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_fin]

private lemma card_filter_lt_fst_eq (k : ℕ) (i : Fin (k + 2)) :
    (Finset.univ.filter fun p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 } ↦
      p.1.1 = i).card = k + 1 - i.1 := by
  let S₁ := Finset.univ.filter
    fun p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 } ↦ p.1.1 = i
  let S₂ := Finset.univ.filter fun j : Fin (k + 2) ↦ i < j
  let e : S₁ ≃ S₂ :=
    { toFun := fun p ↦ ⟨p.1.1.2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.2).2 ▸ p.1.2⟩⟩
      invFun := fun j ↦ ⟨⟨(i, j.1), (Finset.mem_filter.mp j.2).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      left_inv := fun p ↦ Subtype.ext (Subtype.ext (Prod.ext (Finset.mem_filter.mp p.2).2.symm rfl))
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.card_coe S₁, Fintype.card_congr e, Fintype.card_coe, card_fin_gt]
  omega

private lemma card_filter_lt_snd_eq (k : ℕ) (i : Fin (k + 2)) :
    (Finset.univ.filter fun p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 } ↦
      p.1.2 = i).card = i.1 := by
  let S₁ := Finset.univ.filter
    fun p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 } ↦ p.1.2 = i
  let S₂ := Finset.univ.filter fun j : Fin (k + 2) ↦ j < i
  let e : S₁ ≃ S₂ :=
    { toFun := fun p ↦ ⟨p.1.1.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.2).2 ▸ p.1.2⟩⟩
      invFun := fun j ↦ ⟨⟨(j.1, i), (Finset.mem_filter.mp j.2).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      left_inv := fun p ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp p.2).2.symm))
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.card_coe S₁, Fintype.card_congr e, Fintype.card_coe, card_fin_lt]

private lemma degreeOf_h1Poly_inl (k : ℕ) (i : Fin (k + 2)) (u : Bool) :
    (h1Poly k).degreeOf (Sum.inl (i, u)) = (k + 1) * 2 ^ (k + 1) := by
  rw [h1Poly_eq_prod_triple, MvPolynomial.degreeOf_prod_eq]
  · have hterm : ∀ t : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 } × Bool × Bool,
        ((MvPolynomial.X (Sum.inl (t.1.1.1, t.2.1)) -
          MvPolynomial.X (Sum.inl (t.1.1.2, t.2.2)) :
          MvPolynomial (QbarVar (k + 2)) ℤ) ^ (2 ^ k)).degreeOf (Sum.inl (i, u)) =
          (if t.1.1.1 = i ∧ t.2.1 = u then 2 ^ k else 0) +
          (if t.1.1.2 = i ∧ t.2.2 = u then 2 ^ k else 0) := by
      intro t
      have hne_var : (Sum.inl (t.1.1.1, t.2.1) : QbarVar (k + 2)) ≠
          Sum.inl (t.1.1.2, t.2.2) := fun h ↦ t.1.2.ne (congrArg Prod.fst (Sum.inl.inj h))
      rw [MvPolynomial.degreeOf_pow_eq _ _ _ (X_sub_X_ne_zero hne_var)]
      by_cases hL : t.1.1.1 = i ∧ t.2.1 = u
      · have hR_ne : ¬ (t.1.1.2 = i ∧ t.2.2 = u) := fun hR ↦
          t.1.2.ne (hL.1.trans hR.1.symm)
        have heqL : (Sum.inl (i, u) : QbarVar (k + 2)) = Sum.inl (t.1.1.1, t.2.1) := by
          rw [hL.1, hL.2]
        rw [heqL, degreeOf_X_sub_X_left hne_var, mul_one,
          ite_eq_left hL, ite_eq_right hR_ne, add_zero]
      · by_cases hR : t.1.1.2 = i ∧ t.2.2 = u
        · have heqR : (Sum.inl (i, u) : QbarVar (k + 2)) = Sum.inl (t.1.1.2, t.2.2) := by
            rw [hR.1, hR.2]
          rw [heqR, degreeOf_X_sub_X_right hne_var, mul_one,
            ite_eq_right hL, ite_eq_left hR, zero_add]
        · have hne1 : (Sum.inl (i, u) : QbarVar (k + 2)) ≠ Sum.inl (t.1.1.1, t.2.1) := fun h ↦
            let ⟨h1, h2⟩ := Prod.ext_iff.mp (Sum.inl.inj h)
            hL ⟨h1.symm, h2.symm⟩
          have hne2 : (Sum.inl (i, u) : QbarVar (k + 2)) ≠ Sum.inl (t.1.1.2, t.2.2) := fun h ↦
            let ⟨h1, h2⟩ := Prod.ext_iff.mp (Sum.inl.inj h)
            hR ⟨h1.symm, h2.symm⟩
          rw [degreeOf_X_sub_X_of_ne hne1 hne2, mul_zero,
            ite_eq_right hL, ite_eq_right hR, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hLsum :
        (∑ t : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 } × Bool × Bool,
          if t.1.1.1 = i ∧ t.2.1 = u then 2 ^ k else 0) = (k + 1 - i.1) * 2 ^ (k + 1) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have h1 : ∀ p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 },
          ((if p.1.1 = i ∧ true = u then 2 ^ k else 0) +
           (if p.1.1 = i ∧ true = u then 2 ^ k else 0) +
           ((if p.1.1 = i ∧ false = u then 2 ^ k else 0) +
            (if p.1.1 = i ∧ false = u then 2 ^ k else 0))) =
          if p.1.1 = i then 2 ^ (k + 1) else 0 := fun p ↦ by
        cases u <;> by_cases hp : p.1.1 = i <;> simp [hp, pow_succ] <;> ring
      simp_rw [h1]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        card_filter_lt_fst_eq]
    have hRsum :
        (∑ t : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 } × Bool × Bool,
          if t.1.1.2 = i ∧ t.2.2 = u then 2 ^ k else 0) = i.1 * 2 ^ (k + 1) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have h1 : ∀ p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 },
          ((if p.1.2 = i ∧ true = u then 2 ^ k else 0) +
           (if p.1.2 = i ∧ false = u then 2 ^ k else 0) +
           ((if p.1.2 = i ∧ true = u then 2 ^ k else 0) +
            (if p.1.2 = i ∧ false = u then 2 ^ k else 0))) =
          if p.1.2 = i then 2 ^ (k + 1) else 0 := fun p ↦ by
        cases u <;> by_cases hp : p.1.2 = i <;> simp [hp, pow_succ] <;> ring
      simp_rw [h1]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        card_filter_lt_snd_eq]
    rw [hLsum, hRsum, ← add_mul, Nat.sub_add_cancel (by omega)]
  · intro t _
    exact pow_ne_zero _ (X_sub_X_ne_zero fun h ↦ t.1.2.ne (congrArg Prod.fst (Sum.inl.inj h)))

private lemma X_sub_X_inr_pow_dvd_of_det_eq (k : ℕ)
    {h₂ : MvPolynomial (QbarVar (k + 2)) ℤ}
    (hdet : (qbarSquarePoly (k + 2)).det = h1Poly k * h₂)
    (hdeg : ∀ j u, h₂.degreeOf (Sum.inl (j, u)) = 0) (i : Fin (k + 2)) :
    (MvPolynomial.X (Sum.inr (i, false)) - MvPolynomial.X (Sum.inr (i, true)) :
      MvPolynomial (QbarVar (k + 2)) ℤ) ^ (2 ^ (k + 1)) ∣ h₂ := by
  classical
  let subst : QbarVar (k + 2) → MvPolynomial (QbarVar (k + 2)) ℤ :=
    Function.update MvPolynomial.X (Sum.inl (i, true)) (MvPolynomial.X (Sum.inl (i, false)))
  let φ := MvPolynomial.aeval (R := ℤ) subst
  have hφ_h2 : φ h₂ = h₂ := aeval_update_X_eq_self_of_degreeOf_eq_zero (hdeg i true)
  have hφ_det : ((qbarSquarePoly (k + 2)).map φ).det = φ (h1Poly k) * h₂ := by
    have hmap : ((qbarSquarePoly (k + 2)).map φ).det = φ (qbarSquarePoly (k + 2)).det := by
      simpa using (RingHom.map_det φ.toRingHom (qbarSquarePoly (k + 2))).symm
    rw [hmap, hdet, map_mul, hφ_h2]
  let S : Finset (QbarCol (k + 2)) := Finset.univ.filter fun col ↦ col.1 = (i, false)
  let N : Matrix (QbarCol (k + 2)) (QbarCol (k + 2)) (MvPolynomial (QbarVar (k + 2)) ℤ) :=
    fun r col ↦ if col ∈ S ∧ r = ((i, true), col.2) then -1 else 0
  have hN : ∀ r col, N r col ≠ 0 → r ∉ S ∧ col ∈ S := by
    intro r col hnz
    dsimp [N] at hnz
    split_ifs at hnz with hcond
    · refine ⟨fun hr ↦ Bool.false_ne_true
        (congrArg Prod.snd ((Finset.mem_filter.mp hr).2.symm.trans (congrArg Prod.fst hcond.2))),
        hcond.1⟩
    · exact absurd rfl hnz
  have hdet_op : ((qbarSquarePoly (k + 2)).map φ * (1 + N)).det =
      ((qbarSquarePoly (k + 2)).map φ).det :=
    det_mul_one_add_of_block ((qbarSquarePoly (k + 2)).map φ) N S hN
  have hScard : S.card = 2 ^ (k + 1) := by
    let e : S ≃ Fin (2 ^ (k + 1)) :=
      { toFun := fun col ↦ col.1.2
        invFun := fun b ↦ ⟨((i, false), b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        left_inv := fun col ↦ Subtype.ext (Prod.ext (Finset.mem_filter.mp col.2).2.symm rfl)
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_fin]
  have hdvd_prod : (MvPolynomial.X (Sum.inr (i, false)) - MvPolynomial.X (Sum.inr (i, true)) :
      MvPolynomial (QbarVar (k + 2)) ℤ) ^ (2 ^ (k + 1)) ∣ φ (h1Poly k) * h₂ := by
    rw [← hφ_det, ← hdet_op, ← hScard]
    refine X_sub_X_pow_dvd_det_of_cols S ((qbarSquarePoly (k + 2)).map φ * (1 + N))
      fun col hcol r ↦ ?_
    rcases col with ⟨⟨ic, uc⟩, b⟩
    have hcol_eq : (ic, uc) = (i, false) := (Finset.mem_filter.mp hcol).2
    have hic : ic = i := congrArg Prod.fst hcol_eq
    have huc : uc = false := congrArg Prod.snd hcol_eq
    subst ic
    subst uc
    have hmul : ((qbarSquarePoly (k + 2)).map φ * (1 + N)) r ((i, false), b) =
        φ (qbarSquarePoly (k + 2) r ((i, false), b)) -
          φ (qbarSquarePoly (k + 2) r ((i, true), b)) := by
      rw [Matrix.mul_apply]
      have hterm : ∀ x, ((qbarSquarePoly (k + 2)).map φ) r x * (1 + N) x ((i, false), b) =
          (if x = ((i, false), b) then φ (qbarSquarePoly (k + 2) r x) else 0) +
          (if x = ((i, true), b) then -φ (qbarSquarePoly (k + 2) r x) else 0) := fun x ↦ by
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.map_apply]
        dsimp [N]
        by_cases hx1 : x = ((i, false), b)
        · have hx2 : x ≠ ((i, true), b) := fun h ↦
            Bool.false_ne_true (congrArg (fun p ↦ p.1.2) (hx1.symm.trans h))
          rw [ite_eq_left hx1, ite_eq_left hx1, ite_eq_right hx2,
            ite_eq_right (fun h ↦ hx2 h.2)]
          ring
        · rw [ite_eq_right hx1, ite_eq_right hx1]
          by_cases hx2 : x = ((i, true), b)
          · rw [ite_eq_left hx2, ite_eq_left ⟨hcol, hx2⟩]; ring
          · rw [ite_eq_right hx2, ite_eq_right (fun h ↦ hx2 h.2)]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [hmul]
    simp only [qbarSquarePoly_apply, qbarPoly_apply]
    rcases (qbarRowEquiv (k + 2)).symm r with ⟨a, rowDeg⟩
    rw [qbarMatrix_apply_succ, qbarMatrix_apply_succ]
    have hφ_lf : φ (MvPolynomial.X (Sum.inl (i, false))) = MvPolynomial.X (Sum.inl (i, false)) := by
      simp [φ, subst, Function.update_of_ne]
    have hφ_lt : φ (MvPolynomial.X (Sum.inl (i, true))) = MvPolynomial.X (Sum.inl (i, false)) := by
      simp [φ, subst]
    have hφ_gf : φ (MvPolynomial.X (Sum.inr (i, false))) = MvPolynomial.X (Sum.inr (i, false)) := by
      simp [φ, subst, Function.update_of_ne]
    have hφ_gt : φ (MvPolynomial.X (Sum.inr (i, true))) = MvPolynomial.X (Sum.inr (i, true)) := by
      simp [φ, subst, Function.update_of_ne]
    split_ifs
    · simp only [vandermondeCol_apply, map_pow, hφ_lf, hφ_lt, sub_self, dvd_zero]
    · simp only [vandermondeCol_apply, map_mul, map_pow, hφ_gf, hφ_lf, hφ_gt, hφ_lt]
      rw [show MvPolynomial.X (Sum.inr (i, false)) *
          MvPolynomial.X (Sum.inl (i, false)) ^ (rowDeg : ℕ) -
          MvPolynomial.X (Sum.inr (i, true)) *
            MvPolynomial.X (Sum.inl (i, false)) ^ (rowDeg : ℕ) =
          (MvPolynomial.X (Sum.inr (i, false)) - MvPolynomial.X (Sum.inr (i, true))) *
            MvPolynomial.X (Sum.inl (i, false)) ^ (rowDeg : ℕ) by ring]
      exact dvd_mul_right _ _
    · simp only [map_zero, sub_self, dvd_zero]
  have hφ_h1_ne : φ (h1Poly k) ≠ 0 := by
    rw [h1Poly_eq_prod_triple, map_prod, Finset.prod_ne_zero_iff]
    intro t _
    rw [map_pow, map_sub]
    refine pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ ?_)
    have hupd : ∀ j u, subst (Sum.inl (j, u)) = MvPolynomial.X (Sum.inl (j,
        if (j, u) = (i, true) then false else u)) := fun j u ↦ by
      dsimp [subst]
      by_cases he : (j, u) = (i, true)
      · have hj : j = i := congrArg Prod.fst he
        have hu : u = true := congrArg Prod.snd he
        rw [hj, hu]
        simp
      · have he' : (Sum.inl (j, u) : QbarVar (k + 2)) ≠ Sum.inl (i, true) := fun h' ↦
          he (Sum.inl.inj h')
        rw [Function.update_of_ne he', ite_eq_right he]
    simp only [φ, MvPolynomial.aeval_X, hupd] at h
    exact t.1.2.ne (congrArg Prod.fst (Sum.inl.inj (MvPolynomial.X_injective h)))
  have hφ_h1_deg : (φ (h1Poly k)).degreeOf (Sum.inr (i, false)) = 0 := by
    refine degreeOf_aeval_eq_zero subst (Sum.inr (i, false)) fun y hy ↦ ?_
    have hy_sub : y ∈ (h1Poly k).vars := hy
    rw [h1Poly_eq_prod_triple] at hy_sub
    have hy_mem : y ∈ Finset.univ.biUnion fun t :
        { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 } × Bool × Bool ↦
        ((MvPolynomial.X (Sum.inl (t.1.1.1, t.2.1)) -
          MvPolynomial.X (Sum.inl (t.1.1.2, t.2.2)) :
          MvPolynomial (QbarVar (k + 2)) ℤ) ^ (2 ^ k)).vars :=
      MvPolynomial.vars_prod _ hy_sub
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hy_mem
    obtain ⟨t, ht⟩ := hy_mem
    have hvars : ((MvPolynomial.X (Sum.inl (t.1.1.1, t.2.1)) -
        MvPolynomial.X (Sum.inl (t.1.1.2, t.2.2)) :
        MvPolynomial (QbarVar (k + 2)) ℤ) ^ (2 ^ k)).vars ⊆
        {Sum.inl (t.1.1.1, t.2.1), Sum.inl (t.1.1.2, t.2.2)} := by
      refine (MvPolynomial.vars_pow _ _).trans ((MvPolynomial.vars_sub_subset _).trans ?_)
      simp [MvPolynomial.vars_X]
    have hinl : ∃ j u, y = Sum.inl (j, u) := by
      rcases Finset.mem_insert.mp (hvars ht) with h1 | h2
      · exact ⟨t.1.1.1, t.2.1, h1⟩
      · exact ⟨t.1.1.2, t.2.2, Finset.mem_singleton.mp h2⟩
    obtain ⟨j, u, rfl⟩ := hinl
    dsimp [subst]
    by_cases he : (Sum.inl (j, u) : QbarVar (k + 2)) = Sum.inl (i, true)
    · rw [he, Function.update_self, MvPolynomial.degreeOf_X_of_ne Sum.inr_ne_inl]
    · rw [Function.update_of_ne he, MvPolynomial.degreeOf_X_of_ne Sum.inr_ne_inl]
  have hp_prime : Prime (MvPolynomial.X (Sum.inr (i, false)) -
      MvPolynomial.X (Sum.inr (i, true)) : MvPolynomial (QbarVar (k + 2)) ℤ) :=
    prime_X_sub_X (by simp)
  have hndvd : ¬ (MvPolynomial.X (Sum.inr (i, false)) - MvPolynomial.X (Sum.inr (i, true)) :
      MvPolynomial (QbarVar (k + 2)) ℤ) ∣ φ (h1Poly k) :=
    not_dvd_of_degreeOf_eq_zero (by simp) hφ_h1_ne hφ_h1_deg
  exact hp_prime.pow_dvd_of_dvd_mul_left (2 ^ (k + 1)) hndvd hdvd_prod

private noncomputable def h2BasePoly (k : ℕ) : MvPolynomial (QbarVar (k + 2)) ℤ :=
  ∏ i : Fin (k + 2),
    (MvPolynomial.X (Sum.inr (i, false)) - MvPolynomial.X (Sum.inr (i, true))) ^ (2 ^ (k + 1))

private lemma h2BasePoly_ne_zero (k : ℕ) : h2BasePoly k ≠ 0 := by
  unfold h2BasePoly
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (X_sub_X_ne_zero (by simp))

private lemma h2BasePoly_dvd_of_forall_dvd (k : ℕ) {p : MvPolynomial (QbarVar (k + 2)) ℤ}
    (hp : ∀ i : Fin (k + 2),
      (MvPolynomial.X (Sum.inr (i, false)) - MvPolynomial.X (Sum.inr (i, true)) :
        MvPolynomial (QbarVar (k + 2)) ℤ) ^ (2 ^ (k + 1)) ∣ p) :
    h2BasePoly k ∣ p := by
  unfold h2BasePoly
  refine prod_X_sub_X_pow_dvd Finset.univ
    (fun i ↦ Sum.inr (i, false)) (fun i ↦ Sum.inr (i, true)) (fun _ ↦ 2 ^ (k + 1)) p
    (fun i _ ↦ by simp) ?_ (fun i _ ↦ hp i)
  intro i _ j _ heq
  dsimp only at heq
  have hmem : (Sum.inr (i, false) : QbarVar (k + 2)) ∈
      ({Sum.inr (j, false), Sum.inr (j, true)} : Set (QbarVar (k + 2))) := by
    rw [← heq]
    exact Set.mem_insert _ _
  rcases Set.mem_insert_iff.mp hmem with h1 | h2
  · exact congrArg Prod.fst (Sum.inr.inj h1)
  · exact congrArg Prod.fst (Sum.inr.inj (Set.mem_singleton_iff.mp h2))

private lemma degreeOf_h2BasePoly_inr (k : ℕ) (i : Fin (k + 2)) (u : Bool) :
    (h2BasePoly k).degreeOf (Sum.inr (i, u)) = 2 ^ (k + 1) := by
  unfold h2BasePoly
  rw [MvPolynomial.degreeOf_prod_eq]
  · rw [Finset.sum_eq_single i]
    · have hne : (Sum.inr (i, false) : QbarVar (k + 2)) ≠ Sum.inr (i, true) := by simp
      rw [MvPolynomial.degreeOf_pow_eq _ _ _ (X_sub_X_ne_zero hne)]
      cases u
      · rw [degreeOf_X_sub_X_left hne, mul_one]
      · rw [degreeOf_X_sub_X_right hne, mul_one]
    · intro j _ hji
      have hne : (Sum.inr (j, false) : QbarVar (k + 2)) ≠ Sum.inr (j, true) := by simp
      rw [MvPolynomial.degreeOf_pow_eq _ _ _ (X_sub_X_ne_zero hne)]
      have h1 : (Sum.inr (i, u) : QbarVar (k + 2)) ≠ Sum.inr (j, false) := fun h ↦
        hji (congrArg Prod.fst (Sum.inr.inj h)).symm
      have h2 : (Sum.inr (i, u) : QbarVar (k + 2)) ≠ Sum.inr (j, true) := fun h ↦
        hji (congrArg Prod.fst (Sum.inr.inj h)).symm
      rw [degreeOf_X_sub_X_of_ne h1 h2, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro j _
    exact pow_ne_zero _ (X_sub_X_ne_zero (by simp))

private lemma exists_C_mul_h1_mul_h2Base (k : ℕ) :
    ∃ c : ℤ, (qbarSquarePoly (k + 2)).det = MvPolynomial.C c * (h1Poly k * h2BasePoly k) := by
  obtain ⟨h₂, hdet⟩ := h1Poly_dvd_det k
  have hdeg_inl : ∀ i u, h₂.degreeOf (Sum.inl (i, u)) = 0 := fun i u ↦ by
    refine degreeOf_eq_zero_of_mul_degreeOf_le (h1Poly_ne_zero k) ?_
    rw [← hdet, degreeOf_h1Poly_inl]
    exact degreeOf_qbarSquarePoly_inl_le k i u
  obtain ⟨cPoly, hcPoly⟩ := h2BasePoly_dvd_of_forall_dvd k
    (X_sub_X_inr_pow_dvd_of_det_eq k hdet hdeg_inl)
  have hc_deg : ∀ x : QbarVar (k + 2), cPoly.degreeOf x = 0 := by
    rintro (⟨i, u⟩ | ⟨i, u⟩)
    · refine Nat.le_zero.mp ?_
      rw [← hdeg_inl i u, hcPoly]
      exact degreeOf_right_le_of_mul (Sum.inl (i, u)) (h2BasePoly_ne_zero k)
    · refine degreeOf_eq_zero_of_mul_degreeOf_le (h2BasePoly_ne_zero k) ?_
      rw [← hcPoly, degreeOf_h2BasePoly_inr]
      have hle1 : h₂.degreeOf (Sum.inr (i, u)) ≤
          (qbarSquarePoly (k + 2)).det.degreeOf (Sum.inr (i, u)) := by
        rw [hdet]
        exact degreeOf_right_le_of_mul (Sum.inr (i, u)) (h1Poly_ne_zero k)
      exact hle1.trans (degreeOf_qbarSquarePoly_inr_le k i u)
  obtain ⟨c, rfl⟩ := eq_C_of_forall_degreeOf_eq_zero hc_deg
  exact ⟨c, by rw [hdet, hcPoly]; ring⟩

private def qbarWeight (k : ℕ) : QbarVar (k + 2) → ℕ
  | Sum.inl (i, _) => k + 2 - i.1
  | Sum.inr (_, false) => 1
  | Sum.inr (_, true) => 0

private noncomputable def qbarTopMonomial (k : ℕ) : QbarVar (k + 2) →₀ ℕ :=
  ∑ i : Fin (k + 2),
    (((k + 1 - i.1) * 2 ^ (k + 1)) • Finsupp.single (Sum.inl (i, false)) 1 +
     ((k + 1 - i.1) * 2 ^ (k + 1)) • Finsupp.single (Sum.inl (i, true)) 1 +
     (2 ^ (k + 1)) • Finsupp.single (Sum.inr (i, false)) 1)

private lemma finset_sum_finsupp_apply {α σ M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → σ →₀ M) (x : σ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (Finsupp.applyAddHom x) f s

private lemma qbarTopMonomial_apply_inl (k : ℕ) (i : Fin (k + 2)) (u : Bool) :
    qbarTopMonomial k (Sum.inl (i, u)) = (k + 1 - i.1) * 2 ^ (k + 1) := by
  unfold qbarTopMonomial
  rw [finset_sum_finsupp_apply, Finset.sum_eq_single i]
  · cases u <;> simp
  · intro j _ hji
    have h1 : (Sum.inl (j, false) : QbarVar (k + 2)) ≠ Sum.inl (i, u) := fun h ↦
      hji (congrArg Prod.fst (Sum.inl.inj h))
    have h2 : (Sum.inl (j, true) : QbarVar (k + 2)) ≠ Sum.inl (i, u) := fun h ↦
      hji (congrArg Prod.fst (Sum.inl.inj h))
    simp [h1, h2]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma qbarTopMonomial_apply_inr_false (k : ℕ) (i : Fin (k + 2)) :
    qbarTopMonomial k (Sum.inr (i, false)) = 2 ^ (k + 1) := by
  unfold qbarTopMonomial
  rw [finset_sum_finsupp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have h3 : (Sum.inr (j, false) : QbarVar (k + 2)) ≠ Sum.inr (i, false) := fun h ↦
      hji (congrArg Prod.fst (Sum.inr.inj h))
    simp [h3]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma qbarTopMonomial_apply_inr_true (k : ℕ) (i : Fin (k + 2)) :
    qbarTopMonomial k (Sum.inr (i, true)) = 0 := by
  unfold qbarTopMonomial
  rw [finset_sum_finsupp_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp

private lemma hasUniqueTopMonomial_h1_mul_h2Base (k : ℕ) :
    HasUniqueTopMonomial (qbarWeight k) (h1Poly k * h2BasePoly k) (qbarTopMonomial k) 1 := by
  let m1 : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 } × Bool × Bool → QbarVar (k + 2) →₀ ℕ :=
    fun t ↦ (2 ^ k) • Finsupp.single (Sum.inl (t.1.1.1, t.2.1)) 1
  have h1_top : HasUniqueTopMonomial (qbarWeight k) (h1Poly k) (∑ t, m1 t) 1 := by
    rw [h1Poly_eq_prod_triple]
    have hprod := HasUniqueTopMonomial.prod Finset.univ
      (fun t : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 } × Bool × Bool ↦
        (MvPolynomial.X (Sum.inl (t.1.1.1, t.2.1)) -
          MvPolynomial.X (Sum.inl (t.1.1.2, t.2.2)) :
          MvPolynomial (QbarVar (k + 2)) ℤ) ^ (2 ^ k))
      m1 (fun _ ↦ (1 : ℤ)) fun t _ ↦ by
        have hw : qbarWeight k (Sum.inl (t.1.1.2, t.2.2)) <
            qbarWeight k (Sum.inl (t.1.1.1, t.2.1)) := by
          simp only [qbarWeight]
          have hlt : t.1.1.1.1 < t.1.1.2.1 := t.1.2
          omega
        simpa [m1] using (hasUniqueTopMonomial_X_sub_X (R := ℤ) hw).pow (2 ^ k)
    simpa using hprod
  let m2 : Fin (k + 2) → QbarVar (k + 2) →₀ ℕ :=
    fun i ↦ (2 ^ (k + 1)) • Finsupp.single (Sum.inr (i, false)) 1
  have h2_top : HasUniqueTopMonomial (qbarWeight k) (h2BasePoly k) (∑ i, m2 i) 1 := by
    unfold h2BasePoly
    have hprod := HasUniqueTopMonomial.prod Finset.univ
      (fun i : Fin (k + 2) ↦
        (MvPolynomial.X (Sum.inr (i, false)) - MvPolynomial.X (Sum.inr (i, true)) :
          MvPolynomial (QbarVar (k + 2)) ℤ) ^ (2 ^ (k + 1)))
      m2 (fun _ ↦ (1 : ℤ)) fun i _ ↦ by
        have hw : qbarWeight k (Sum.inr (i, true)) < qbarWeight k (Sum.inr (i, false)) := by
          simp [qbarWeight]
        simpa [m2] using (hasUniqueTopMonomial_X_sub_X (R := ℤ) hw).pow (2 ^ (k + 1))
    simpa using hprod
  have hmul := h1_top.mul h2_top
  rw [mul_one] at hmul
  have hm_eq : (∑ t, m1 t) + ∑ i, m2 i = qbarTopMonomial k := by
    ext v
    rcases v with ⟨i, u⟩ | ⟨i, u⟩
    · rw [Finsupp.add_apply, finset_sum_finsupp_apply, finset_sum_finsupp_apply,
        qbarTopMonomial_apply_inl]
      have hz2 : ∑ j : Fin (k + 2), m2 j (Sum.inl (i, u)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [m2]
      rw [hz2, add_zero, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, m1]
      have hterm : ∀ p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 },
          (((2 ^ k) • Finsupp.single (Sum.inl (p.1.1, true)) 1 : QbarVar (k + 2) →₀ ℕ)
              (Sum.inl (i, u)) +
            ((2 ^ k) • Finsupp.single (Sum.inl (p.1.1, true)) 1 : QbarVar (k + 2) →₀ ℕ)
              (Sum.inl (i, u)) +
            (((2 ^ k) • Finsupp.single (Sum.inl (p.1.1, false)) 1 : QbarVar (k + 2) →₀ ℕ)
              (Sum.inl (i, u)) +
             ((2 ^ k) • Finsupp.single (Sum.inl (p.1.1, false)) 1 : QbarVar (k + 2) →₀ ℕ)
              (Sum.inl (i, u)))) =
          if p.1.1 = i then 2 ^ (k + 1) else 0 := fun p ↦ by
        cases u <;> by_cases hp : p.1.1 = i <;> simp [hp, pow_succ] <;> ring
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        card_filter_lt_fst_eq]
    · rw [Finsupp.add_apply, finset_sum_finsupp_apply, finset_sum_finsupp_apply]
      have hz1 : ∑ t, m1 t (Sum.inr (i, u)) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by simp [m1]
      rw [hz1, zero_add]
      cases u
      · rw [qbarTopMonomial_apply_inr_false, Finset.sum_eq_single i]
        · simp [m2]
        · intro j _ hji
          have hne : (Sum.inr (j, false) : QbarVar (k + 2)) ≠ Sum.inr (i, false) := fun h ↦
            hji (congrArg Prod.fst (Sum.inr.inj h))
          simp [m2, hne]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · rw [qbarTopMonomial_apply_inr_true]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [m2]
  rwa [hm_eq] at hmul

private def qbarTopBij (k : ℕ) :
    QbarCol (k + 2) ≃ Fin (2 ^ (k + 2)) × Fin (k + 2) where
  toFun col := (msrInsertBitAt (k + 1) col.1.1 (!col.1.2) col.2, Fin.rev col.1.1)
  invFun row :=
    let i := Fin.rev row.2
    ((i, !(msrBitAt (k + 2) row.1 i)), msrDropBitAt (k + 1) i row.1)
  left_inv col := by
    rcases col with ⟨⟨i, u⟩, b⟩
    simp only [Fin.rev_rev, msrBitAt_msrInsertBitAt_self, Bool.not_not,
      msrDropBitAt_msrInsertBitAt]
  right_inv row := by
    rcases row with ⟨a, r⟩
    simp only [Fin.rev_rev, Bool.not_not, msrInsertBitAt_msrDropBitAt]

private noncomputable def qbarTermExp (k : ℕ) (col : QbarCol (k + 2)) (v : Bool)
    (r : Fin (k + 2)) : QbarVar (k + 2) →₀ ℕ :=
  (r : ℕ) • Finsupp.single (Sum.inl col.1) 1 +
    (if v then Finsupp.single (Sum.inr col.1) 1 else 0)

private lemma qbarPoly_eq_ite_monomial (k : ℕ) (row : Fin (2 ^ (k + 2)) × Fin (k + 2))
    (col : QbarCol (k + 2)) :
    qbarPoly (k + 2) row col =
      if row.1 = msrInsertBitAt (k + 1) col.1.1 false col.2 then
        MvPolynomial.monomial (qbarTermExp k col false row.2) 1
      else if row.1 = msrInsertBitAt (k + 1) col.1.1 true col.2 then
        MvPolynomial.monomial (qbarTermExp k col true row.2) 1
      else 0 := by
  rcases row with ⟨a, r⟩
  rcases col with ⟨⟨i, u⟩, b⟩
  rw [qbarPoly_apply, qbarMatrix_apply_succ]
  split_ifs with h1 h2
  · simp [vandermondeCol_apply, qbarTermExp, MvPolynomial.X_pow_eq_monomial, Finsupp.smul_single]
  · rw [vandermondeCol_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]
    dsimp [qbarTermExp]
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact congrArg (fun m ↦ MvPolynomial.monomial m 1) (add_comm _ _)
  · rfl

private lemma prod_qbarSquarePoly_qbarTopBij_eq (k : ℕ) :
    (∏ col : QbarCol (k + 2),
        qbarSquarePoly (k + 2) (((qbarTopBij k).trans (qbarRowEquiv (k + 2))) col) col) =
      MvPolynomial.monomial (qbarTopMonomial k) 1 := by
  have hfactor : ∀ col : QbarCol (k + 2),
      qbarSquarePoly (k + 2) (((qbarTopBij k).trans (qbarRowEquiv (k + 2))) col) col =
        MvPolynomial.monomial (qbarTermExp k col (!col.1.2) (Fin.rev col.1.1)) 1 := by
    rintro ⟨⟨i, u⟩, b⟩
    change qbarPoly (k + 2) ((qbarRowEquiv (k + 2)).symm
      ((qbarRowEquiv (k + 2)) (qbarTopBij k ((i, u), b)))) ((i, u), b) = _
    rw [Equiv.symm_apply_apply, qbarPoly_eq_ite_monomial]
    dsimp [qbarTopBij]
    cases u <;> simp [msrInsertBitAt_inj]
  simp_rw [hfactor]
  rw [← MvPolynomial.monomial_sum_prod, Finset.prod_const_one]
  refine congrArg (MvPolynomial.monomial · 1) ?_
  ext v
  rw [finset_sum_finsupp_apply]
  rcases v with ⟨i, u⟩ | ⟨i, u⟩
  · rw [qbarTopMonomial_apply_inl]
    have hsum : (∑ col : QbarCol (k + 2),
        qbarTermExp k col (!col.1.2) (Fin.rev col.1.1) (Sum.inl (i, u))) =
        ∑ col : QbarCol (k + 2), if col.1 = (i, u) then k + 1 - i.1 else 0 := by
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      dsimp [qbarTermExp]
      by_cases hc : col.1 = (i, u)
      · rw [hc]
        cases u <;> simp
      · have hne : (Sum.inl col.1 : QbarVar (k + 2)) ≠ Sum.inl (i, u) := fun h ↦
          hc (Sum.inl.inj h)
        cases hu : col.1.2 <;> simp [hc, hne]
    rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single (i, u)]
    · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hpow : 2 ^ (k + 2 - 1) = 2 ^ (k + 1) := congrArg (2 ^ ·) (by omega)
      rw [hpow, Nat.mul_comm]
    · intro p _ hp
      simp [hp]
    · intro hi
      exact absurd (Finset.mem_univ (i, u)) hi
  · cases u
    · rw [qbarTopMonomial_apply_inr_false, Fintype.sum_prod_type, Finset.sum_eq_single (i, false)]
      · have h1 : (∑ x : Fin (2 ^ (k + 2 - 1)),
            qbarTermExp k ((i, false), x) (!false) (Fin.rev i) (Sum.inr (i, false))) =
            ∑ _x : Fin (2 ^ (k + 2 - 1)), 1 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp [qbarTermExp]
          simp
        rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        exact congrArg (2 ^ ·) (by omega)
      · intro p _ hp
        refine Finset.sum_eq_zero fun _ _ ↦ ?_
        have hne : (Sum.inr p : QbarVar (k + 2)) ≠ Sum.inr (i, false) := fun h ↦
          hp (Sum.inr.inj h)
        dsimp [qbarTermExp]
        cases p.2 <;> simp [hne]
      · intro hi
        exact absurd (Finset.mem_univ (i, false)) hi
    · rw [qbarTopMonomial_apply_inr_true]
      refine Finset.sum_eq_zero fun ⟨⟨ic, uc⟩, b⟩ _ ↦ ?_
      dsimp [qbarTermExp]
      cases uc <;> simp

private lemma perm_eq_topBij_of_exp_eq (k : ℕ)
    (τ : QbarCol (k + 2) ≃ Fin (2 ^ (k + 2)) × Fin (k + 2))
    (hbit : ∀ col, (τ col).1 =
      msrInsertBitAt (k + 1) col.1.1 (msrBitAt (k + 2) (τ col).1 col.1.1) col.2)
    (hexp : (∑ col, qbarTermExp k col (msrBitAt (k + 2) (τ col).1 col.1.1) (τ col).2) =
      qbarTopMonomial k) :
    τ = qbarTopBij k := by
  have hv_eq : ∀ col, msrBitAt (k + 2) (τ col).1 col.1.1 = !col.1.2 := by
    rintro ⟨⟨i, u⟩, b⟩
    have hsum_inr := congrArg (fun f : QbarVar (k + 2) →₀ ℕ ↦ f (Sum.inr (i, u))) hexp
    rw [finset_sum_finsupp_apply, Fintype.sum_prod_type] at hsum_inr
    have hfilt : (∑ p : Fin (k + 2) × Bool, ∑ b' : Fin (2 ^ (k + 2 - 1)),
        qbarTermExp k (p, b') (msrBitAt (k + 2) (τ (p, b')).1 p.1) (τ (p, b')).2
          (Sum.inr (i, u))) =
        ∑ b' : Fin (2 ^ (k + 2 - 1)),
          if msrBitAt (k + 2) (τ ((i, u), b')).1 i = true then 1 else 0 := by
      rw [Finset.sum_eq_single (i, u)]
      · refine Finset.sum_congr rfl fun b' _ ↦ ?_
        dsimp [qbarTermExp]
        split_ifs <;> simp
      · intro p _ hp
        refine Finset.sum_eq_zero fun b' _ ↦ ?_
        have hne : (Sum.inr p : QbarVar (k + 2)) ≠ Sum.inr (i, u) := fun h ↦ hp (Sum.inr.inj h)
        dsimp [qbarTermExp]
        split_ifs <;> simp [hne]
      · intro hi
        exact absurd (Finset.mem_univ (i, u)) hi
    rw [hfilt] at hsum_inr
    cases u
    · rw [qbarTopMonomial_apply_inr_false] at hsum_inr
      have hle : ∀ b' ∈ (Finset.univ : Finset (Fin (2 ^ (k + 2 - 1)))),
          (if msrBitAt (k + 2) (τ ((i, false), b')).1 i = true then (1 : ℕ) else 0) ≤ 1 := by
        intro b' _
        split_ifs <;> decide
      have hall := eq_of_le_of_sum_eq Finset.univ _ 1 hle
        (by simpa [Nat.mul_one] using hsum_inr) (Finset.mem_univ b)
      cases h : msrBitAt (k + 2) (τ ((i, false), b)).1 i
      · simp [h] at hall
      · rfl
    · rw [qbarTopMonomial_apply_inr_true] at hsum_inr
      have h0 := Finset.sum_eq_zero_iff.mp hsum_inr b (Finset.mem_univ b)
      cases h : msrBitAt (k + 2) (τ ((i, true), b)).1 i
      · rfl
      · simp [h] at h0
  have ha_eq : ∀ col, (τ col).1 = msrInsertBitAt (k + 1) col.1.1 (!col.1.2) col.2 := fun col ↦ by
    rw [← hv_eq col]
    exact hbit col
  have hr_eq : ∀ t : ℕ, ∀ i : Fin (k + 2), i.1 < t → ∀ u : Bool,
      ∀ b : Fin (2 ^ (k + 2 - 1)), (τ ((i, u), b)).2 = Fin.rev i := by
    intro t
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hi u b
      by_cases hit : i.1 < t
      · exact ih i hit u b
      · have hi_eq : i.1 = t := by omega
        have hle : ∀ b' : Fin (2 ^ (k + 2 - 1)), ((τ ((i, u), b')).2 : ℕ) ≤ k + 1 - i.1 := by
          intro b'
          by_contra hgt
          push Not at hgt
          let i' : Fin (k + 2) := Fin.rev (τ ((i, u), b')).2
          have hi'_lt : i'.1 < t := by simp only [i', Fin.val_rev]; omega
          let a := (τ ((i, u), b')).1
          let u' := !(msrBitAt (k + 2) a i')
          let b'' : Fin (2 ^ (k + 2 - 1)) := msrDropBitAt (k + 1) i' a
          have ha' : (τ ((i', u'), b'')).1 = a := by
            rw [ha_eq ((i', u'), b'')]
            simp only [u', b'', Bool.not_not, msrInsertBitAt_msrDropBitAt]
          have hr' : (τ ((i', u'), b'')).2 = (τ ((i, u), b')).2 := by
            rw [ih i' hi'_lt u' b'']
            simp [i', Fin.rev_rev]
          have hii' : i' = i := congrArg (fun x ↦ x.1.1) (τ.injective (Prod.ext ha' hr'))
          omega
        have hsum_inl := congrArg (fun f : QbarVar (k + 2) →₀ ℕ ↦ f (Sum.inl (i, u))) hexp
        rw [finset_sum_finsupp_apply, qbarTopMonomial_apply_inl, Fintype.sum_prod_type] at hsum_inl
        have hfilt : (∑ p : Fin (k + 2) × Bool, ∑ b' : Fin (2 ^ (k + 2 - 1)),
            qbarTermExp k (p, b') (msrBitAt (k + 2) (τ (p, b')).1 p.1) (τ (p, b')).2
              (Sum.inl (i, u))) =
            ∑ b' : Fin (2 ^ (k + 2 - 1)), ((τ ((i, u), b')).2 : ℕ) := by
          rw [Finset.sum_eq_single (i, u)]
          · refine Finset.sum_congr rfl fun b' _ ↦ ?_
            dsimp [qbarTermExp]
            split_ifs <;> simp
          · intro p _ hp
            refine Finset.sum_eq_zero fun b' _ ↦ ?_
            have hne : (Sum.inl p : QbarVar (k + 2)) ≠ Sum.inl (i, u) := fun h ↦
              hp (Sum.inl.inj h)
            dsimp [qbarTermExp]
            split_ifs <;> simp [hne]
          · intro hi_mem
            exact absurd (Finset.mem_univ (i, u)) hi_mem
        rw [hfilt] at hsum_inl
        have hall := eq_of_le_of_sum_eq Finset.univ _ (k + 1 - i.1) (fun b' _ ↦ hle b')
          (by simpa [Nat.mul_comm] using hsum_inl) (Finset.mem_univ b)
        exact Fin.ext (by rw [Fin.val_rev, hall]; omega)
  exact Equiv.ext fun col ↦ Prod.ext (ha_eq col) (hr_eq (k + 2) col.1.1 col.1.1.2 col.1.2 col.2)

private lemma coeff_det_qbarSquarePoly_topMonomial (k : ℕ) :
    ∃ π₀ : Equiv.Perm (QbarCol (k + 2)),
      (qbarSquarePoly (k + 2)).det.coeff (qbarTopMonomial k) =
        (Equiv.Perm.sign π₀ : ℤ) := by
  let π₀ : Equiv.Perm (QbarCol (k + 2)) := (qbarTopBij k).trans (qbarRowEquiv (k + 2))
  refine ⟨π₀, ?_⟩
  rw [Matrix.det_apply, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single π₀]
  · rw [MvPolynomial.coeff_smul, prod_qbarSquarePoly_qbarTopBij_eq, MvPolynomial.coeff_monomial,
      ite_eq_left rfl, Units.smul_def, zsmul_eq_mul, mul_one, Int.cast_id]
  · intro π _ hπ
    by_contra hnz
    have hcoeff : ((∏ col, qbarSquarePoly (k + 2) (π col) col).coeff
        (qbarTopMonomial k)) ≠ 0 := fun hz ↦ hnz <| by
      rw [MvPolynomial.coeff_smul, hz, smul_zero]
    let τ : QbarCol (k + 2) ≃ Fin (2 ^ (k + 2)) × Fin (k + 2) :=
      π.trans (qbarRowEquiv (k + 2)).symm
    have hnonzero : ∀ col, qbarPoly (k + 2) (τ col) col ≠ 0 := fun col h0 ↦ by
      have hprod0 : (∏ c, qbarSquarePoly (k + 2) (π c) c) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ col) (by simpa [qbarSquarePoly_apply, τ] using h0)
      rw [hprod0, AddMonoidAlgebra.coeff_zero] at hcoeff
      exact hcoeff rfl
    have hbit : ∀ col, (τ col).1 =
        msrInsertBitAt (k + 1) col.1.1 (msrBitAt (k + 2) (τ col).1 col.1.1) col.2 := fun col ↦ by
      by_cases hdrop : msrDropBitAt (k + 1) col.1.1 (τ col).1 = col.2
      · rw [← hdrop, msrInsertBitAt_msrDropBitAt]
      · exact absurd (by
          rw [qbarPoly_apply]
          exact qbarMatrix_apply_eq_zero_of_dropBitAt_ne (k + 1) _ _ (τ col).2 col.1.1
            col.1.2 hdrop) (hnonzero col)
    have hfactor : ∀ col, qbarSquarePoly (k + 2) (π col) col =
        MvPolynomial.monomial
          (qbarTermExp k col (msrBitAt (k + 2) (τ col).1 col.1.1) (τ col).2) 1 := fun col ↦ by
      rw [qbarSquarePoly_apply]
      change qbarPoly (k + 2) (τ col) col = _
      rw [qbarPoly_eq_ite_monomial]
      cases hv : msrBitAt (k + 2) (τ col).1 col.1.1
      · have ha : (τ col).1 = msrInsertBitAt (k + 1) col.1.1 false col.2 := by
          simpa [hv] using hbit col
        rw [ite_eq_left ha]
      · have ha : (τ col).1 = msrInsertBitAt (k + 1) col.1.1 true col.2 := by
          simpa [hv] using hbit col
        have hne : (τ col).1 ≠ msrInsertBitAt (k + 1) col.1.1 false col.2 := by
          rw [ha]; simp
        rw [ite_eq_right hne, ite_eq_left ha]
    have hprod_π : (∏ col, qbarSquarePoly (k + 2) (π col) col) =
        MvPolynomial.monomial
          (∑ col, qbarTermExp k col (msrBitAt (k + 2) (τ col).1 col.1.1) (τ col).2) 1 := by
      simp_rw [hfactor]
      rw [← MvPolynomial.monomial_sum_prod, Finset.prod_const_one]
    rw [hprod_π, MvPolynomial.coeff_monomial] at hcoeff
    have hexp : (∑ col, qbarTermExp k col (msrBitAt (k + 2) (τ col).1 col.1.1) (τ col).2) =
        qbarTopMonomial k := by
      by_contra hne
      exact hcoeff (ite_eq_right hne)
    have hτ_eq := perm_eq_topBij_of_exp_eq k τ hbit hexp
    apply hπ
    exact Equiv.ext fun col ↦ (qbarRowEquiv (k + 2)).symm.injective (by
      change τ col = (qbarRowEquiv (k + 2)).symm (π₀ col)
      rw [hτ_eq]
      simp [π₀])
  · intro hπ0
    exact absurd (Finset.mem_univ π₀) hπ0

/-- Explicit factorization of the determinant of `qbarSquarePoly (k + 2)` over `ℤ`:
up to a global sign `c ∈ {1, -1}`, it equals the product of `(λ_{i, u₁} - λ_{j, u₂}) ^ (2 ^ k)`
for `i < j` and `(γ_{i, false} - γ_{i, true}) ^ (2 ^ (k + 1))`. -/
theorem det_qbarPoly (k : ℕ) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      (qbarSquarePoly (k + 2)).det = MvPolynomial.C c *
        ((∏ p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 }, ∏ u₁ : Bool, ∏ u₂ : Bool,
          (MvPolynomial.X (Sum.inl (p.1.1, u₁)) -
            MvPolynomial.X (Sum.inl (p.1.2, u₂))) ^ (2 ^ k)) *
         (∏ i : Fin (k + 2),
          (MvPolynomial.X (Sum.inr (i, false)) -
            MvPolynomial.X (Sum.inr (i, true))) ^ (2 ^ (k + 1)))) := by
  obtain ⟨c, hc⟩ := exists_C_mul_h1_mul_h2Base k
  have hc_eq : c = (qbarSquarePoly (k + 2)).det.coeff (qbarTopMonomial k) :=
    eq_coeff_of_eq_C_mul_hasUniqueTopMonomial hc (hasUniqueTopMonomial_h1_mul_h2Base k)
  obtain ⟨π₀, hcoeff⟩ := coeff_det_qbarSquarePoly_topMonomial k
  have hsign : c = (Equiv.Perm.sign π₀ : ℤ) := hc_eq.trans hcoeff
  refine ⟨c, ?_, hc⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign π₀) with h1 | h1
  · exact Or.inl (by rw [hsign, h1, Units.val_one])
  · exact Or.inr (by rw [hsign, h1, Units.val_neg, Units.val_one])

end PolynomialDeterminant

/-! ### Characteristic-free invertibility theorems -/

section Invertibility

/-- Over any integral domain `R`, `qbarSquareMatrix z₁ lam γ` has nonzero determinant whenever
`lam i u₁ ≠ lam j u₂` for all `i < j` and `γ i false ≠ γ i true` for all `i`. -/
theorem det_qbarMatrix_ne_zero {R : Type*} [CommRing R] [IsDomain R] {z₁ : ℕ}
    {lam γ : Fin z₁ → Bool → R}
    (hlam : ∀ i j : Fin z₁, i < j → ∀ u₁ u₂, lam i u₁ ≠ lam j u₂)
    (hγ : ∀ i : Fin z₁, γ i false ≠ γ i true) :
    (qbarSquareMatrix z₁ lam γ).det ≠ 0 := by
  match z₁, lam, γ, hlam, hγ with
  | 0, lam, γ, _, _ =>
    rw [det_qbarMatrix_zero]
    exact one_ne_zero
  | 1, _, _, _, hγ => exact det_qbarMatrix_one_ne_zero (hγ 0)
  | k + 2, lam, γ, hlam, hγ =>
    obtain ⟨c, hc, hdet⟩ := det_qbarPoly k
    let ι₁ := { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 } × Bool × Bool
    let f : ι₁ ⊕ Fin (k + 2) → QbarVar (k + 2) :=
      Sum.elim (fun t ↦ Sum.inl (t.1.1.1, t.2.1)) (fun i ↦ Sum.inr (i, false))
    let g : ι₁ ⊕ Fin (k + 2) → QbarVar (k + 2) :=
      Sum.elim (fun t ↦ Sum.inl (t.1.1.2, t.2.2)) (fun i ↦ Sum.inr (i, true))
    let e : ι₁ ⊕ Fin (k + 2) → ℕ :=
      Sum.elim (fun _ ↦ 2 ^ k) (fun _ ↦ 2 ^ (k + 1))
    have hdet' : (qbarSquarePoly (k + 2)).det = MvPolynomial.C c *
        ∏ a : ι₁ ⊕ Fin (k + 2), (MvPolynomial.X (f a) - MvPolynomial.X (g a)) ^ e a := by
      rw [hdet, Fintype.prod_sum_type]
      refine congrArg (MvPolynomial.C c * ·) (congrArg (· * _) ?_)
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Fintype.prod_prod_type]
      rfl
    let val : QbarVar (k + 2) → R := Sum.elim (Function.uncurry lam) (Function.uncurry γ)
    have hval : ∀ a ∈ (Finset.univ : Finset (ι₁ ⊕ Fin (k + 2))), val (f a) ≠ val (g a) := by
      rintro (t | i) _
      · exact hlam t.1.1.1 t.1.1.2 t.1.2 t.2.1 t.2.2
      · exact hγ i
    have hne := det_map_eval₂_intCast_ne_zero (qbarSquarePoly (k + 2)) val Finset.univ
      f g e hdet' hc hval
    rw [← qbarSquarePoly_map_eval₂ (k + 2) lam γ]
    exact hne

/-- Convenience form of `det_qbarMatrix_ne_zero` assuming
`Function.Injective (Function.uncurry lam)` and `γ i false ≠ γ i true` for all `i`. -/
theorem det_qbarMatrix_ne_zero_of_injective {R : Type*} [CommRing R] [IsDomain R] {z₁ : ℕ}
    {lam γ : Fin z₁ → Bool → R}
    (hlam : Function.Injective (Function.uncurry lam))
    (hγ : ∀ i : Fin z₁, γ i false ≠ γ i true) :
    (qbarSquareMatrix z₁ lam γ).det ≠ 0 :=
  det_qbarMatrix_ne_zero
    (fun i j hij u₁ u₂ h ↦
      absurd (congrArg Prod.fst (hlam (show Function.uncurry lam (i, u₁) =
        Function.uncurry lam (j, u₂) from h))) hij.ne)
    hγ

/-- Any square reindexing `(qbarMatrix z₁ lam γ).reindex e₁ e₂` onto a finite index type `α`
has nonzero determinant under the hypotheses of `det_qbarMatrix_ne_zero`. -/
theorem det_qbarMatrix_reindex_ne_zero {R α : Type*} [CommRing R] [IsDomain R]
    [Fintype α] [DecidableEq α] {z₁ : ℕ} {lam γ : Fin z₁ → Bool → R}
    (e₁ : Fin (2 ^ z₁) × Fin z₁ ≃ α)
    (e₂ : (Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1)) ≃ α)
    (hlam : ∀ i j : Fin z₁, i < j → ∀ u₁ u₂, lam i u₁ ≠ lam j u₂)
    (hγ : ∀ i : Fin z₁, γ i false ≠ γ i true) :
    ((qbarMatrix z₁ lam γ).reindex e₁ e₂).det ≠ 0 := by
  let σ : Equiv.Perm ((Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1))) :=
    (e₂.trans e₁.symm).trans (qbarRowEquiv z₁)
  have hreidx : (qbarMatrix z₁ lam γ).reindex e₁ e₂ =
      ((qbarSquareMatrix z₁ lam γ).submatrix σ id).reindex e₂ e₂ := by
    ext r c
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, id_eq, qbarSquareMatrix_apply]
    congr 1
    simp [σ]
  rw [hreidx, Matrix.det_reindex_self, Matrix.det_permute]
  refine mul_ne_zero ?_ (det_qbarMatrix_ne_zero hlam hγ)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]

/-- Over an integral domain `R`, the matrix `qbarMatrix z₁ lam γ` has trivial right kernel
whenever `lam i u₁ ≠ lam j u₂` for all `i < j` and `γ i false ≠ γ i true` for all `i`. -/
theorem eq_zero_of_qbarMatrix_mulVec_eq_zero {R : Type*} [CommRing R] [IsDomain R] {z₁ : ℕ}
    {lam γ : Fin z₁ → Bool → R}
    (hlam : ∀ i j : Fin z₁, i < j → ∀ u₁ u₂, lam i u₁ ≠ lam j u₂)
    (hγ : ∀ i : Fin z₁, γ i false ≠ γ i true)
    {v : (Fin z₁ × Bool) × Fin (2 ^ (z₁ - 1)) → R}
    (hv : qbarMatrix z₁ lam γ *ᵥ v = 0) :
    v = 0 := by
  have hsq : qbarSquareMatrix z₁ lam γ *ᵥ v = 0 := by
    ext r
    have hr := congrFun hv ((qbarRowEquiv z₁).symm r)
    simpa [Matrix.mulVec, dotProduct] using hr
  exact Matrix.eq_zero_of_mulVec_eq_zero (det_qbarMatrix_ne_zero hlam hγ) hsq

end Invertibility

end Papers.arxiv_2208_04159
