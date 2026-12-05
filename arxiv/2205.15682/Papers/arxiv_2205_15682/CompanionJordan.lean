module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilbert Groenewald, Dawie Janse van
   Rensburg, Andre Ran, Madelein van Straaten, Frieda Theron, "Solutions of the matrix equation
   $p(X)=A$, with polynomial function $p(\lambda)$ over field extensions of $\mathbb{Q}$",
   arXiv:2205.15682, https://arxiv.org/abs/2205.15682. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15682.CompanionChains
public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.FieldTheory.Separable

/-!
# Single-Block Companion-Jordan Reduction and Hankel-Bezout Transpose Similarity

This module formalizes the single elementary-divisor reduction in Section 2 of Groenewald, Janse
van Rensburg, Ran, Theron, and van Straaten
(`arXiv:2205.15682`):

- Construction of the `(d * k) × (d * k)` similarity intertwiner `companionJordanIntertwiner g d`
  (`T = [W  S_1 W  ⋯  S_{d-1} W]`), proof of the single-block intertwining identity
  `C_{g^d} * T = T * companionJordanBlockFin g d` (`rowCompanion_pow_mul_intertwiner`), and proof
  of invertibility (`isUnit_companionJordanIntertwiner`) over fields of characteristic zero.
- Hankel-Bezout similarity (`hankelBezoutMat`, `isUnit_hankelBezoutMat`,
  `rowCompanion_transpose_mul_hankelBezout`) between `(rowCompanion m q)ᵀ` and
  `rowCompanion m q` for any monic polynomial `q` of degree `m`.

## Main declarations

- `companionJordanIntertwiner`, `rowCompanion_pow_mul_intertwiner`,
  `isUnit_companionJordanIntertwiner`: single elementary-factor reduction.
- `hankelBezoutMat`, `isUnit_hankelBezoutMat`, `rowCompanion_transpose_mul_hankelBezout`:
  invertible symmetric Hankel-Bezout intertwiner between `(rowCompanion m q)ᵀ` and
  `rowCompanion m q`.

## Source correspondence

- `main.tex`, Section 2 (,
  , lines 262--293): `companionJordanIntertwiner`,
  `rowCompanion_pow_mul_intertwiner`, `isUnit_companionJordanIntertwiner`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15682

open Matrix Polynomial

section SingleBlockReduction

/-- The `(d * k) × (d * k)` intertwiner `T = [W  S_1 W  ⋯  S_{d-1} W]` conjugating
`rowCompanion (d * k) (g ^ d)` to `companionJordanBlockFin g d`. -/
noncomputable def companionJordanIntertwiner {F : Type*} [Field F] (g : F[X]) (d : ℕ) :
    Matrix (Fin (d * g.natDegree)) (Fin (d * g.natDegree)) F :=
  Matrix.of fun r idx ↦
    let eProd : Fin d × Fin g.natDegree ≃ Fin (d * g.natDegree) := finProdFinEquiv
    let p := eProd.symm idx
    ((jordanChainShift (d * g.natDegree) p.1.val : Matrix _ _ F) * powerReductionMat g d) r p.2

/-- Definitional expansion of `companionJordanIntertwiner`. -/
theorem companionJordanIntertwiner_def {F : Type*} [Field F] (g : F[X]) (d : ℕ) :
    companionJordanIntertwiner g d =
      Matrix.of fun r idx ↦
        let eProd : Fin d × Fin g.natDegree ≃ Fin (d * g.natDegree) := finProdFinEquiv
        let p := eProd.symm idx
        ((jordanChainShift (d * g.natDegree) p.1.val : Matrix _ _ F) * powerReductionMat g d)
          r p.2 := rfl

/-- Over an extension `K / F`, multiplying `(companionJordanIntertwiner g d).map (algebraMap F K)`
by `finProdFinEquiv (j, c)` on the right produces `S_j *ᵥ powerVec (d * k) lam` whenever
`g(lam) = 0`. -/
theorem companionJordanIntertwiner_mulVec_single_mul_vandermonde {F K : Type*}
    [Field F] [Field K] [Algebra F K] {g : F[X]} (hg : g.Monic) (d : ℕ)
    {lam : Fin g.natDegree → K} (hroot : ∀ c, g.eval₂ (algebraMap F K) (lam c) = 0)
    (j : Fin d) (c : Fin g.natDegree) :
    ((companionJordanIntertwiner g d).map (algebraMap F K) *
        (Matrix.of fun p q : Fin d × Fin g.natDegree ↦
          if p.1 = q.1 then ((Matrix.vandermonde lam)ᵀ) p.2 q.2 else 0).reindex
          (finProdFinEquiv : Fin d × Fin g.natDegree ≃ Fin (d * g.natDegree))
          (finProdFinEquiv : Fin d × Fin g.natDegree ≃ Fin (d * g.natDegree))) *ᵥ
        Pi.single ((finProdFinEquiv : Fin d × Fin g.natDegree ≃ Fin (d * g.natDegree)) (j, c)) 1 =
      jordanChainShift (d * g.natDegree) j.val *ᵥ powerVec (d * g.natDegree) (lam c) := by
  let eProd : Fin d × Fin g.natDegree ≃ Fin (d * g.natDegree) := finProdFinEquiv
  let V : Matrix (Fin g.natDegree) (Fin g.natDegree) K := (Matrix.vandermonde lam)ᵀ
  let Vblk : Matrix (Fin (d * g.natDegree)) (Fin (d * g.natDegree)) K :=
    (Matrix.of fun p q : Fin d × Fin g.natDegree ↦ if p.1 = q.1 then V p.2 q.2 else 0).reindex
      eProd eProd
  have hcolV : Vblk *ᵥ Pi.single (eProd (j, c)) 1 =
      fun idx ↦ if (eProd.symm idx).1 = j then
        powerVec g.natDegree (lam c) (eProd.symm idx).2 else 0 := by
    ext idx
    rw [mulVec, dotProduct, Finset.sum_eq_single (eProd (j, c))]
    · simp only [Vblk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.of_apply, Pi.single_eq_same, mul_one, V, Matrix.transpose_apply,
        Matrix.vandermonde_apply, powerVec_apply]
    · intro idx' _ hne
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [← mulVec_mulVec, hcolV]
  ext r
  rw [mulVec, dotProduct, ← eProd.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp only [Equiv.symm_apply_apply, ite_true, Matrix.map_apply,
      companionJordanIntertwiner, Matrix.of_apply, mulVec, dotProduct, eProd]
    have hmap : ∀ (j0 : Fin d) (c0 : Fin g.natDegree),
        algebraMap F K (((jordanChainShift (d * g.natDegree) j0.val : Matrix _ _ F) *
          powerReductionMat g d) r c0) =
          ((jordanChainShift (d * g.natDegree) j0.val : Matrix _ _ K) *
            (powerReductionMat g d).map (algebraMap F K)) r c0 := by
      intro j0 c0
      simp only [Matrix.mul_apply, map_sum, map_mul, jordanChainShift_apply, apply_ite, map_zero,
        map_natCast]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.map_apply]
    simp_rw [hmap]
    have hmul := congr_fun
      (Matrix.mulVec_mulVec (powerVec g.natDegree (lam c))
        (jordanChainShift (d * g.natDegree) j.val : Matrix _ _ K)
        ((powerReductionMat g d).map (algebraMap F K))) r
    rw [powerReductionMat_mulVec_powerVec hg d (hroot c)] at hmul
    simpa [mulVec, dotProduct] using hmul.symm
  · intro j' _ hne
    refine Finset.sum_eq_zero fun c' _ ↦ ?_
    simp [eProd, Equiv.symm_apply_apply, hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Over a characteristic-zero field `F`, for a monic irreducible `g : F[X]` and `1 ≤ d`,
`companionJordanIntertwiner g d` intertwines `rowCompanion (d * k) (g ^ d)` and
`companionJordanBlockFin g d`: `C_{g^d} * T = T * (I_d ⊗ C_g + N_d ⊗ I_k)`. -/
theorem rowCompanion_pow_mul_intertwiner {F : Type*} [Field F] [CharZero F]
    {g : F[X]} (hg : g.Monic) (hirr : Irreducible g) {d : ℕ} (hd : 1 ≤ d) :
    rowCompanion (d * g.natDegree) (g ^ d) * companionJordanIntertwiner g d =
      companionJordanIntertwiner g d * companionJordanBlockFin g d := by
  let K := AlgebraicClosure F
  let k := g.natDegree
  let eProd : Fin d × Fin k ≃ Fin (d * k) := finProdFinEquiv
  have hk_pos : 0 < k := hirr.natDegree_pos
  have hsep : (g.map (algebraMap F K)).Separable := hirr.separable.map
  have hsplit : (g.map (algebraMap F K)).Splits := IsAlgClosed.splits _
  have hcard : (g.map (algebraMap F K)).roots.card = k := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, hg.natDegree_map]
  have hnodup : (g.map (algebraMap F K)).roots.Nodup := Polynomial.nodup_roots hsep
  let rlist := (g.map (algebraMap F K)).roots.toList
  have hrlen : rlist.length = k := by simp [rlist, hcard]
  let lam : Fin k → K := fun c ↦ rlist.get ⟨c.val, by omega⟩
  have hlam_inj : Function.Injective lam := by
    intro c₁ c₂ heq
    have hnd : rlist.Nodup := Multiset.coe_nodup.mp (by simpa [rlist] using hnodup)
    have hidx := (List.nodup_iff_injective_get.mp hnd) heq
    ext
    simpa using congr_arg Fin.val hidx
  have hlam_root : ∀ c : Fin k, g.eval₂ (algebraMap F K) (lam c) = 0 := by
    intro c
    have hmem : lam c ∈ (g.map (algebraMap F K)).roots :=
      Multiset.mem_toList.mp (List.get_mem _ _)
    rw [← Polynomial.eval_map]
    exact Polynomial.isRoot_of_mem_roots hmem
  let V : Matrix (Fin k) (Fin k) K := (Matrix.vandermonde lam)ᵀ
  have hV_unit : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_transpose,
      Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hne : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr (fun h ↦ hne (hlam_inj h.symm))
  let Vblk : Matrix (Fin (d * k)) (Fin (d * k)) K :=
    (Matrix.of fun p q : Fin d × Fin k ↦ if p.1 = q.1 then V p.2 q.2 else 0).reindex eProd eProd
  have hVblk_unit : IsUnit Vblk := by
    rcases hV_unit with ⟨uV, huV⟩
    let Vinv : Matrix (Fin k) (Fin k) K := (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val
    have hVVinv : uV.val * Vinv = 1 := uV.mul_inv
    have hVinvV : Vinv * uV.val = 1 := uV.inv_mul
    let VblkInv : Matrix (Fin (d * k)) (Fin (d * k)) K :=
      (Matrix.of fun p q : Fin d × Fin k ↦ if p.1 = q.1 then Vinv p.2 q.2 else 0).reindex
        eProd eProd
    have hmul1 : Vblk * VblkInv = 1 := by
      ext idx₁ idx₂
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := eProd.surjective idx₁
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := eProd.surjective idx₂
      simp only [Vblk, VblkInv, ← huV, Matrix.mul_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply, Matrix.one_apply]
      rw [← eProd.sum_comp, Fintype.sum_prod_type]
      by_cases h1 : i₁ = j₁
      · subst h1
        rw [Finset.sum_eq_single i₁
          (fun l _ hne ↦ Finset.sum_eq_zero fun c' _ ↦ by simp [Ne.symm hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ hVVinv i₂ j₂
      · rw [ite_eq_right (fun h ↦ h1 (congr_arg Prod.fst (eProd.injective h)))]
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
        by_cases hli : l = i₁
        · subst hli; simp [h1]
        · simp [Ne.symm hli]
    have hmul2 : VblkInv * Vblk = 1 := by
      ext idx₁ idx₂
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := eProd.surjective idx₁
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := eProd.surjective idx₂
      simp only [Vblk, VblkInv, ← huV, Matrix.mul_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply, Matrix.one_apply]
      rw [← eProd.sum_comp, Fintype.sum_prod_type]
      by_cases h1 : i₁ = j₁
      · subst h1
        rw [Finset.sum_eq_single i₁
          (fun l _ hne ↦ Finset.sum_eq_zero fun c' _ ↦ by simp [Ne.symm hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ hVinvV i₂ j₂
      · rw [ite_eq_right (fun h ↦ h1 (congr_arg Prod.fst (eProd.injective h)))]
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
        by_cases hli : l = i₁
        · subst hli; simp [h1]
        · simp [Ne.symm hli]
    exact ⟨⟨Vblk, VblkInv, hmul1, hmul2⟩, rfl⟩
  apply (Matrix.map_injective (algebraMap F K).injective)
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul]
  apply hVblk_unit.mul_right_cancel
  apply Matrix.ext
  intro r idx
  obtain ⟨⟨j, c⟩, rfl⟩ := eProd.surjective idx
  have hcol_T : ∀ (j₀ : Fin d) (c₀ : Fin k),
      (((companionJordanIntertwiner g d).map (algebraMap F K) * Vblk) *ᵥ
        Pi.single (eProd (j₀, c₀)) 1) =
      jordanChainShift (d * k) j₀.val *ᵥ powerVec (d * k) (lam c₀) :=
    fun j₀ c₀ ↦ companionJordanIntertwiner_mulVec_single_mul_vandermonde hg d hlam_root j₀ c₀
  have hcolV : ∀ (j₀ : Fin d) (c₀ : Fin k),
      Vblk *ᵥ Pi.single (eProd (j₀, c₀)) 1 =
        fun idx' ↦ if (eProd.symm idx').1 = j₀ then
          powerVec k (lam c₀) (eProd.symm idx').2 else 0 := by
    intro j₀ c₀
    ext idx'
    rw [mulVec, dotProduct, Finset.sum_eq_single (eProd (j₀, c₀))]
    · simp only [Vblk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.of_apply, Pi.single_eq_same, mul_one, V, Matrix.transpose_apply,
        Matrix.vandermonde_apply, powerVec_apply]
    · intro idx'' _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hdk_pos : 0 < d * k := Nat.mul_pos (by omega) hk_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdk_pos)
  have hdeg_qd : ((g.map (algebraMap F K)) ^ d).natDegree = m + 1 := by
    rw [Polynomial.natDegree_pow, hg.natDegree_map]
    exact hm
  have hroot_c : (g.map (algebraMap F K)).eval (lam c) = 0 := by
    rw [Polynomial.eval_map]; exact hlam_root c
  have hCg_eig : rowCompanion k (g.map (algebraMap F K)) *ᵥ powerVec k (lam c) =
      lam c • powerVec k (lam c) := by
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
    have hdeg_gK : (g.map (algebraMap F K)).natDegree = k' + 1 := by
      rw [hg.natDegree_map]; exact hk'
    have heig := rowCompanion_mulVec_powerVec_of_root (hg.map (algebraMap F K)) hdeg_gK hroot_c
    revert heig
    generalize hk_gen : k = n_gen
    rw [hk'] at hk_gen
    subst hk_gen
    intro heig
    exact heig
  have hCJ_colV : ((companionJordanBlockFin g d).map (algebraMap F K)) *ᵥ
      (Vblk *ᵥ Pi.single (eProd (j, c)) 1) =
      lam c • (Vblk *ᵥ Pi.single (eProd (j, c)) 1) +
        if hj0 : j.val = 0 then 0
        else Vblk *ᵥ Pi.single (eProd (⟨j.val - 1, by omega⟩, c)) 1 := by
    rw [hcolV j c]
    ext idx'
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := eProd.surjective idx'
    rw [mulVec, dotProduct, ← eProd.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp only [companionJordanBlockFin_def, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      have hsymm1 : finProdFinEquiv.symm (eProd (i₁, i₂)) = (i₁, i₂) := eProd.symm_apply_apply _
      have hsymm2 : ∀ y : Fin k, finProdFinEquiv.symm (eProd (j, y)) = (j, y) :=
        fun y ↦ eProd.symm_apply_apply _
      rw [hsymm1]
      simp_rw [hsymm2]
      simp only [companionJordanBlock_apply]
      by_cases hij : i₁ = j
      · subst hij
        simp only [ite_true]
        have hrc_sum : ∑ c' : Fin k,
            algebraMap F K (rowCompanion g.natDegree g i₂ c') * powerVec k (lam c) c' =
            lam c * powerVec k (lam c) i₂ := by
          have h1 := congr_fun hCg_eig i₂
          simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          have hrc := congr_fun₂ (rowCompanion_map (algebraMap F K) k g) i₂ c'
          rw [Matrix.map_apply] at hrc
          rw [hrc]
        simp only [Equiv.symm_apply_apply, ite_true]
        rw [hrc_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsymm1]
        simp only [ite_true]
        by_cases hj0 : i₁.val = 0
        · rw [dite_eq_left hj0, Pi.zero_apply, add_zero]
        · rw [dite_eq_right hj0, hcolV ⟨i₁.val - 1, by omega⟩ c]
          dsimp only
          simp only [Equiv.symm_apply_apply]
          rw [ite_eq_right (fun h ↦ by have hv := congr_arg Fin.val h; simp at hv; omega), add_zero]
      · simp only [hij, ite_false]
        by_cases hstep : i₁.val + 1 = j.val
        · simp only [hstep, true_and]
          rw [Finset.sum_eq_single i₂]
          · simp only [ite_true, map_one, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Equiv.symm_apply_apply, hij, ite_false, mul_zero, zero_add]
            have hj0 : j.val ≠ 0 := by omega
            rw [dite_eq_right hj0, hcolV ⟨j.val - 1, by omega⟩ c]
            simp [Equiv.symm_apply_apply,
              show (⟨j.val - 1, by omega⟩ : Fin d) = i₁ by ext; simp; omega]
          · intro c' _ hne; simp [Ne.symm hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hstep, false_and, ite_false, map_zero, zero_mul, Finset.sum_const_zero,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply, hij,
            mul_zero, zero_add]
          by_cases hj0 : j.val = 0
          · rw [dite_eq_left hj0, Pi.zero_apply]
          · rw [dite_eq_right hj0, hcolV ⟨j.val - 1, by omega⟩ c]
            simp only [Equiv.symm_apply_apply]
            have hj1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj0
            rw [ite_eq_right (fun h ↦ hstep (by have hv := congr_arg Fin.val h; simp at hv; omega))]
    · intro l _ hne
      refine Finset.sum_eq_zero fun c' _ ↦ ?_
      simp [eProd, Equiv.symm_apply_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  suffices hvec : ((rowCompanion (d * g.natDegree) (g ^ d)).map (algebraMap F K) *
        (companionJordanIntertwiner g d).map (algebraMap F K) * Vblk) *ᵥ
      Pi.single (eProd (j, c)) 1 =
      ((companionJordanIntertwiner g d).map (algebraMap F K) *
        (companionJordanBlockFin g d).map (algebraMap F K) * Vblk) *ᵥ
      Pi.single (eProd (j, c)) 1 by
    have h0 := congr_fun hvec r
    simpa [mulVec, dotProduct, Pi.single_apply] using h0
  rw [Matrix.mul_assoc ((rowCompanion (d * g.natDegree) (g ^ d)).map (algebraMap F K)),
    ← Matrix.mulVec_mulVec, hcol_T j c]
  have hLHS : ((rowCompanion (d * k) (g ^ d)).map (algebraMap F K)) *ᵥ
      (jordanChainShift (d * k) j.val *ᵥ powerVec (d * k) (lam c)) =
      lam c • (jordanChainShift (d * k) j.val *ᵥ powerVec (d * k) (lam c)) +
        if hj0 : j.val = 0 then 0
        else jordanChainShift (d * k) (j.val - 1) *ᵥ powerVec (d * k) (lam c) := by
    rw [rowCompanion_map, Polynomial.map_pow]
    by_cases hj0 : j.val = 0
    · rw [dite_eq_left hj0, hj0, jordanChainShift_zero, Matrix.one_mulVec, add_zero]
      have hroot_pow : ((g.map (algebraMap F K)) ^ d).eval (lam c) = 0 := by
        rw [Polynomial.eval_pow, hroot_c, zero_pow (Nat.ne_of_gt hd)]
      have heig := rowCompanion_mulVec_powerVec_of_root
        ((hg.map (algebraMap F K)).pow d) hdeg_qd hroot_pow
      revert heig
      generalize hdk_gen : d * k = n_gen
      rw [hm] at hdk_gen
      subst hdk_gen
      intro heig
      exact heig
    · rw [dite_eq_right hj0]
      have hchain := rowCompanion_mulVec_jordanChainShift_of_dvd
        (hg.map (algebraMap F K)) hdeg_qd hroot_c (by omega) j.isLt
      revert hchain
      generalize hdk_gen : d * k = n_gen
      rw [hm] at hdk_gen
      subst hdk_gen
      intro hchain
      exact hchain
  rw [hLHS, Matrix.mul_assoc ((companionJordanIntertwiner g d).map (algebraMap F K)),
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCJ_colV]
  by_cases hj0 : j.val = 0
  · rw [dite_eq_left hj0, dite_eq_left hj0, add_zero, add_zero, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hcol_T j c]
  · rw [dite_eq_right hj0, dite_eq_right hj0, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcol_T j c, hcol_T ⟨j.val - 1, by omega⟩ c]

/-- Over a characteristic-zero field `F`, for a monic irreducible `g : F[X]` and `1 ≤ d`, the
intertwiner `companionJordanIntertwiner g d` is invertible (`IsUnit`). -/
theorem isUnit_companionJordanIntertwiner {F : Type*} [Field F] [CharZero F]
    {g : F[X]} (hg : g.Monic) (hirr : Irreducible g) {d : ℕ} (hd : 1 ≤ d) :
    IsUnit (companionJordanIntertwiner g d) := by
  let K := AlgebraicClosure F
  let k := g.natDegree
  let eProd : Fin d × Fin k ≃ Fin (d * k) := finProdFinEquiv
  have hk_pos : 0 < k := hirr.natDegree_pos
  have hsep : (g.map (algebraMap F K)).Separable := hirr.separable.map
  have hsplit : (g.map (algebraMap F K)).Splits := IsAlgClosed.splits _
  have hcard : (g.map (algebraMap F K)).roots.card = k := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, hg.natDegree_map]
  have hnodup : (g.map (algebraMap F K)).roots.Nodup := Polynomial.nodup_roots hsep
  let rlist := (g.map (algebraMap F K)).roots.toList
  have hrlen : rlist.length = k := by simp [rlist, hcard]
  let lam : Fin k → K := fun c ↦ rlist.get ⟨c.val, by omega⟩
  have hlam_inj : Function.Injective lam := by
    intro c₁ c₂ heq
    have hnd : rlist.Nodup := Multiset.coe_nodup.mp (by simpa [rlist] using hnodup)
    have hidx := (List.nodup_iff_injective_get.mp hnd) heq
    ext
    simpa using congr_arg Fin.val hidx
  have hlam_root : ∀ c : Fin k, g.eval₂ (algebraMap F K) (lam c) = 0 := by
    intro c
    have hmem : lam c ∈ (g.map (algebraMap F K)).roots :=
      Multiset.mem_toList.mp (List.get_mem _ _)
    rw [← Polynomial.eval_map]
    exact Polynomial.isRoot_of_mem_roots hmem
  let V : Matrix (Fin k) (Fin k) K := (Matrix.vandermonde lam)ᵀ
  have hV_unit : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_transpose,
      Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hne : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr (fun h ↦ hne (hlam_inj h.symm))
  let Vblk : Matrix (Fin (d * k)) (Fin (d * k)) K :=
    (Matrix.of fun p q : Fin d × Fin k ↦ if p.1 = q.1 then V p.2 q.2 else 0).reindex eProd eProd
  have hVblk_unit : IsUnit Vblk := by
    rcases hV_unit with ⟨uV, huV⟩
    let Vinv : Matrix (Fin k) (Fin k) K := (uV⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ).val
    have hVVinv : uV.val * Vinv = 1 := uV.mul_inv
    have hVinvV : Vinv * uV.val = 1 := uV.inv_mul
    let VblkInv : Matrix (Fin (d * k)) (Fin (d * k)) K :=
      (Matrix.of fun p q : Fin d × Fin k ↦ if p.1 = q.1 then Vinv p.2 q.2 else 0).reindex
        eProd eProd
    have hmul1 : Vblk * VblkInv = 1 := by
      ext idx₁ idx₂
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := eProd.surjective idx₁
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := eProd.surjective idx₂
      simp only [Vblk, VblkInv, ← huV, Matrix.mul_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply, Matrix.one_apply]
      rw [← eProd.sum_comp, Fintype.sum_prod_type]
      by_cases h1 : i₁ = j₁
      · subst h1
        rw [Finset.sum_eq_single i₁
          (fun l _ hne ↦ Finset.sum_eq_zero fun c' _ ↦ by simp [Ne.symm hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ hVVinv i₂ j₂
      · rw [ite_eq_right (fun h ↦ h1 (congr_arg Prod.fst (eProd.injective h)))]
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
        by_cases hli : l = i₁
        · subst hli; simp [h1]
        · simp [Ne.symm hli]
    have hmul2 : VblkInv * Vblk = 1 := by
      ext idx₁ idx₂
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := eProd.surjective idx₁
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := eProd.surjective idx₂
      simp only [Vblk, VblkInv, ← huV, Matrix.mul_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply, Matrix.one_apply]
      rw [← eProd.sum_comp, Fintype.sum_prod_type]
      by_cases h1 : i₁ = j₁
      · subst h1
        rw [Finset.sum_eq_single i₁
          (fun l _ hne ↦ Finset.sum_eq_zero fun c' _ ↦ by simp [Ne.symm hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ hVinvV i₂ j₂
      · rw [ite_eq_right (fun h ↦ h1 (congr_arg Prod.fst (eProd.injective h)))]
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
        by_cases hli : l = i₁
        · subst hli; simp [h1]
        · simp [Ne.symm hli]
    exact ⟨⟨Vblk, VblkInv, hmul1, hmul2⟩, rfl⟩
  suffices hTK : IsUnit ((companionJordanIntertwiner g d).map (algebraMap F K)) by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hTK ⊢
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hTK
    exact fun h0 ↦ hTK (by rw [h0, map_zero])
  suffices hProd : IsUnit ((companionJordanIntertwiner g d).map (algebraMap F K) * Vblk) by
    exact (IsUnit.mul_iff.mp hProd).1
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  suffices h0 : ∀ w : Fin (d * k) → K,
      ((companionJordanIntertwiner g d).map (algebraMap F K) * Vblk) *ᵥ w = 0 → w = 0 by
    have hdiff := h0 (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self])
    exact sub_eq_zero.mp hdiff
  intro w hw
  let Cq : Matrix (Fin (d * k)) (Fin (d * k)) K :=
    (rowCompanion (d * k) (g ^ d)).map (algebraMap F K)
  have hdk_pos : 0 < d * k := Nat.mul_pos (by omega) hk_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdk_pos)
  have hdeg_qd : ((g.map (algebraMap F K)) ^ d).natDegree = m + 1 := by
    rw [Polynomial.natDegree_pow, hg.natDegree_map]
    exact hm
  have hshift_action : ∀ (c : Fin k) (j : Fin d),
      (Cq - lam c • 1) *ᵥ (jordanChainShift (d * k) j.val *ᵥ powerVec (d * k) (lam c)) =
        if hj0 : j.val = 0 then 0
        else jordanChainShift (d * k) (j.val - 1) *ᵥ powerVec (d * k) (lam c) := by
    intro c j
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hroot_c : (g.map (algebraMap F K)).eval (lam c) = 0 := by
      rw [Polynomial.eval_map]; exact hlam_root c
    by_cases hj0 : j.val = 0
    · rw [dite_eq_left hj0, hj0, jordanChainShift_zero, Matrix.one_mulVec]
      have heig : Cq *ᵥ powerVec (d * k) (lam c) = lam c • powerVec (d * k) (lam c) := by
        rw [show Cq = rowCompanion (d * k) ((g.map (algebraMap F K)) ^ d) by
          simp [Cq, rowCompanion_map, Polynomial.map_pow]]
        have hroot_pow : ((g.map (algebraMap F K)) ^ d).eval (lam c) = 0 := by
          rw [Polynomial.eval_pow, hroot_c, zero_pow (Nat.ne_of_gt hd)]
        have heig' := rowCompanion_mulVec_powerVec_of_root
          ((hg.map (algebraMap F K)).pow d) hdeg_qd hroot_pow
        revert heig'
        generalize hdk_gen : d * k = n_gen
        rw [hm] at hdk_gen
        subst hdk_gen
        intro heig'
        exact heig'
      rw [heig, sub_self]
    · rw [dite_eq_right hj0]
      have hchain : Cq *ᵥ (jordanChainShift (d * k) j.val *ᵥ powerVec (d * k) (lam c)) =
          lam c • (jordanChainShift (d * k) j.val *ᵥ powerVec (d * k) (lam c)) +
            jordanChainShift (d * k) (j.val - 1) *ᵥ powerVec (d * k) (lam c) := by
        rw [show Cq = rowCompanion (d * k) ((g.map (algebraMap F K)) ^ d) by
          simp [Cq, rowCompanion_map, Polynomial.map_pow]]
        have hchain' := rowCompanion_mulVec_jordanChainShift_of_dvd
          (hg.map (algebraMap F K)) hdeg_qd hroot_c (by omega) j.isLt
        revert hchain'
        generalize hdk_gen : d * k = n_gen
        rw [hm] at hdk_gen
        subst hdk_gen
        intro hchain'
        exact hchain'
      rw [hchain, add_sub_cancel_left]
  have hpow_vanish : ∀ (c : Fin k) (r : ℕ) (j : Fin d), j.val < r →
      ((Cq - lam c • 1) ^ r) *ᵥ
        (jordanChainShift (d * k) j.val *ᵥ powerVec (d * k) (lam c)) = 0 := by
    intro c r
    induction r with
    | zero => intro _ hj; omega
    | succ r ih =>
      intro j hj
      rw [pow_succ, ← Matrix.mulVec_mulVec, hshift_action]
      split_ifs with hj0
      · rw [Matrix.mulVec_zero]
      · exact ih ⟨j.val - 1, by omega⟩ (by simp; omega)
  have hpow_exact : ∀ (c : Fin k) (r : ℕ) (hr : r < d),
      ((Cq - lam c • 1) ^ r) *ᵥ (jordanChainShift (d * k) r *ᵥ powerVec (d * k) (lam c)) =
        powerVec (d * k) (lam c) := by
    intro c r
    induction r with
    | zero =>
      intro _; simp [pow_zero, jordanChainShift_zero]
    | succ r ih =>
      intro hr
      rw [pow_succ, ← Matrix.mulVec_mulVec, hshift_action c ⟨r + 1, hr⟩, dite_eq_right (by simp)]
      exact ih (by omega)
  have hpow_other : ∀ (c' c : Fin k) (r : ℕ),
      ((Cq - lam c' • 1) ^ r) *ᵥ powerVec (d * k) (lam c) =
        (lam c - lam c') ^ r • powerVec (d * k) (lam c) := by
    intro c' c r
    induction r with
    | zero => simp [pow_zero]
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have heig : Cq *ᵥ powerVec (d * k) (lam c) = lam c • powerVec (d * k) (lam c) := by
        have h0 := hshift_action c ⟨0, hd⟩
        rw [dite_eq_left rfl, jordanChainShift_zero, Matrix.one_mulVec, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
        exact h0
      rw [heig, ← sub_smul, smul_smul, pow_succ, mul_comm]
  have hlist_other : ∀ (l : List (Fin k)) (c₀ : Fin k),
      (l.map fun c' ↦ (Cq - lam c' • 1) ^ d).prod *ᵥ powerVec (d * k) (lam c₀) =
        (l.map fun c' ↦ (lam c₀ - lam c') ^ d).prod • powerVec (d * k) (lam c₀) := by
    intro l c₀
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hpow_other a c₀ d, smul_smul,
        mul_comm (l.map fun c' ↦ (lam c₀ - lam c') ^ d).prod]
  have hcomm_sub : ∀ x y : K, Commute (Cq - x • 1) (Cq - y • 1) := by
    intro x y
    simp only [Commute, SemiconjBy, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul, smul_smul, mul_comm x y]
    abel
  have hw_expand : ∑ j : Fin d, ∑ c : Fin k,
      w (eProd (j, c)) • (jordanChainShift (d * k) j.val *ᵥ powerVec (d * k) (lam c)) = 0 := by
    have hw_basis : w = ∑ idx : Fin (d * k), w idx • Pi.single idx 1 := by
      ext idx
      simp [Pi.single_apply]
    rw [hw_basis, Matrix.mulVec_sum, ← eProd.sum_comp, Fintype.sum_prod_type] at hw
    have hcol_T : ∀ (j₀ : Fin d) (c₀ : Fin k),
        (((companionJordanIntertwiner g d).map (algebraMap F K) * Vblk) *ᵥ
          Pi.single (eProd (j₀, c₀)) 1) =
        jordanChainShift (d * k) j₀.val *ᵥ powerVec (d * k) (lam c₀) :=
      fun j₀ c₀ ↦ companionJordanIntertwiner_mulVec_single_mul_vandermonde hg d hlam_root j₀ c₀
    simpa only [Matrix.mulVec_smul, hcol_T] using hw
  have hw_step : ∀ (r : ℕ) (hr : r < d) (c₀ : Fin k),
      (∀ (r' : ℕ) (hr' : r' < d), r < r' → w (eProd (⟨r', hr'⟩, c₀)) = 0) →
      w (eProd (⟨r, hr⟩, c₀)) = 0 := by
    intro r hr c₀ hhigher
    let others : List (Fin k) := (Finset.univ.erase c₀).toList
    let ann : Matrix (Fin (d * k)) (Fin (d * k)) K :=
      (others.map fun c' ↦ (Cq - lam c' • 1) ^ d).prod * (Cq - lam c₀ • 1) ^ r
    have hann_apply := congr_arg (ann *ᵥ ·) hw_expand
    rw [Matrix.mulVec_zero] at hann_apply
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul] at hann_apply
    rw [Finset.sum_comm] at hann_apply
    have hother_zero : ∀ c ∈ Finset.univ, c ≠ c₀ →
        ∑ j : Fin d, w (eProd (j, c)) •
          (ann *ᵥ (jordanChainShift (d * k) j.val *ᵥ powerVec (d * k) (lam c))) = 0 := by
      intro c _ hcne
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hmem_others : c ∈ others :=
        Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hcne, Finset.mem_univ c⟩)
      have hkill_list : ∀ (l : List (Fin k)), c ∈ l →
          ((l.map fun c' ↦ (Cq - lam c' • 1) ^ d).prod * (Cq - lam c₀ • 1) ^ r) *ᵥ
            (jordanChainShift (d * k) j.val *ᵥ powerVec (d * k) (lam c)) = 0 := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons a l ihl =>
          simp only [List.map_cons, List.prod_cons]
          rcases List.mem_cons.mp hl with rfl | hmem_tail
          · have hcomm_c : Commute ((Cq - lam c • 1) ^ d)
                ((l.map fun c' ↦ (Cq - lam c' • 1) ^ d).prod * (Cq - lam c₀ • 1) ^ r) := by
              refine Commute.mul_right ?_ ((hcomm_sub (lam c) (lam c₀)).pow_pow d r)
              exact Commute.list_prod_right _ _ fun M hM ↦ by
                rcases List.mem_map.mp hM with ⟨c', _, rfl⟩
                exact (hcomm_sub (lam c) (lam c')).pow_pow d d
            rw [Matrix.mul_assoc ((Cq - lam c • 1) ^ d), hcomm_c.eq, ← Matrix.mulVec_mulVec,
              hpow_vanish c d j j.isLt, Matrix.mulVec_zero]
          · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ihl hmem_tail, Matrix.mulVec_zero]
      rw [hkill_list others hmem_others, smul_zero]
    rw [Finset.sum_eq_single c₀] at hann_apply
    · rw [Finset.sum_eq_single ⟨r, hr⟩] at hann_apply
      · dsimp [ann] at hann_apply
        rw [← Matrix.mulVec_mulVec, hpow_exact c₀ r hr, hlist_other, smul_smul] at hann_apply
        have h0 := congr_fun hann_apply ⟨0, hdk_pos⟩
        simp only [Pi.smul_apply, smul_eq_mul, powerVec_apply, pow_zero, mul_one,
          Pi.zero_apply, mul_eq_zero] at h0
        refine h0.resolve_right (List.prod_ne_zero fun hx ↦ ?_)
        rcases List.mem_map.mp hx with ⟨c', hc', h0'⟩
        have hcne : c' ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_toList.mp hc')).1
        exact pow_ne_zero d (sub_ne_zero.mpr fun heq ↦ hcne (hlam_inj heq.symm)) h0'
      · intro j _ hjne
        rcases lt_trichotomy j.val r with hlt | heq | hgt
        · dsimp [ann]
          rw [← Matrix.mulVec_mulVec, hpow_vanish c₀ r j hlt, Matrix.mulVec_zero, smul_zero]
        · exact absurd (Fin.ext heq) hjne
        · rw [hhigher j.val j.isLt hgt, zero_smul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro c hc hcne
      exact hother_zero c hc hcne
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hw_down : ∀ (s : ℕ) (r : ℕ) (hr : r < d), d - 1 - r ≤ s → ∀ c₀ : Fin k,
      w (eProd (⟨r, hr⟩, c₀)) = 0 := by
    intro s
    induction s with
    | zero =>
      intro r hr hs c₀
      exact hw_step r hr c₀ fun r' hr' hlt ↦ by omega
    | succ s ih =>
      intro r hr hs c₀
      exact hw_step r hr c₀ fun r' hr' hlt ↦ ih r' hr' (by omega) c₀
  ext idx
  obtain ⟨⟨j, c⟩, rfl⟩ := eProd.surjective idx
  exact hw_down (d - 1) j.val j.isLt (by omega) c

end SingleBlockReduction

section TransposeSimilarity

/-- The `m × m` symmetric Hankel-Bezout matrix `H_{r, c} = q.coeff (r + c + 1)` (for
`r + c + 1 ≤ m`, `0` otherwise) intertwining `(rowCompanion m q)ᵀ` and `rowCompanion m q`. -/
def hankelBezoutMat {R : Type*} [Semiring R] (m : ℕ) (q : R[X]) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r c ↦ if r.val + c.val + 1 ≤ m then q.coeff (r.val + c.val + 1) else 0

@[simp, grind =]
theorem hankelBezoutMat_apply {R : Type*} [Semiring R] (m : ℕ) (q : R[X]) (r c : Fin m) :
    hankelBezoutMat m q r c = if r.val + c.val + 1 ≤ m then q.coeff (r.val + c.val + 1) else 0 :=
  rfl

/-- `hankelBezoutMat m q` is invertible whenever `q` is monic of degree `m`. -/
theorem isUnit_hankelBezoutMat {R : Type*} [CommRing R] {m : ℕ} {q : R[X]} (hq : q.Monic)
    (hdeg : q.natDegree = m) :
    IsUnit (hankelBezoutMat m q) := by
  let U : Matrix (Fin m) (Fin m) R := (hankelBezoutMat m q).submatrix id Fin.revPerm
  have hU_ut : U.IsUpperTriangular := by
    intro r c hlt
    have hgt : c.val < r.val := hlt
    simp only [U, Matrix.submatrix_apply, id_eq, hankelBezoutMat_apply, Fin.revPerm_apply,
      Fin.val_rev]
    rw [ite_eq_right (by omega : ¬ r.val + (m - (c.val + 1)) + 1 ≤ m)]
  have hU_diag : ∀ r : Fin m, U r r = 1 := by
    intro r
    simp only [U, Matrix.submatrix_apply, id_eq, hankelBezoutMat_apply, Fin.revPerm_apply,
      Fin.val_rev]
    rw [ite_eq_left (by omega : r.val + (m - (r.val + 1)) + 1 ≤ m),
      show r.val + (m - (r.val + 1)) + 1 = m by omega, ← hdeg, hq.coeff_natDegree]
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_ut]
    simp [hU_diag]
  have hdetH : IsUnit (hankelBezoutMat m q).det := by
    have hsub : U = (hankelBezoutMat m q).reindex (Equiv.refl (Fin m)) Fin.revPerm := rfl
    have hd := Matrix.det_reindex (Equiv.refl (Fin m)) Fin.revPerm (hankelBezoutMat m q)
    rw [← hsub, hdetU] at hd
    have hunit_one : IsUnit (1 : R) := isUnit_one
    rw [hd] at hunit_one
    exact (IsUnit.mul_iff.mp hunit_one).2
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hdetH

/-- Intertwining identity `(rowCompanion m q)ᵀ * H = H * rowCompanion m q` for monic `q` of
degree `m`. -/
theorem rowCompanion_transpose_mul_hankelBezout {R : Type*} [CommRing R] {m : ℕ} {q : R[X]}
    (hq : q.Monic) (hdeg : q.natDegree = m) :
    (rowCompanion m q)ᵀ * hankelBezoutMat m q = hankelBezoutMat m q * rowCompanion m q := by
  cases m with
  | zero => ext r; exact r.elim0
  | succ m =>
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hqm1 : q.coeff (m + 1) = 1 := by rw [← hdeg, hq.coeff_natDegree]
    have hLHS : ∑ u : Fin (m + 1), (rowCompanion (m + 1) q)ᵀ r u * hankelBezoutMat (m + 1) q u c =
        (if hr0 : r.val = 0 then 0 else hankelBezoutMat (m + 1) q ⟨r.val - 1, by omega⟩ c) -
          q.coeff r.val * (if c.val = 0 then 1 else 0) := by
      simp only [Matrix.transpose_apply]
      by_cases hr0 : r.val = 0
      · rw [dite_eq_left hr0, zero_sub, Finset.sum_eq_single (Fin.last m)]
        · rw [rowCompanion_apply_last, neg_mul, hankelBezoutMat_apply, Fin.val_last]
          by_cases hc0 : c.val = 0
          · rw [ite_eq_left (by omega), ite_eq_left hc0, hc0, add_zero, hqm1, mul_one]
          · rw [ite_eq_right (by omega), ite_eq_right hc0, mul_zero, neg_zero]
        · intro u _ hne
          rw [rowCompanion_apply]
          split_ifs with h1 h2
          · omega
          · exact absurd (Fin.ext (by simp; omega)) hne
          · exact zero_mul _
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dite_eq_right hr0]
        let rPrev : Fin (m + 1) := ⟨r.val - 1, by omega⟩
        have hne_prev_last : rPrev ≠ Fin.last m := by
          intro h; have hv := congr_arg Fin.val h; simp [rPrev] at hv; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rPrev),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_prev_last.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ u ∈ (Finset.univ.erase rPrev).erase (Fin.last m),
            rowCompanion (m + 1) q u r * hankelBezoutMat (m + 1) q u c = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          have hu1 : u ≠ Fin.last m := (Finset.mem_erase.mp hu).1
          have hu2 : u ≠ rPrev := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          rw [rowCompanion_apply]
          split_ifs with h1 h2
          · exact absurd (Fin.ext (by simp [rPrev]; omega)) hu2
          · exact absurd (Fin.ext (by simp; omega)) hu1
          · exact zero_mul _
        rw [hrest, add_zero, rowCompanion_apply, ite_eq_left (by simp [rPrev]; omega), one_mul,
          rowCompanion_apply_last, neg_mul, ← sub_eq_add_neg]
        congr 1
        simp only [hankelBezoutMat_apply, Fin.val_last]
        by_cases hc0 : c.val = 0
        · rw [ite_eq_left (by omega), ite_eq_left hc0, hc0, add_zero, hqm1, mul_one]
        · rw [ite_eq_right (by omega), ite_eq_right hc0, mul_zero]
    have hRHS : ∑ u : Fin (m + 1), hankelBezoutMat (m + 1) q r u * rowCompanion (m + 1) q u c =
        (if hc0 : c.val = 0 then 0 else hankelBezoutMat (m + 1) q r ⟨c.val - 1, by omega⟩) -
          q.coeff c.val * (if r.val = 0 then 1 else 0) := by
      by_cases hc0 : c.val = 0
      · rw [dite_eq_left hc0, zero_sub, Finset.sum_eq_single (Fin.last m)]
        · rw [rowCompanion_apply_last, mul_neg, hankelBezoutMat_apply, Fin.val_last, mul_comm]
          by_cases hr0 : r.val = 0
          · rw [ite_eq_left (by omega), ite_eq_left hr0, hr0, zero_add, hqm1, mul_one]
          · rw [ite_eq_right (by omega), ite_eq_right hr0, mul_zero, neg_zero]
        · intro u _ hne
          rw [rowCompanion_apply]
          split_ifs with h1 h2
          · omega
          · exact absurd (Fin.ext (by simp; omega)) hne
          · exact mul_zero _
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dite_eq_right hc0]
        let cPrev : Fin (m + 1) := ⟨c.val - 1, by omega⟩
        have hne_prev_last : cPrev ≠ Fin.last m := by
          intro h; have hv := congr_arg Fin.val h; simp [cPrev] at hv; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cPrev),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_prev_last.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ u ∈ (Finset.univ.erase cPrev).erase (Fin.last m),
            hankelBezoutMat (m + 1) q r u * rowCompanion (m + 1) q u c = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          have hu1 : u ≠ Fin.last m := (Finset.mem_erase.mp hu).1
          have hu2 : u ≠ cPrev := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          rw [rowCompanion_apply]
          split_ifs with h1 h2
          · exact absurd (Fin.ext (by simp [cPrev]; omega)) hu2
          · exact absurd (Fin.ext (by simp; omega)) hu1
          · exact mul_zero _
        rw [hrest, add_zero, rowCompanion_apply, ite_eq_left (by simp [cPrev]; omega), mul_one,
          rowCompanion_apply_last, mul_neg, mul_comm (q.coeff _), ← sub_eq_add_neg]
        congr 1
        simp only [hankelBezoutMat_apply, Fin.val_last]
        by_cases hr0 : r.val = 0
        · rw [ite_eq_left (by omega), ite_eq_left hr0, hr0, zero_add, hqm1, one_mul]
        · rw [ite_eq_right (by omega), ite_eq_right hr0, zero_mul]
    rw [hLHS, hRHS]
    by_cases hr0 : r.val = 0 <;> by_cases hc0 : c.val = 0
    · simp [hr0, hc0]
    · rw [dite_eq_left hr0, dite_eq_right hc0, ite_eq_right hc0, ite_eq_left hr0,
        hankelBezoutMat_apply, ite_eq_left (by omega),
        show r.val + (c.val - 1) + 1 = c.val by omega, mul_one, mul_zero, sub_zero, sub_self]
    · rw [dite_eq_right hr0, dite_eq_left hc0, ite_eq_left hc0, ite_eq_right hr0,
        hankelBezoutMat_apply, ite_eq_left (by omega),
        show r.val - 1 + c.val + 1 = r.val by omega, mul_one, mul_zero, sub_zero, sub_self]
    · rw [dite_eq_right hr0, dite_eq_right hc0, ite_eq_right hc0, ite_eq_right hr0,
        hankelBezoutMat_apply, hankelBezoutMat_apply]
      have hidx : r.val - 1 + c.val + 1 = r.val + (c.val - 1) + 1 := by omega
      simp [hidx]

end TransposeSimilarity

end Papers.arxiv_2205_15682
