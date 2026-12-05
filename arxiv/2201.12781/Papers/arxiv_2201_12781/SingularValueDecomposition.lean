module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, David M. Alexander, Zhongming
   Chen, Chen Ling, Ziyan Luo, "Low Rank Approximation of Dual Complex Matrices",
   arXiv:2201.12781v1, https://arxiv.org/abs/2201.12781. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Papers.arxiv_2201_12781.HermitianEigenvalues
public import Papers.arxiv_2201_12781.UnitaryFrobenius

import PaperLib.Algebra.DualNumber.Matrix
import PaperLib.LinearAlgebra.Quaternion.DualComplexAdjoint
import PaperLib.LinearAlgebra.Quaternion.EckartYoung

/-!
# Singular Value Decomposition of Dual Complex Matrices

This module formalizes Section 5 of Qi, Alexander, Chen, Ling, and Luo (arXiv:2201.12781v1) on the
spectral structure of dual complex Gram matrices `Bᴴ * B` and the singular value decomposition
(SVD) of arbitrary rectangular dual complex matrices `B : Matrix (Fin m) (Fin n) ℂ[ε]`:

1. **Gram matrix spectral theorem**: for any `B : Matrix (Fin m) (Fin n) ℂ[ε]`, every dual
   eigenvalue of `Bᴴ * B` with vanishing standard part vanishes identically (`0 + 0 ε`), so every
   nonzero eigenvalue of `Bᴴ * B` is strictly positive and appreciable, yielding the existence and
   uniqueness of the multiplicity-grouped positive-appreciable diagonalization of `Bᴴ * B` padded
   with trailing zeros.
2. **Dual complex singular value decomposition**: existence of unitary matrices `Vhat` (`m × m`)
   and `Uhat` (`n × n`) diagonalizing `B` into a nonnegative nonincreasing real-dual rectangular
   diagonal `rectDiagonal m n (ofReal ∘ dualSingularValues B)`, uniqueness of the canonical
   singular value tuple `dualSingularValues B` across all ordered unitary rectangular
   diagonalizations, the `(r, t, Σ_t)` decomposition separating the `r` positive appreciable
   singular values from the `t - r` positive infinitesimal singular values together with its
   uniqueness, the outer-product sum expansion of `B`, and a concrete non-diagonal `Fin 3 × Fin 2`
   witness exhibiting both appreciable and infinitesimal singular values simultaneously.

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_12781`:

* `dualEigenvalues_conjTranspose_mul_self_nonneg`,
  `dualEigenvalues_conjTranspose_mul_self_eq_zero_of_fst_eq_zero`,
  `dualEigenvalues_conjTranspose_mul_self_pos_iff_fst_pos`,
  `isAppreciable_of_dualEigenvalues_conjTranspose_mul_self_ne_zero`: nonnegativity and
  vanishing of the infinitesimal part when the standard part of an eigenvalue of `Bᴴ * B` is zero.
* `exists_grouped_dualEigenvalues_conjTranspose_mul_self`,
  `exists_grouped_dualEigenvalues_of_eq_conjTranspose_mul_self`,
  `grouped_dualEigenvalues_conjTranspose_mul_self_unique`: existence and uniqueness of the
  positive-appreciable multiplicity-grouped unitary diagonalization of `Bᴴ * B`.
* `dualSingularValues`, `antitone_dualSingularValues`,
  `dualSingularValues_nonneg`, `dualSingularValues_zero`,
  `exists_dualSVD_rectDiagonal`,
  `exists_mul_rectDiagonal_dualSingularValues_mul_conjTranspose`,
  `dualEigenvalues_conjTranspose_mul_self_eq_dualSingularValues_sq`,
  `dualSingularValues_eq_of_unitary_rectDiagonal`: canonical sorted real-dual singular
  values, unitary rectangular diagonalization, Gram-eigenvalue relation, and uniqueness.
* `exists_dualSVD`, `eq_dualSingularValues_of_dualSVD`, `dualSVD_unique`,
  `eq_sum_vecMulVec_of_unitary_rectDiagonal`,
  `exists_fin_three_two_dualSVD_witness`: full `(r, t, Σ_t)` appreciable/infinitesimal SVD,
  uniqueness, outer-product expansion, and non-vacuity benchmark witness.

## Source correspondence

* Section 5 (`DCMbrain.tex`, lines 606–632):
  - , :
    `dualEigenvalues_conjTranspose_mul_self_eq_zero_of_fst_eq_zero`,
    `dualEigenvalues_conjTranspose_mul_self_pos_iff_fst_pos`,
    `isAppreciable_of_dualEigenvalues_conjTranspose_mul_self_ne_zero`,
    `exists_grouped_dualEigenvalues_conjTranspose_mul_self`,
    `exists_grouped_dualEigenvalues_of_eq_conjTranspose_mul_self`,
    `grouped_dualEigenvalues_conjTranspose_mul_self_unique`.
* Section 5 (`DCMbrain.tex`, lines 636–730):
  - , :
    `dualSingularValues`, `antitone_dualSingularValues`,
    `dualSingularValues_nonneg`, `exists_dualSVD_rectDiagonal`,
    `exists_mul_rectDiagonal_dualSingularValues_mul_conjTranspose`,
    `dualSingularValues_eq_of_unitary_rectDiagonal`, `exists_dualSVD`,
    `eq_dualSingularValues_of_dualSVD`, `dualSVD_unique`,
    `eq_sum_vecMulVec_of_unitary_rectDiagonal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12781

open Matrix DualNumber TrivSqZeroExt
open scoped Matrix ComplexOrder Papers.arxiv_2201_12781

/-! ### 1. Spectral theorem for dual complex Gram matrices `Bᴴ * B` -/

section GramSpectral

private lemma card_fin_lt {p k : ℕ} (hk : k ≤ p) :
    (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < k).card = k :=
  Finset.card_eq_of_bijective (fun j hj ↦ ⟨j, lt_of_lt_of_le hj hk⟩)
    (fun a ha ↦ ⟨a.1, (Finset.mem_filter.mp ha).2, Fin.ext rfl⟩)
    (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)

private lemma antitone_lt_iff_lt_card {α : Type*} [Preorder α] {p : ℕ} {f : Fin p → α}
    (hf : Antitone f) (c : α) [DecidablePred (fun i ↦ c < f i)] :
    ∀ j : Fin p, c < f j ↔ (j : ℕ) < (Finset.univ.filter fun i : Fin p ↦ c < f i).card := by
  let r := (Finset.univ.filter fun i : Fin p ↦ c < f i).card
  have hr_le : r ≤ p := (Finset.card_filter_le _ _).trans (by simp)
  have hsub : (Finset.univ.filter fun i : Fin p ↦ c < f i) =
      Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < r := by
    refine Finset.eq_of_subset_of_card_le
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩) (by rw [card_fin_lt hr_le])
    have hle : (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < j.1 + 1).card ≤ r :=
      Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le (Finset.mem_filter.mp hj).2
          (hf (Nat.le_of_lt_succ (Finset.mem_filter.mp hi).2))⟩
    rw [card_fin_lt j.2] at hle; omega
  exact fun j ↦ by simpa using Finset.ext_iff.mp hsub j

/-- Every dual eigenvalue of a Gram matrix `Bᴴ * B` is nonnegative in the Qi–Ling–Yan order. -/
theorem dualEigenvalues_conjTranspose_mul_self_nonneg {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ[ε]) (p : Fin n) :
    0 ≤ dualEigenvalues (isHermitian_conjTranspose_mul_self B) p :=
  ((isDualPosSemidef_iff_dualEigenvalues_nonneg
    (isHermitian_conjTranspose_mul_self B)).mp
    (isDualPosSemidef_conjTranspose_mul_self B)) p

/-- If a dual eigenvalue of `Bᴴ * B` has zero standard part, then its infinitesimal part also
vanishes, so the eigenvalue is `0`. -/
theorem dualEigenvalues_conjTranspose_mul_self_eq_zero_of_fst_eq_zero {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ[ε]) {p : Fin n}
    (hp : (dualEigenvalues (isHermitian_conjTranspose_mul_self B) p).fst = 0) :
    dualEigenvalues (isHermitian_conjTranspose_mul_self B) p = 0 := by
  set hH := isHermitian_conjTranspose_mul_self B
  set μ := dualEigenvalues hH p
  obtain ⟨U, hU, _, heig⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hH
  set u : Fin n → ℂ[ε] := fun i ↦ U i p
  have hU_du : IsDualUnitary U := (isDualUnitary_iff_mem_unitary U).mpr hU
  have hu_dot : star u ⬝ᵥ u = 1 := (isUnitDualVec_iff_dotProduct_self u).mp
    (((isDualUnitary_iff_isPartiallyDualUnitary U).mp hU_du).isUnitDualVec_col p)
  have heig_eq : (Bᴴ * B) *ᵥ u = ofReal μ • u :=
    ((isDualEigenpair_iff _ _ _).mp (heig p)).2
  have hsq : dualVecNorm (B *ᵥ u) ^ 2 = μ := by
    rw [← dualQuadForm_conjTranspose_mul_self B u]
    exact ofReal_injective (by
      rw [ofReal_dualQuadForm hH, heig_eq, dotProduct_smul, smul_eq_mul, hu_dot, mul_one])
  have hdf : (dualVecNorm (B *ᵥ u)).fst = 0 :=
    sq_eq_zero_iff.mp (by simpa [fst_pow, hp] using congrArg fst hsq)
  rw [← hsq]; ext <;> simp [sq, hdf]

/-- A dual eigenvalue of `Bᴴ * B` is strictly positive if and only if its standard part is strictly
positive. -/
theorem dualEigenvalues_conjTranspose_mul_self_pos_iff_fst_pos {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ[ε]) (p : Fin n) :
    0 < dualEigenvalues (isHermitian_conjTranspose_mul_self B) p ↔
      0 < (dualEigenvalues (isHermitian_conjTranspose_mul_self B) p).fst := by
  refine ⟨fun hpos ↦ ?_, fun hfst ↦ (lt_iff 0 _).mpr (Or.inl hfst)⟩
  exact lt_of_le_of_ne
    (fst_nonneg_of_nonneg (dualEigenvalues_conjTranspose_mul_self_nonneg B p))
    fun h0 ↦ hpos.ne' (dualEigenvalues_conjTranspose_mul_self_eq_zero_of_fst_eq_zero B h0.symm)

/-- Every nonzero dual eigenvalue of `Bᴴ * B` is appreciable. -/
theorem isAppreciable_of_dualEigenvalues_conjTranspose_mul_self_ne_zero {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ[ε]) {p : Fin n}
    (hp : dualEigenvalues (isHermitian_conjTranspose_mul_self B) p ≠ 0) :
    IsAppreciable (dualEigenvalues (isHermitian_conjTranspose_mul_self B) p) :=
  (isAppreciable_iff _).mpr fun h0 ↦
    hp (dualEigenvalues_conjTranspose_mul_self_eq_zero_of_fst_eq_zero B h0)

private def mkRealDual (a b : ℝ) : ℝ[ε] := ⟨a, b⟩

@[simp] private lemma fst_mkRealDual (a b : ℝ) : (mkRealDual a b).fst = a := rfl
@[simp] private lemma snd_mkRealDual (a b : ℝ) : (mkRealDual a b).snd = b := rfl

private lemma antitone_grouped_zero_pad {n s : ℕ} {k : Fin s → ℕ} {lam_st : Fin s → ℝ}
    {lam_inf : (i : Fin s) → Fin (k i) → ℝ} {e : (Σ i : Fin s, Fin (k i)) ≃ Fin (∑ i, k i)}
    (he : ∀ p q, Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) p q ↔ e p < e q)
    (hst : StrictAnti lam_st) (hpos : ∀ i, 0 < lam_st i) (hinf : ∀ i, Antitone (lam_inf i)) :
    Antitone (fun col : Fin n ↦
      if h : (col : ℕ) < ∑ i, k i then
        mkRealDual (lam_st (e.symm ⟨col, h⟩).1) (lam_inf (e.symm ⟨col, h⟩).1 (e.symm ⟨col, h⟩).2)
      else 0) := by
  intro p q hpq
  rcases hpq.lt_or_eq with hlt | rfl
  · dsimp only
    by_cases hq : (q : ℕ) < ∑ i, k i
    · have hp : (p : ℕ) < ∑ i, k i := lt_trans hlt hq
      rw [dite_eq_left hq, dite_eq_left hp]
      rcases hp_sym : e.symm ⟨p, hp⟩ with ⟨i₁, j₁⟩
      rcases hq_sym : e.symm ⟨q, hq⟩ with ⟨i₂, j₂⟩
      have hlex : Sigma.Lex (α := fun i ↦ Fin (k i)) (· < ·) (fun _ ↦ (· < ·))
          ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ := by rw [← hp_sym, ← hq_sym, he]; simpa using hlt
      rw [le_iff]; simp only [fst_mkRealDual, snd_mkRealDual]
      rcases Sigma.lex_iff.mp hlex with hi | ⟨heq, hj⟩
      · exact Or.inl (hst hi)
      · dsimp only at heq hj; subst heq; exact Or.inr ⟨rfl, hinf _ hj.le⟩
    · rw [dite_eq_right hq]
      by_cases hp : (p : ℕ) < ∑ i, k i
      · rw [dite_eq_left hp, le_iff]; exact Or.inl (hpos _)
      · rw [dite_eq_right hp]
  · exact le_rfl

/-- **Positive-appreciable multiplicity-grouped spectral decomposition of `Bᴴ * B`**: for any
`B : Matrix (Fin m) (Fin n) ℂ[ε]`, there exist a count `s` of distinct positive standard
eigenvalues, positive multiplicities `k : Fin s → ℕ` with `∑ i, k i ≤ n`, strictly decreasing
positive standard parts `lam_st : Fin s → ℝ`, nonincreasing infinitesimal parts
`lam_inf : (i : Fin s) → Fin (k i) → ℝ`, a lexicographic bijection
`e : (Σ i : Fin s, Fin (k i)) ≃ Fin (∑ i, k i)`, and a dual unitary matrix `U` diagonalizing
`Bᴴ * B` into the grouped appreciable eigenvalues followed by zeros. -/
theorem exists_grouped_dualEigenvalues_conjTranspose_mul_self {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    ∃ (s : ℕ) (k : Fin s → ℕ) (lam_st : Fin s → ℝ) (lam_inf : (i : Fin s) → Fin (k i) → ℝ)
      (e : (Σ i : Fin s, Fin (k i)) ≃ Fin (∑ i, k i)) (U : Matrix (Fin n) (Fin n) ℂ[ε]),
      IsDualUnitary U ∧
      (∀ p q, Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) p q ↔ e p < e q) ∧
      (∀ i, 0 < k i) ∧ (∑ i, k i) ≤ n ∧
      StrictAnti lam_st ∧ (∀ i, 0 < lam_st i) ∧
      (∀ i, Antitone (lam_inf i)) ∧
      Uᴴ * (Bᴴ * B) * U = diagonal fun col : Fin n ↦
        if h : (col : ℕ) < ∑ i, k i then
          ofReal
            ⟨lam_st (e.symm ⟨col, h⟩).1, lam_inf (e.symm ⟨col, h⟩).1 (e.symm ⟨col, h⟩).2⟩
        else 0 := by
  classical
  set hH := isHermitian_conjTranspose_mul_self B
  obtain ⟨r', k', lam_st', lam_inf', e', U, hU, he', hk', _, hst', hinf', _, hμ_eq, hdiag, _⟩ :=
    exists_grouped_dualEigenvalues hH
  let s := (Finset.univ.filter fun i : Fin r' ↦ 0 < lam_st' i).card
  have hs_le : s ≤ r' := (Finset.card_filter_le _ _).trans (by simp)
  have hs_iff : ∀ i : Fin r', 0 < lam_st' i ↔ (i : ℕ) < s :=
    antitone_lt_iff_lt_card hst'.antitone 0
  let k : Fin s → ℕ := fun i ↦ k' (Fin.castLE hs_le i)
  let lam_st : Fin s → ℝ := fun i ↦ lam_st' (Fin.castLE hs_le i)
  let lam_inf : (i : Fin s) → Fin (k i) → ℝ := fun i j ↦ lam_inf' (Fin.castLE hs_le i) j
  have hpos_iff_lt_s : ∀ col : Fin n,
      0 < (dualEigenvalues hH col).fst ↔ ((e'.symm col).1 : ℕ) < s := fun col ↦ by
    have h := congrArg fst (hμ_eq (e'.symm col).1 (e'.symm col).2)
    rw [show (dualEigenvalues hH col).fst = lam_st' (e'.symm col).1 by
      simpa [e'.apply_symm_apply] using h, hs_iff]
  let posSet := Finset.univ.filter fun col : Fin n ↦ 0 < (dualEigenvalues hH col).fst
  have hcard_pos : posSet.card = ∑ i : Fin s, k i := by
    have hcard_sigma : Fintype.card (Σ i : Fin s, Fin (k i)) = ∑ i : Fin s, k i := by simp
    rw [← Fintype.card_coe posSet, ← hcard_sigma]
    refine (Fintype.card_of_bijective (f := fun p : Σ i : Fin s, Fin (k i) ↦
      ⟨e' ⟨Fin.castLE hs_le p.1, p.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hpos_iff_lt_s, e'.symm_apply_apply]; exact p.1.2⟩⟩) ⟨?_, ?_⟩).symm
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      have hinj := Sigma.mk.inj_iff.mp (e'.injective (Subtype.ext_iff.mp h))
      have hi : i₁ = i₂ := Fin.ext (by simpa using congrArg Fin.val hinj.1)
      subst hi; exact Sigma.ext rfl hinj.2
    · rintro ⟨col, hcol⟩
      refine ⟨⟨⟨(e'.symm col).1, (hpos_iff_lt_s col).mp (Finset.mem_filter.mp hcol).2⟩,
        (e'.symm col).2⟩, Subtype.ext (by simp)⟩
  have hf_anti : Antitone (fun col : Fin n ↦ (dualEigenvalues hH col).fst) :=
    fun _ _ hpq ↦ fst_mono (antitone_dualEigenvalues hH hpq)
  have hcol_lt_sum : ∀ col : Fin n,
      (col : ℕ) < ∑ i, k i ↔ ((e'.symm col).1 : ℕ) < s := fun col ↦ by
    rw [← hcard_pos, ← antitone_lt_iff_lt_card hf_anti 0 col, hpos_iff_lt_s]
  have hsum_le : (∑ i, k i) ≤ n := hcard_pos ▸ (Finset.card_filter_le _ _).trans (by simp)
  have hrec : ∀ (p : Σ i' : Fin r', Fin (k' i')) (hp : (p.1 : ℕ) < s),
      (⟨Fin.castLE hs_le ⟨p.1, hp⟩, p.2⟩ : Σ i' : Fin r', Fin (k' i')) = p :=
    fun ⟨_, _⟩ _ ↦ rfl
  let fromSigma (p : Σ i : Fin s, Fin (k i)) : Fin (∑ i, k i) :=
    ⟨(e' ⟨Fin.castLE hs_le p.1, p.2⟩ : ℕ),
      by rw [hcol_lt_sum, e'.symm_apply_apply]; exact p.1.2⟩
  let toSigma (c : Fin (∑ i, k i)) : Σ i : Fin s, Fin (k i) :=
    let col : Fin n := ⟨c.1, lt_of_lt_of_le c.2 hsum_le⟩
    ⟨⟨(e'.symm col).1, (hcol_lt_sum col).mp c.2⟩, (e'.symm col).2⟩
  let e : (Σ i : Fin s, Fin (k i)) ≃ Fin (∑ i, k i) :=
    { toFun := fromSigma
      invFun := toSigma
      left_inv := fun ⟨i, j⟩ ↦ by
        have hcol : (⟨(fromSigma ⟨i, j⟩ : ℕ), lt_of_lt_of_le (fromSigma ⟨i, j⟩).2 hsum_le⟩ :
            Fin n) = e' ⟨Fin.castLE hs_le i, j⟩ := Fin.ext rfl
        have h1 : (⟨Fin.castLE hs_le (toSigma (fromSigma ⟨i, j⟩)).1,
            (toSigma (fromSigma ⟨i, j⟩)).2⟩ : Σ i' : Fin r', Fin (k' i')) =
            ⟨Fin.castLE hs_le i, j⟩ :=
          (hrec _ _).trans (by rw [hcol, e'.symm_apply_apply])
        have hinj := Sigma.mk.inj_iff.mp h1
        have hi : (toSigma (fromSigma ⟨i, j⟩)).1 = i :=
          Fin.ext (by simpa using congrArg Fin.val hinj.1)
        exact Sigma.ext hi hinj.2
      right_inv := fun c ↦ Fin.ext (congrArg (Fin.val (n := n))
        ((congrArg e' (hrec (e'.symm ⟨c.1, lt_of_lt_of_le c.2 hsum_le⟩)
          ((hcol_lt_sum _).mp c.2))).trans (e'.apply_symm_apply _))) }
  have he_lex : ∀ p q : Σ i : Fin s, Fin (k i),
      Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) p q ↔ e p < e q := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    have hcast : Sigma.Lex (α := fun i ↦ Fin (k i)) (· < ·) (fun _ ↦ (· < ·)) ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↔
        Sigma.Lex (α := fun i ↦ Fin (k' i)) (· < ·) (fun _ ↦ (· < ·))
          ⟨Fin.castLE hs_le i₁, j₁⟩ ⟨Fin.castLE hs_le i₂, j₂⟩ := by
      simp only [Sigma.lex_iff, Fin.ext_iff]
      refine or_congr Iff.rfl ⟨fun ⟨h, hj⟩ ↦ ⟨h, ?_⟩, fun ⟨h, hj⟩ ↦ ⟨h, ?_⟩⟩
      · have hi : i₁ = i₂ := Fin.ext h; subst hi; exact hj
      · have hi : i₁ = i₂ := Fin.ext h; subst hi; exact hj
    rw [hcast, he']; rfl
  refine ⟨s, k, lam_st, lam_inf, e, U, (isDualUnitary_iff_mem_unitary U).mpr hU, he_lex,
    fun i ↦ hk' (Fin.castLE hs_le i), hsum_le, fun _ _ h ↦ hst' (by simpa using h),
    fun i ↦ (hs_iff (Fin.castLE hs_le i)).mpr i.2, fun i ↦ hinf' (Fin.castLE hs_le i), ?_⟩
  rw [hdiag]; congr 1; funext col
  by_cases h : (col : ℕ) < ∑ i, k i
  · rw [dite_eq_left h]; dsimp only [Function.comp_apply]; congr 1
    have hcol_eq : (⟨(col : ℕ), lt_of_lt_of_le h hsum_le⟩ : Fin n) = col := Fin.ext rfl
    have heig := hμ_eq (Fin.castLE hs_le (e.symm ⟨col, h⟩).1) (e.symm ⟨col, h⟩).2
    have hsigma : (⟨Fin.castLE hs_le (e.symm ⟨col, h⟩).1, (e.symm ⟨col, h⟩).2⟩ :
        Σ i : Fin r', Fin (k' i)) = e'.symm col :=
      (hrec (e'.symm ⟨(col : ℕ), lt_of_lt_of_le h hsum_le⟩) _).trans (congrArg e'.symm hcol_eq)
    rwa [hsigma, e'.apply_symm_apply] at heig
  · rw [dite_eq_right h]; dsimp only [Function.comp_apply]
    have hnot_pos : ¬0 < (dualEigenvalues hH col).fst := by
      rwa [hpos_iff_lt_s, ← hcol_lt_sum]
    have hf0 : (dualEigenvalues hH col).fst = 0 := le_antisymm (not_lt.mp hnot_pos)
      (fst_nonneg_of_nonneg (dualEigenvalues_conjTranspose_mul_self_nonneg B col))
    rw [dualEigenvalues_conjTranspose_mul_self_eq_zero_of_fst_eq_zero B hf0, map_zero]

/-- Explicit `A = Bᴴ * B` formulation of the positive-appreciable multiplicity-grouped spectral
decomposition. -/
theorem exists_grouped_dualEigenvalues_of_eq_conjTranspose_mul_self {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ[ε]) {A : Matrix (Fin n) (Fin n) ℂ[ε]} (hA : A = Bᴴ * B) :
    ∃ (s : ℕ) (k : Fin s → ℕ) (lam_st : Fin s → ℝ) (lam_inf : (i : Fin s) → Fin (k i) → ℝ)
      (e : (Σ i : Fin s, Fin (k i)) ≃ Fin (∑ i, k i)) (U : Matrix (Fin n) (Fin n) ℂ[ε]),
      IsDualUnitary U ∧
      (∀ p q, Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) p q ↔ e p < e q) ∧
      (∀ i, 0 < k i) ∧ (∑ i, k i) ≤ n ∧
      StrictAnti lam_st ∧ (∀ i, 0 < lam_st i) ∧
      (∀ i, Antitone (lam_inf i)) ∧
      Uᴴ * A * U = diagonal fun col : Fin n ↦
        if h : (col : ℕ) < ∑ i, k i then
          ofReal
            ⟨lam_st (e.symm ⟨col, h⟩).1, lam_inf (e.symm ⟨col, h⟩).1 (e.symm ⟨col, h⟩).2⟩
        else 0 := by
  subst hA; exact exists_grouped_dualEigenvalues_conjTranspose_mul_self B

/-- **Uniqueness of the positive-appreciable grouped spectral decomposition of `Bᴴ * B`**: any two
such unitary diagonalizations match `dualEigenvalues (isHermitian_conjTranspose_mul_self B)` and
agree in group count `s`, standard parts `lam_st`, multiplicities `k`, infinitesimal parts
`lam_inf`, and lexicographic index bijection `e`. -/
theorem grouped_dualEigenvalues_conjTranspose_mul_self_unique {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ[ε])
    {s₁ s₂ : ℕ} {k₁ : Fin s₁ → ℕ} {k₂ : Fin s₂ → ℕ}
    {lam_st₁ : Fin s₁ → ℝ} {lam_st₂ : Fin s₂ → ℝ}
    {lam_inf₁ : (i : Fin s₁) → Fin (k₁ i) → ℝ} {lam_inf₂ : (i : Fin s₂) → Fin (k₂ i) → ℝ}
    (hsum₁ : (∑ i, k₁ i) ≤ n) (hsum₂ : (∑ i, k₂ i) ≤ n)
    {e₁ : (Σ i : Fin s₁, Fin (k₁ i)) ≃ Fin (∑ i, k₁ i)}
    {e₂ : (Σ i : Fin s₂, Fin (k₂ i)) ≃ Fin (∑ i, k₂ i)}
    {U₁ U₂ : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hU₁ : IsDualUnitary U₁) (hU₂ : IsDualUnitary U₂)
    (he₁ : ∀ p q, Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) p q ↔ e₁ p < e₁ q)
    (he₂ : ∀ p q, Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) p q ↔ e₂ p < e₂ q)
    (hk₁ : ∀ i, 0 < k₁ i) (hk₂ : ∀ i, 0 < k₂ i)
    (hst₁ : StrictAnti lam_st₁) (hst₂ : StrictAnti lam_st₂)
    (hpos₁ : ∀ i, 0 < lam_st₁ i) (hpos₂ : ∀ i, 0 < lam_st₂ i)
    (hinf₁ : ∀ i, Antitone (lam_inf₁ i)) (hinf₂ : ∀ i, Antitone (lam_inf₂ i))
    (hdiag₁ : U₁ᴴ * (Bᴴ * B) * U₁ = diagonal fun col : Fin n ↦
      if h : (col : ℕ) < ∑ i, k₁ i then
        ofReal
          ⟨lam_st₁ (e₁.symm ⟨col, h⟩).1, lam_inf₁ (e₁.symm ⟨col, h⟩).1 (e₁.symm ⟨col, h⟩).2⟩
      else 0)
    (hdiag₂ : U₂ᴴ * (Bᴴ * B) * U₂ = diagonal fun col : Fin n ↦
      if h : (col : ℕ) < ∑ i, k₂ i then
        ofReal
          ⟨lam_st₂ (e₂.symm ⟨col, h⟩).1, lam_inf₂ (e₂.symm ⟨col, h⟩).1 (e₂.symm ⟨col, h⟩).2⟩
      else 0) :
    (fun col : Fin n ↦ if h : (col : ℕ) < ∑ i, k₁ i then
        (⟨lam_st₁ (e₁.symm ⟨col, h⟩).1, lam_inf₁ (e₁.symm ⟨col, h⟩).1 (e₁.symm ⟨col, h⟩).2⟩ : ℝ[ε])
        else 0) = dualEigenvalues (isHermitian_conjTranspose_mul_self B) ∧
      (fun col : Fin n ↦ if h : (col : ℕ) < ∑ i, k₂ i then
        (⟨lam_st₂ (e₂.symm ⟨col, h⟩).1, lam_inf₂ (e₂.symm ⟨col, h⟩).1 (e₂.symm ⟨col, h⟩).2⟩ : ℝ[ε])
        else 0) = dualEigenvalues (isHermitian_conjTranspose_mul_self B) ∧
      s₁ = s₂ ∧
      (∀ (i₁ : Fin s₁) (i₂ : Fin s₂), (i₁ : ℕ) = (i₂ : ℕ) →
        lam_st₁ i₁ = lam_st₂ i₂ ∧ k₁ i₁ = k₂ i₂ ∧
          ∀ (j₁ : Fin (k₁ i₁)) (j₂ : Fin (k₂ i₂)), (j₁ : ℕ) = (j₂ : ℕ) →
            lam_inf₁ i₁ j₁ = lam_inf₂ i₂ j₂ ∧ (e₁ ⟨i₁, j₁⟩ : ℕ) = (e₂ ⟨i₂, j₂⟩ : ℕ)) := by
  classical
  set hH := isHermitian_conjTranspose_mul_self B
  let μ₁ : Fin n → ℝ[ε] := fun col ↦ if h : (col : ℕ) < ∑ i, k₁ i then
    mkRealDual (lam_st₁ (e₁.symm ⟨col, h⟩).1) (lam_inf₁ (e₁.symm ⟨col, h⟩).1 (e₁.symm ⟨col, h⟩).2)
    else 0
  let μ₂ : Fin n → ℝ[ε] := fun col ↦ if h : (col : ℕ) < ∑ i, k₂ i then
    mkRealDual (lam_st₂ (e₂.symm ⟨col, h⟩).1) (lam_inf₂ (e₂.symm ⟨col, h⟩).1 (e₂.symm ⟨col, h⟩).2)
    else 0
  have hcast : ∀ {s : ℕ} {k : Fin s → ℕ} {lst : Fin s → ℝ} {linf : (i : Fin s) → Fin (k i) → ℝ}
      {e : (Σ i : Fin s, Fin (k i)) ≃ Fin (∑ i, k i)} (col : Fin n),
      (if h : (col : ℕ) < ∑ i, k i then
        ofReal ⟨lst (e.symm ⟨col, h⟩).1, linf (e.symm ⟨col, h⟩).1 (e.symm ⟨col, h⟩).2⟩
      else 0) = ofReal (if h : (col : ℕ) < ∑ i, k i then
        mkRealDual (lst (e.symm ⟨col, h⟩).1) (linf (e.symm ⟨col, h⟩).1 (e.symm ⟨col, h⟩).2)
        else 0) := by
    intro s k lst linf e col
    by_cases h : (col : ℕ) < ∑ i, k i
    · rw [dite_eq_left h, dite_eq_left h]; rfl
    · rw [dite_eq_right h, dite_eq_right h, map_zero]
  have hμ₁_eq : μ₁ = dualEigenvalues hH :=
    dualEigenvalues_eq_of_unitary_diagonal hH (antitone_grouped_zero_pad he₁ hst₁ hpos₁ hinf₁)
      ((isDualUnitary_iff_mem_unitary U₁).mp hU₁) (hdiag₁.trans (congrArg diagonal (funext hcast)))
  have hμ₂_eq : μ₂ = dualEigenvalues hH :=
    dualEigenvalues_eq_of_unitary_diagonal hH (antitone_grouped_zero_pad he₂ hst₂ hpos₂ hinf₂)
      ((isDualUnitary_iff_mem_unitary U₂).mp hU₂) (hdiag₂.trans (congrArg diagonal (funext hcast)))
  have hrange_of : ∀ {s : ℕ} {k : Fin s → ℕ} {lst : Fin s → ℝ}
      {linf : (i : Fin s) → Fin (k i) → ℝ} (hsum : (∑ i, k i) ≤ n)
      {e : (Σ i : Fin s, Fin (k i)) ≃ Fin (∑ i, k i)} (μ : Fin n → ℝ[ε]),
      (∀ col, μ col = if h : (col : ℕ) < ∑ i, k i then
        mkRealDual (lst (e.symm ⟨col, h⟩).1) (linf (e.symm ⟨col, h⟩).1 (e.symm ⟨col, h⟩).2)
        else 0) →
      (∀ i, 0 < k i) → StrictAnti lst → (∀ i, 0 < lst i) → μ = dualEigenvalues hH →
      Set.range lst = {c : ℝ | 0 < c ∧ c ∈ Set.range (fst ∘ dualEigenvalues hH)} ∧
        (Set.range lst).ncard = s := by
    intro s k lst linf hsum e μ hμ_def hk hst hpos hμ
    refine ⟨?_, by rw [← Set.image_univ, Set.ncard_image_of_injective _ hst.injective,
      Set.ncard_univ, Nat.card_fin]⟩
    ext c; simp only [Set.mem_range, Set.mem_ofPred_eq, Function.comp_apply, ← hμ]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨hc_pos, col, hcol⟩ ↦ ?_⟩
    · subst hi
      refine ⟨hpos i, ⟨(e ⟨i, ⟨0, hk i⟩⟩ : ℕ), lt_of_lt_of_le (e ⟨i, ⟨0, hk i⟩⟩).2 hsum⟩, ?_⟩
      rw [hμ_def, dite_eq_left (e ⟨i, ⟨0, hk i⟩⟩).2]; simp
    · rw [hμ_def col] at hcol
      by_cases h : (col : ℕ) < ∑ i, k i
      · rw [dite_eq_left h] at hcol; exact ⟨(e.symm ⟨col, h⟩).1, by simpa using hcol⟩
      · rw [dite_eq_right h, fst_zero] at hcol
        exact False.elim (lt_irrefl _ (hcol ▸ hc_pos))
  obtain ⟨hr₁, hc₁⟩ := hrange_of hsum₁ μ₁ (fun _ ↦ rfl) hk₁ hst₁ hpos₁ hμ₁_eq
  obtain ⟨hr₂, hc₂⟩ := hrange_of hsum₂ μ₂ (fun _ ↦ rfl) hk₂ hst₂ hpos₂ hμ₂_eq
  have hrange : Set.range lam_st₁ = Set.range lam_st₂ := hr₁.trans hr₂.symm
  have hs_eq : s₁ = s₂ := by rw [← hc₁, hrange, hc₂]
  subst hs_eq
  have hlam_st_eq : lam_st₁ = lam_st₂ := by
    have hsm₁ : StrictMono (OrderDual.toDual ∘ lam_st₁) := fun _ _ h ↦ hst₁ h
    have hsm₂ : StrictMono (OrderDual.toDual ∘ lam_st₂) := fun _ _ h ↦ hst₂ h
    have hod_eq : OrderDual.toDual ∘ lam_st₁ = OrderDual.toDual ∘ lam_st₂ := by
      rw [← hsm₁.range_inj_of_wellFoundedLT hsm₂]; simp [Set.range_comp, hrange]
    exact funext fun i ↦ congrArg OrderDual.ofDual (congrFun hod_eq i)
  subst hlam_st_eq
  have hcard_block : ∀ {k : Fin s₁ → ℕ} {linf : (i : Fin s₁) → Fin (k i) → ℝ}
      (hsum : (∑ i, k i) ≤ n) {e : (Σ i : Fin s₁, Fin (k i)) ≃ Fin (∑ i, k i)},
      (fun col : Fin n ↦ if h : (col : ℕ) < ∑ i, k i then
        mkRealDual (lam_st₁ (e.symm ⟨col, h⟩).1) (linf (e.symm ⟨col, h⟩).1 (e.symm ⟨col, h⟩).2)
        else 0) = dualEigenvalues hH →
      ∀ i : Fin s₁,
        k i = Fintype.card {p : Fin n // (dualEigenvalues hH p).fst = lam_st₁ i} := by
    intro k linf hsum e hμ i; rw [← Fintype.card_fin (k i)]
    refine Fintype.card_of_bijective (f := fun j : Fin (k i) ↦
      ⟨⟨(e ⟨i, j⟩ : ℕ), lt_of_lt_of_le (e ⟨i, j⟩).2 hsum⟩,
        by rw [← hμ]; simp [(e ⟨i, j⟩).2]⟩) ⟨fun j₁ j₂ h ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · have heq : e ⟨i, j₁⟩ = e ⟨i, j₂⟩ := Fin.ext (by simpa using congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective heq)).2
    · rw [← hμ] at hp
      by_cases hlt : (p : ℕ) < ∑ m', k m'
      · simp only [hlt, ↓reduceDIte, fst_mkRealDual] at hp
        rcases hp' : e.symm ⟨p, hlt⟩ with ⟨i', j'⟩
        have hii : i' = i := hst₁.injective (by simpa [hp'] using hp)
        subst hii
        exact ⟨j', Subtype.ext (Fin.ext (by simpa using congrArg Fin.val (congrArg e hp'.symm)))⟩
      · simp only [hlt, ↓reduceDIte, fst_zero] at hp
        exact False.elim (lt_irrefl _ (hp ▸ hpos₁ i))
  have hk_eq : k₁ = k₂ :=
    funext fun i ↦ (hcard_block hsum₁ hμ₁_eq i).trans (hcard_block hsum₂ hμ₂_eq i).symm
  subst hk_eq
  have he_eq : e₁ = e₂ := by
    let φ : Fin (∑ i, k₁ i) ≃ Fin (∑ i, k₁ i) := e₂.symm.trans e₁
    have hφ_mono : StrictMono φ := fun p q hpq ↦
      (he₁ _ _).mp ((he₂ _ _).mpr (by simpa using hpq))
    let oiso : Fin (∑ i, k₁ i) ≃o Fin (∑ i, k₁ i) :=
      ⟨φ, ⟨fun h ↦ hφ_mono.le_iff_le.mp h, fun h ↦ hφ_mono.monotone h⟩⟩
    have hoiso : oiso = OrderIso.refl _ := Subsingleton.elim _ _
    exact Equiv.ext fun x ↦ by
      simpa [oiso, φ] using congrArg (fun f : Fin (∑ i, k₁ i) ≃o Fin (∑ i, k₁ i) ↦ f (e₂ x)) hoiso
  subst he_eq
  have hret₁ : (fun col : Fin n ↦ if h : (col : ℕ) < ∑ i, k₁ i then
      (⟨lam_st₁ (e₁.symm ⟨col, h⟩).1, lam_inf₁ (e₁.symm ⟨col, h⟩).1 (e₁.symm ⟨col, h⟩).2⟩ : ℝ[ε])
      else 0) = μ₁ := funext fun col ↦ by by_cases h : (col : ℕ) < ∑ i, k₁ i <;> [rfl; rfl]
  have hret₂ : (fun col : Fin n ↦ if h : (col : ℕ) < ∑ i, k₁ i then
      (⟨lam_st₁ (e₁.symm ⟨col, h⟩).1, lam_inf₂ (e₁.symm ⟨col, h⟩).1 (e₁.symm ⟨col, h⟩).2⟩ : ℝ[ε])
      else 0) = μ₂ := funext fun col ↦ by by_cases h : (col : ℕ) < ∑ i, k₁ i <;> [rfl; rfl]
  refine ⟨hret₁.trans hμ₁_eq, hret₂.trans hμ₂_eq, rfl, fun i₁ i₂ hi ↦ ?_⟩
  have hii : i₁ = i₂ := Fin.ext hi; subst hii
  refine ⟨rfl, rfl, fun j₁ j₂ hj ↦ ?_⟩
  have hjj : j₁ = j₂ := Fin.ext hj; subst hjj
  let col : Fin n := ⟨(e₁ ⟨i₁, j₁⟩ : ℕ), lt_of_lt_of_le (e₁ ⟨i₁, j₁⟩).2 hsum₁⟩
  have hval : μ₁ col = μ₂ col := by rw [hμ₁_eq, hμ₂_eq]
  have hlt : (col : ℕ) < ∑ i, k₁ i := (e₁ ⟨i₁, j₁⟩).2
  dsimp only [μ₁, μ₂] at hval; rw [dite_eq_left hlt, dite_eq_left hlt] at hval
  have hfin : (⟨(col : ℕ), hlt⟩ : Fin (∑ i, k₁ i)) = e₁ ⟨i₁, j₁⟩ := Fin.ext rfl
  rw [hfin, e₁.symm_apply_apply] at hval
  exact ⟨by simpa using congrArg snd hval, rfl⟩

end GramSpectral

/-! ### 2. Construction of the dual complex singular value decomposition -/

section DualSVDConstruction

private lemma conjTranspose_extendDualCols_mul_extendDualCols {R : Type*} [Semiring R]
    [StarRing R] {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (X₁ : Matrix (Fin m) (Fin r) R) (X₂ : Matrix (Fin m) (Fin (m - r)) R)
    (B : Matrix (Fin m) (Fin n) R)
    (Y₁ : Matrix (Fin n) (Fin r) R) (Y₂ : Matrix (Fin n) (Fin (n - r)) R) :
    (∀ (i : Fin m) (j : Fin n) (hi : (i : ℕ) < r) (hj : (j : ℕ) < r),
      ((extendDualCols hr_m X₁ X₂)ᴴ * B * extendDualCols hr_n Y₁ Y₂) i j =
        (X₁ᴴ * B * Y₁) ⟨i, hi⟩ ⟨j, hj⟩) ∧
    (∀ (i : Fin m) (j : Fin n) (hi : (i : ℕ) < r) (hj : r ≤ (j : ℕ)),
      ((extendDualCols hr_m X₁ X₂)ᴴ * B * extendDualCols hr_n Y₁ Y₂) i j =
        (X₁ᴴ * B * Y₂) ⟨i, hi⟩ ⟨(j : ℕ) - r, by omega⟩) ∧
    (∀ (i : Fin m) (j : Fin n) (hi : r ≤ (i : ℕ)) (hj : (j : ℕ) < r),
      ((extendDualCols hr_m X₁ X₂)ᴴ * B * extendDualCols hr_n Y₁ Y₂) i j =
        (X₂ᴴ * B * Y₁) ⟨(i : ℕ) - r, by omega⟩ ⟨j, hj⟩) ∧
    (∀ (i : Fin m) (j : Fin n) (hi : r ≤ (i : ℕ)) (hj : r ≤ (j : ℕ)),
      ((extendDualCols hr_m X₁ X₂)ᴴ * B * extendDualCols hr_n Y₁ Y₂) i j =
        (X₂ᴴ * B * Y₂) ⟨(i : ℕ) - r, by omega⟩ ⟨(j : ℕ) - r, by omega⟩) :=
  ⟨fun _ _ hi hj ↦ by simp [Matrix.mul_apply, conjTranspose_apply, extendDualCols_apply_of_lt,
      hi, hj],
   fun _ _ hi hj ↦ by simp [Matrix.mul_apply, conjTranspose_apply, extendDualCols_apply_of_lt,
      extendDualCols_apply_of_le, hi, hj],
   fun _ _ hi hj ↦ by simp [Matrix.mul_apply, conjTranspose_apply, extendDualCols_apply_of_lt,
      extendDualCols_apply_of_le, hi, hj],
   fun _ _ hi hj ↦ by simp [Matrix.mul_apply, conjTranspose_apply, extendDualCols_apply_of_le,
      hi, hj]⟩

private lemma isDualUnitary_extendDualCols_mul_map_inl {p r : ℕ} (hr : r ≤ p)
    {A₁ : Matrix (Fin p) (Fin r) ℂ[ε]} {A₂ : Matrix (Fin p) (Fin (p - r)) ℂ[ε]}
    {W : Matrix (Fin (p - r)) (Fin (p - r)) ℂ}
    (hA : IsDualUnitary (extendDualCols hr A₁ A₂))
    (hW : W ∈ unitary (Matrix (Fin (p - r)) (Fin (p - r)) ℂ)) :
    IsDualUnitary (extendDualCols hr A₁ (A₂ * W.map inl)) := by
  obtain ⟨hA₁₁, hA₁₂, hA₂₂⟩ := (isDualUnitary_extendDualCols_iff hr A₁ A₂).mp hA
  have hWH_W : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
  have hmap_conj : (W.map (inl : ℂ → ℂ[ε]))ᴴ = Wᴴ.map inl := by
    ext a b : 2 <;> simp [conjTranspose_apply]
  have hmap_one : (1 : Matrix (Fin (p - r)) (Fin (p - r)) ℂ).map (inl : ℂ → ℂ[ε]) = 1 := by
    ext a b : 2 <;> by_cases h : a = b <;> simp [Matrix.one_apply, h]
  rw [isDualUnitary_extendDualCols_iff]
  refine ⟨hA₁₁, by rw [← Matrix.mul_assoc, hA₁₂, Matrix.zero_mul], ?_⟩
  rw [conjTranspose_mul, hmap_conj, Matrix.mul_assoc, ← Matrix.mul_assoc A₂ᴴ A₂, hA₂₂,
    Matrix.one_mul, map_inl_mul_map_inl, hWH_W, hmap_one]

private lemma exists_appreciable_block_svd {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    ∃ (r : ℕ) (hr_m : r ≤ m) (hr_n : r ≤ n) (σ₁ : Fin r → ℝ[ε])
      (V₁ : Matrix (Fin m) (Fin r) ℂ[ε]) (V₂ : Matrix (Fin m) (Fin (m - r)) ℂ[ε])
      (U₁ : Matrix (Fin n) (Fin r) ℂ[ε]) (U₂ : Matrix (Fin n) (Fin (n - r)) ℂ[ε])
      (G : Matrix (Fin (m - r)) (Fin (n - r)) ℂ),
      Antitone σ₁ ∧ (∀ j, 0 < (σ₁ j).fst) ∧
      IsDualUnitary (extendDualCols hr_m V₁ V₂) ∧
      IsDualUnitary (extendDualCols hr_n U₁ U₂) ∧
      V₁ᴴ * B * U₁ = diagonal (ofReal ∘ σ₁) ∧
      V₁ᴴ * B * U₂ = 0 ∧ V₂ᴴ * B * U₁ = 0 ∧ V₂ᴴ * B * U₂ = G.map inr := by
  classical
  set hH := isHermitian_conjTranspose_mul_self B
  set eig := dualEigenvalues hH
  obtain ⟨U, hU_mem, hU_diag, _⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hH
  have hU : IsDualUnitary U := (isDualUnitary_iff_mem_unitary U).mpr hU_mem
  let r := (Finset.univ.filter fun p : Fin n ↦ 0 < (eig p).fst).card
  have hr_n : r ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  have hf_anti : Antitone (fun p : Fin n ↦ (eig p).fst) :=
    fun _ _ hpq ↦ fst_mono (antitone_dualEigenvalues hH hpq)
  have hr_iff : ∀ p : Fin n, 0 < (eig p).fst ↔ (p : ℕ) < r := antitone_lt_iff_lt_card hf_anti 0
  have heig_zero : ∀ p : Fin n, r ≤ (p : ℕ) → eig p = 0 := fun p hp ↦
    dualEigenvalues_conjTranspose_mul_self_eq_zero_of_fst_eq_zero B
      (le_antisymm (not_lt.mp (mt (hr_iff p).mp (not_lt.mpr hp)))
        (fst_nonneg_of_nonneg (dualEigenvalues_conjTranspose_mul_self_nonneg B p)))
  let σ₁ : Fin r → ℝ[ε] := fun j ↦ dualSqrt (eig ⟨j, lt_of_lt_of_le j.2 hr_n⟩)
  have hσ₁_fst_pos : ∀ j : Fin r, 0 < (σ₁ j).fst := fun j ↦ by
    rw [fst_dualSqrt]
    exact Real.sqrt_pos.mpr ((hr_iff ⟨j, lt_of_lt_of_le j.2 hr_n⟩).mpr j.2)
  have hσ₁_sq : ∀ j : Fin r, σ₁ j ^ 2 = eig ⟨j, lt_of_lt_of_le j.2 hr_n⟩ := fun j ↦
    dualSqrt_sq_of_fst_pos ((hr_iff ⟨j, lt_of_lt_of_le j.2 hr_n⟩).mpr j.2)
  have hσ₁_anti : Antitone σ₁ := fun j₁ j₂ hj ↦
    dualSqrt_mono_of_fst_pos_or_zero
      (Or.inr ((hr_iff ⟨j₂, lt_of_lt_of_le j₂.2 hr_n⟩).mpr j₂.2))
      (Or.inr ((hr_iff ⟨j₁, lt_of_lt_of_le j₁.2 hr_n⟩).mpr j₁.2))
      (antitone_dualEigenvalues hH hj)
  let U₁ : Matrix (Fin n) (Fin r) ℂ[ε] := Matrix.of fun i j ↦ U i (Fin.castLE hr_n j)
  let U₂ : Matrix (Fin n) (Fin (n - r)) ℂ[ε] := Matrix.of fun i j ↦ U i ⟨r + j, by omega⟩
  have hU_ext : extendDualCols hr_n U₁ U₂ = U := Matrix.ext fun i j ↦ by
    by_cases hj : (j : ℕ) < r
    · rw [extendDualCols_apply_of_lt hr_n U₁ U₂ i j hj]; rfl
    · rw [extendDualCols_apply_of_le hr_n U₁ U₂ i j (not_lt.mp hj)]
      exact congrArg (U i) (Fin.ext (Nat.add_sub_of_le (not_lt.mp hj)))
  obtain ⟨hU₁₁, _, _⟩ := (isDualUnitary_extendDualCols_iff hr_n U₁ U₂).mp (hU_ext ▸ hU)
  have hGram_U : (Bᴴ * B) * U = U * diagonal (ofReal ∘ eig) := by
    rw [← hU_diag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU.mul_conjTranspose_self,
      Matrix.one_mul]
  let D₁ : Matrix (Fin r) (Fin r) ℂ[ε] := diagonal fun j ↦ ofReal (σ₁ j)
  let D₁_inv : Matrix (Fin r) (Fin r) ℂ[ε] := diagonal fun j ↦ ofReal ((σ₁ j)⁻¹)
  have hD₁_inv_herm : D₁_invᴴ = D₁_inv := by
    rw [diagonal_conjTranspose]; exact congrArg diagonal (funext fun _ ↦ star_ofReal _)
  have hD₁_mul_inv : D₁ * D₁_inv = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun j ↦ by
      rw [← map_mul, TrivSqZeroExt.mul_inv_cancel (hσ₁_fst_pos j).ne', map_one])
  have hD₁_inv_mul : D₁_inv * D₁ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun j ↦ by
      rw [← map_mul, TrivSqZeroExt.inv_mul_cancel (hσ₁_fst_pos j).ne', map_one])
  have hGram_U₁ : (Bᴴ * B) * U₁ = U₁ * (D₁ * D₁) := Matrix.ext fun i j ↦ by
    have hij := congr_fun₂ hGram_U i (Fin.castLE hr_n j)
    rw [diagonal_mul_diagonal, mul_diagonal]
    rw [mul_diagonal] at hij
    simpa [U₁, D₁, Matrix.mul_apply, ← sq, ← map_pow, Fin.castLE, hσ₁_sq j] using hij
  have hGram_U₂ : (Bᴴ * B) * U₂ = 0 := Matrix.ext fun i j ↦ by
    have hij := congr_fun₂ hGram_U i ⟨r + j, by omega⟩
    rw [mul_diagonal, Function.comp_apply, heig_zero ⟨r + j, by omega⟩ (by simp), map_zero,
      mul_zero] at hij
    simpa [U₂, Matrix.mul_apply] using hij
  have hBU₂_fst : (B * U₂).map fst = 0 := conjTranspose_mul_self_eq_zero.mp (by
    have h0 : ((B * U₂)ᴴ * (B * U₂)).map fst = 0 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B U₂, hGram_U₂,
        Matrix.mul_zero]; rfl
    simpa using h0)
  let V₁ : Matrix (Fin m) (Fin r) ℂ[ε] := B * U₁ * D₁_inv
  have hV₁H_V₁ : V₁ᴴ * V₁ = 1 := by
    dsimp only [V₁]; rw [conjTranspose_mul, conjTranspose_mul, hD₁_inv_herm]
    calc D₁_inv * (U₁ᴴ * Bᴴ) * (B * U₁ * D₁_inv)
        = D₁_inv * (U₁ᴴ * ((Bᴴ * B) * U₁)) * D₁_inv := by simp only [Matrix.mul_assoc]
      _ = D₁_inv * ((U₁ᴴ * U₁) * (D₁ * D₁)) * D₁_inv := by
          rw [hGram_U₁]; simp only [Matrix.mul_assoc]
      _ = (D₁_inv * D₁) * (D₁ * D₁_inv) := by
          rw [hU₁₁, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD₁_inv_mul, hD₁_mul_inv, Matrix.one_mul]
  have hV₁_pu : IsPartiallyDualUnitary V₁ := (isPartiallyDualUnitary_iff V₁).mpr hV₁H_V₁
  have hr_m : r ≤ m := hV₁_pu.le
  obtain ⟨V₂, hV⟩ := hV₁_pu.exists_extendDualCols_isDualUnitary hr_m
  obtain ⟨_, hV₁₂, _⟩ := (isDualUnitary_extendDualCols_iff hr_m V₁ V₂).mp hV
  have hV₂₁ : V₂ᴴ * V₁ = 0 := by simpa using congrArg conjTranspose hV₁₂
  have hBU₁ : B * U₁ = V₁ * D₁ := by
    dsimp only [V₁]; rw [Matrix.mul_assoc, hD₁_inv_mul, Matrix.mul_one]
  refine ⟨r, hr_m, hr_n, σ₁, V₁, V₂, U₁, U₂, (V₂ᴴ * B * U₂).map snd, hσ₁_anti, hσ₁_fst_pos,
    hV, hU_ext ▸ hU,
    by rw [Matrix.mul_assoc, hBU₁, ← Matrix.mul_assoc, hV₁H_V₁, Matrix.one_mul]; rfl,
    ?_, by rw [Matrix.mul_assoc, hBU₁, ← Matrix.mul_assoc, hV₂₁, Matrix.zero_mul], ?_⟩
  · dsimp only [V₁]; rw [conjTranspose_mul, conjTranspose_mul, hD₁_inv_herm]
    calc D₁_inv * (U₁ᴴ * Bᴴ) * B * U₂ = D₁_inv * U₁ᴴ * ((Bᴴ * B) * U₂) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hGram_U₂, Matrix.mul_zero]
  · have hfst0 : (V₂ᴴ * B * U₂).map fst = 0 := by
      rw [Matrix.mul_assoc, map_fst_mul, hBU₂_fst, Matrix.mul_zero]
    have h0_inl : (0 : Matrix (Fin (m - r)) (Fin (n - r)) ℂ).map (inl : ℂ → ℂ[ε]) = 0 := by
      ext a b : 2 <;> simp
    conv_lhs => rw [eq_map_fst_inl_add_map_snd_inr (V₂ᴴ * B * U₂)]
    rw [hfst0, h0_inl, zero_add]

private lemma exists_unitary_dualSVD_aux {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    ∃ μ : Fin (min m n) → ℝ[ε], Antitone μ ∧ (∀ i, 0 ≤ μ i) ∧
      ∃ (Vhat : Matrix (Fin m) (Fin m) ℂ[ε]) (Uhat : Matrix (Fin n) (Fin n) ℂ[ε]),
        IsDualUnitary Vhat ∧ IsDualUnitary Uhat ∧
        Vhatᴴ * B * Uhat = rectDiagonal m n (ofReal ∘ μ) := by
  obtain ⟨r, hr_m, hr_n, σ₁, V₁, V₂, U₁, U₂, G, hσ₁_anti, hσ₁_fst_pos, hV, hU,
    hblk₁₁, hblk₁₂, hblk₂₁, hblk₂₂⟩ := exists_appreciable_block_svd B
  have hr_min : r ≤ min m n := le_min hr_m hr_n
  obtain ⟨W₁, W₂, hW₁, hW₂, hG⟩ := exists_ordered_svd_rclike G
  have hW₁H_W₁ : W₁ᴴ * W₁ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW₁
  have hW₂H_W₂ : W₂ᴴ * W₂ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW₂
  have hW₁_G_W₂ : W₁ᴴ * G * W₂ =
      rectDiagonal (m - r) (n - r)
        (fun k : Fin (min (m - r) (n - r)) ↦ ((toEuclideanLin G).singularValues k : ℂ)) := by
    calc W₁ᴴ * G * W₂
        = (W₁ᴴ * W₁) * rectDiagonal (m - r) (n - r)
            (fun k : Fin (min (m - r) (n - r)) ↦ ((toEuclideanLin G).singularValues k : ℂ)) *
            (W₂ᴴ * W₂) := by
            conv_lhs => rw [hG]
            simp only [Matrix.mul_assoc]; rfl
      _ = _ := by rw [hW₁H_W₁, hW₂H_W₂, Matrix.one_mul, Matrix.mul_one]
  let Vhat := extendDualCols hr_m V₁ (V₂ * W₁.map inl)
  let Uhat := extendDualCols hr_n U₁ (U₂ * W₂.map inl)
  let μ : Fin (min m n) → ℝ[ε] := fun k ↦
    if hk : (k : ℕ) < r then σ₁ ⟨k, hk⟩
    else inr ((toEuclideanLin G).singularValues ((k : ℕ) - r))
  have hμ_nn : ∀ k, 0 ≤ μ k := fun k ↦ by
    dsimp only [μ]
    by_cases hk : (k : ℕ) < r
    · rw [dite_eq_left hk]; exact (lt_iff 0 _).mpr (Or.inl (hσ₁_fst_pos _)) |>.le
    · rw [dite_eq_right hk, le_iff]
      exact Or.inr ⟨rfl, (toEuclideanLin G).singularValues_nonneg _⟩
  have hμ_anti : Antitone μ := fun k₁ k₂ hk ↦ by
    dsimp only [μ]
    by_cases h₁ : (k₁ : ℕ) < r <;> by_cases h₂ : (k₂ : ℕ) < r
    · rw [dite_eq_left h₁, dite_eq_left h₂]; exact hσ₁_anti hk
    · rw [dite_eq_left h₁, dite_eq_right h₂, le_iff]
      exact Or.inl (by simpa using hσ₁_fst_pos ⟨k₁, h₁⟩)
    · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hk) h₂) h₁
    · rw [dite_eq_right h₁, dite_eq_right h₂, inr_le_inr_iff]
      exact (toEuclideanLin G).singularValues_antitone (Nat.sub_le_sub_right hk r)
  refine ⟨μ, hμ_anti, hμ_nn, Vhat, Uhat,
    isDualUnitary_extendDualCols_mul_map_inl hr_m hV hW₁,
    isDualUnitary_extendDualCols_mul_map_inl hr_n hU hW₂, Matrix.ext fun i j ↦ ?_⟩
  obtain ⟨hb₁₁, hb₁₂, hb₂₁, hb₂₂⟩ :=
    conjTranspose_extendDualCols_mul_extendDualCols hr_m hr_n V₁ (V₂ * W₁.map inl) B
      U₁ (U₂ * W₂.map inl)
  by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r
  · rw [hb₁₁ i j hi hj, hblk₁₁]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hmin : (i : ℕ) < min m n := lt_of_lt_of_le hi hr_min
      have hfin : (⟨i, hi⟩ : Fin r) = ⟨j, hj⟩ := Fin.ext hij
      rw [hfin, diagonal_apply_eq, rectDiagonal_apply_same m n _ i j hij hmin]
      simp [μ, hj, hij]
    · rw [diagonal_apply_ne _ (fun h ↦ hij (congrArg Fin.val h)), rectDiagonal_apply_ne m n _ hij]
  · have hzero : (V₁ᴴ * B * (U₂ * W₂.map inl) : Matrix (Fin r) (Fin (n - r)) ℂ[ε]) = 0 := by
      calc V₁ᴴ * B * (U₂ * W₂.map inl)
          = (V₁ᴴ * B * U₂) * W₂.map inl := (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [hblk₁₂, Matrix.zero_mul]
    rw [hb₁₂ i j hi (not_lt.mp hj), hzero, rectDiagonal_apply_ne m n _ (by omega)]
    rfl
  · rw [hb₂₁ i j (not_lt.mp hi) hj, rectDiagonal_apply_ne m n _ (by omega),
      show (V₂ * W₁.map inl)ᴴ * B * U₁ = 0 by
        rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          show V₂ᴴ * (B * U₁) = V₂ᴴ * B * U₁ from (Matrix.mul_assoc _ _ _).symm,
          hblk₂₁, Matrix.mul_zero]]
    rfl
  · rw [hb₂₂ i j (not_lt.mp hi) (not_lt.mp hj)]
    have hmap_conj : (W₁.map (inl : ℂ → ℂ[ε]))ᴴ = W₁ᴴ.map inl := by
      ext a b : 2 <;> simp [conjTranspose_apply]
    have hprod : (V₂ * W₁.map inl)ᴴ * B * (U₂ * W₂.map inl) =
        (rectDiagonal (m - r) (n - r)
          (fun k : Fin (min (m - r) (n - r)) ↦
            ((toEuclideanLin G).singularValues k : ℂ))).map inr := by
      calc (V₂ * W₁.map inl)ᴴ * B * (U₂ * W₂.map inl)
          = W₁ᴴ.map inl * (V₂ᴴ * B * U₂) * W₂.map inl := by
              rw [conjTranspose_mul, hmap_conj]; simp only [Matrix.mul_assoc]
        _ = (W₁ᴴ * G * W₂).map inr := by rw [hblk₂₂, map_inl_mul_map_inr, map_inr_mul_map_inl]
        _ = _ := by rw [hW₁_G_W₂]
    rw [hprod, map_apply]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · by_cases hmin : (i : ℕ) < min m n
      · have hsub_min : (i : ℕ) - r < min (m - r) (n - r) := by
          have := (Nat.lt_min.mp hmin).1; have := (Nat.lt_min.mp hmin).2
          exact lt_min (by omega) (by omega)
        rw [rectDiagonal_apply_same (m - r) (n - r) _ ⟨(i : ℕ) - r, by omega⟩
            ⟨(j : ℕ) - r, by omega⟩ (by dsimp; omega) hsub_min,
          rectDiagonal_apply_same m n _ i j hij hmin, Function.comp_apply]
        dsimp only [μ]
        rw [dite_eq_right hi, ofReal_inr]
      · have hge : min (m - r) (n - r) ≤ (i : ℕ) - r := by
          by_contra hlt
          have := (Nat.lt_min.mp (Nat.lt_of_not_ge hlt)).1
          have := (Nat.lt_min.mp (Nat.lt_of_not_ge hlt)).2
          exact hmin (lt_min (by omega) (by omega))
        rw [rectDiagonal_apply_of_ge (m - r) (n - r) _ hge,
          rectDiagonal_apply_of_ge m n _ (Nat.le_of_not_lt hmin), inr_zero]
    · rw [rectDiagonal_apply_ne (m - r) (n - r) _ (by dsimp; omega),
        rectDiagonal_apply_ne m n _ hij, inr_zero]

/-- Canonical nonincreasing tuple `Fin (min m n) → ℝ[ε]` of real-dual singular values of a dual
complex matrix `B : Matrix (Fin m) (Fin n) ℂ[ε]`. -/
noncomputable def dualSingularValues {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    Fin (min m n) → ℝ[ε] :=
  (exists_unitary_dualSVD_aux B).choose

/-- `dualSingularValues B` is antitone in the Qi–Ling–Yan order on `ℝ[ε]`. -/
theorem antitone_dualSingularValues {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    Antitone (dualSingularValues B) :=
  (exists_unitary_dualSVD_aux B).choose_spec.1

/-- Every dual singular value `dualSingularValues B i` is nonnegative. -/
theorem dualSingularValues_nonneg {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ[ε])
    (i : Fin (min m n)) : 0 ≤ dualSingularValues B i :=
  (exists_unitary_dualSVD_aux B).choose_spec.2.1 i

/-- **Rectangular diagonal dual SVD**: for every `B : Matrix (Fin m) (Fin n) ℂ[ε]`, there exist
dual unitary matrices `Vhat` and `Uhat` such that
`Vhatᴴ * B * Uhat = rectDiagonal m n (ofReal ∘ dualSingularValues B)`. -/
theorem exists_dualSVD_rectDiagonal {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    ∃ (Vhat : Matrix (Fin m) (Fin m) ℂ[ε]) (Uhat : Matrix (Fin n) (Fin n) ℂ[ε]),
      IsDualUnitary Vhat ∧ IsDualUnitary Uhat ∧
      Vhatᴴ * B * Uhat = rectDiagonal m n (ofReal ∘ dualSingularValues B) :=
  (exists_unitary_dualSVD_aux B).choose_spec.2.2

/-- Multiplicative factorization form of the dual SVD:
`B = Vhat * rectDiagonal m n (ofReal ∘ dualSingularValues B) * Uhatᴴ`. -/
theorem exists_mul_rectDiagonal_dualSingularValues_mul_conjTranspose {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    ∃ (Vhat : Matrix (Fin m) (Fin m) ℂ[ε]) (Uhat : Matrix (Fin n) (Fin n) ℂ[ε]),
      IsDualUnitary Vhat ∧ IsDualUnitary Uhat ∧
      B = Vhat * rectDiagonal m n (ofReal ∘ dualSingularValues B) * Uhatᴴ := by
  obtain ⟨Vhat, Uhat, hVhat, hUhat, hrect⟩ := exists_dualSVD_rectDiagonal B
  refine ⟨Vhat, Uhat, hVhat, hUhat, ?_⟩
  rw [← hrect]; simp only [Matrix.mul_assoc]
  rw [hUhat.mul_conjTranspose_self, Matrix.mul_one, ← Matrix.mul_assoc,
    hVhat.mul_conjTranspose_self, Matrix.one_mul]

end DualSVDConstruction

/-! ### 3. Uniqueness of dual singular values, `(r, t, Σ_t)` form, and outer-product expansion -/

section DualSVDUniqueness

private lemma gram_diagonal_of_unitary_rectDiagonal {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℂ[ε]}
    {Vhat : Matrix (Fin m) (Fin m) ℂ[ε]} {Uhat : Matrix (Fin n) (Fin n) ℂ[ε]}
    {μ : Fin (min m n) → ℝ[ε]} (hVhat : IsDualUnitary Vhat) (hUhat : IsDualUnitary Uhat)
    (hμ_anti : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (hrect : Vhatᴴ * B * Uhat = rectDiagonal m n (ofReal ∘ μ)) :
    ∀ j : Fin n, dualEigenvalues (isHermitian_conjTranspose_mul_self B) j =
      if hj : (j : ℕ) < min m n then μ ⟨j, hj⟩ ^ 2 else 0 := by
  let padSq : Fin n → ℝ[ε] := fun j ↦ if hj : (j : ℕ) < min m n then μ ⟨j, hj⟩ ^ 2 else 0
  have hpad_anti : Antitone padSq := fun j₁ j₂ hj ↦ by
    dsimp only [padSq]
    by_cases h₁ : (j₁ : ℕ) < min m n <;> by_cases h₂ : (j₂ : ℕ) < min m n
    · rw [dite_eq_left h₁, dite_eq_left h₂]
      exact pow_two_le_pow_two_of_nonneg (hμ_nn _) (hμ_anti hj)
    · rw [dite_eq_left h₁, dite_eq_right h₂]; exact dualSq_nonneg _
    · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hj) h₂) h₁
    · rw [dite_eq_right h₁, dite_eq_right h₂]
  have hgram : Uhatᴴ * (Bᴴ * B) * Uhat = diagonal (ofReal ∘ padSq) := by
    have hprod : (Vhatᴴ * B * Uhat)ᴴ * (Vhatᴴ * B * Uhat) = Uhatᴴ * (Bᴴ * B) * Uhat := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vhat Vhatᴴ, hVhat.mul_conjTranspose_self, Matrix.one_mul]
    rw [← hprod, hrect, conjTranspose_rectDiagonal_mul_rectDiagonal]; congr 1; funext j
    dsimp only [Function.comp_apply, padSq]
    by_cases hj : (j : ℕ) < min m n
    · rw [dite_eq_left ⟨lt_of_lt_of_le hj (min_le_left m n), hj⟩, dite_eq_left hj,
        star_ofReal, ← map_mul, ← sq]
    · rw [dite_eq_right (fun h ↦ hj h.2), dite_eq_right hj, map_zero]
  have heq := dualEigenvalues_eq_of_unitary_diagonal (isHermitian_conjTranspose_mul_self B)
    hpad_anti ((isDualUnitary_iff_mem_unitary Uhat).mp hUhat) hgram
  exact fun j ↦ (congrFun heq j).symm

/-- The sorted dual eigenvalues of `Bᴴ * B` are the squares `dualSingularValues B i ^ 2` padded
with zeros for column indices `j ≥ min m n`. -/
theorem dualEigenvalues_conjTranspose_mul_self_eq_dualSingularValues_sq {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ[ε]) (j : Fin n) :
    dualEigenvalues (isHermitian_conjTranspose_mul_self B) j =
      if hj : (j : ℕ) < min m n then dualSingularValues B ⟨j, hj⟩ ^ 2 else 0 := by
  obtain ⟨Vhat, Uhat, hVhat, hUhat, hrect⟩ := exists_dualSVD_rectDiagonal B
  exact gram_diagonal_of_unitary_rectDiagonal hVhat hUhat (antitone_dualSingularValues B)
    (dualSingularValues_nonneg B) hrect j

private lemma sum_fin_lt_eq {M : Type*} [AddCommMonoid M] {p r : ℕ} (hr : r ≤ p)
    (f : Fin p → M) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ (k : ℕ) < r), f k) =
      ∑ c : Fin r, f ⟨c, lt_of_lt_of_le c.2 hr⟩ :=
  Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun c _ ↦ ⟨⟨c, lt_of_lt_of_le c.2 hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩,
      Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma unitary_subblock_of_lower_left_zero {p r : ℕ} (hr : r ≤ p)
    {M : Matrix (Fin p) (Fin p) ℂ} (hM : M ∈ unitary (Matrix (Fin p) (Fin p) ℂ))
    (hll : ∀ (i j : Fin p), r ≤ (i : ℕ) → (j : ℕ) < r → M i j = 0) :
    (∀ (i j : Fin p), (i : ℕ) < r → r ≤ (j : ℕ) → M i j = 0) ∧
      (Matrix.of fun a b : Fin (p - r) ↦ M ⟨r + a, by omega⟩ ⟨r + b, by omega⟩) ∈
        unitary (Matrix (Fin (p - r)) (Fin (p - r)) ℂ) := by
  classical
  have hMH_M : Mᴴ * M = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hM
  have hM_MH : M * Mᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hM
  let M₁₁ : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.of fun a b ↦ M ⟨a, lt_of_lt_of_le a.2 hr⟩ ⟨b, lt_of_lt_of_le b.2 hr⟩
  have hM₁₁_left : M₁₁ᴴ * M₁₁ = 1 := Matrix.ext fun a b ↦ by
    have hentry := congr_fun₂ hMH_M ⟨a, lt_of_lt_of_le a.2 hr⟩ ⟨b, lt_of_lt_of_le b.2 hr⟩
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ ¬(k : ℕ) < r),
        (Mᴴ) ⟨a, lt_of_lt_of_le a.2 hr⟩ k * M k ⟨b, lt_of_lt_of_le b.2 hr⟩ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hll k ⟨b, lt_of_lt_of_le b.2 hr⟩ (not_lt.mp (Finset.mem_filter.mp hk).2) b.2, mul_zero]
    rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin p ↦ (k : ℕ) < r), hzero, add_zero, sum_fin_lt_eq hr] at hentry
    exact hentry.trans (by simp [Matrix.one_apply, Fin.ext_iff])
  have hM₁₁_right : M₁₁ * M₁₁ᴴ = 1 := mul_eq_one_comm.mp hM₁₁_left
  have hur : ∀ (i j : Fin p), (i : ℕ) < r → r ≤ (j : ℕ) → M i j = 0 := fun i j hi hj ↦ by
    have hentry := congr_fun₂ hM_MH i i
    rw [Matrix.mul_apply, Matrix.one_apply_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin p ↦ (k : ℕ) < r),
      sum_fin_lt_eq hr, show (∑ c : Fin r, M i ⟨c, lt_of_lt_of_le c.2 hr⟩ *
        (Mᴴ) ⟨c, lt_of_lt_of_le c.2 hr⟩ i) = (M₁₁ * M₁₁ᴴ) ⟨i, hi⟩ ⟨i, hi⟩ from rfl,
      hM₁₁_right, Matrix.one_apply_eq] at hentry
    have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ ¬(k : ℕ) < r), M i k * (Mᴴ) k i = 0 :=
      add_left_cancel (hentry.trans (add_zero (1 : ℂ)).symm)
    have hre : ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ ¬(k : ℕ) < r),
        Complex.normSq (M i k) = 0 := by
      have h := congrArg Complex.re htail; rw [Complex.zero_re, Complex.re_sum] at h
      exact (Finset.sum_congr rfl fun k _ ↦ by simp [conjTranspose_apply, Complex.mul_conj]).trans h
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg (M i k)).mp hre
        j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mpr hj⟩))
  let M₂₂ : Matrix (Fin (p - r)) (Fin (p - r)) ℂ :=
    Matrix.of fun a b ↦ M ⟨r + a, by omega⟩ ⟨r + b, by omega⟩
  have hM₂₂_left : M₂₂ᴴ * M₂₂ = 1 := Matrix.ext fun a b ↦ by
    have hentry := congr_fun₂ hMH_M ⟨r + a, by omega⟩ ⟨r + b, by omega⟩
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ (k : ℕ) < r),
        (Mᴴ) ⟨r + a, by omega⟩ k * M k ⟨r + b, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hur k ⟨r + b, by omega⟩ (Finset.mem_filter.mp hk).2 (by simp), mul_zero]
    rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin p ↦ (k : ℕ) < r), hzero, zero_add] at hentry
    have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ ¬(k : ℕ) < r),
        (Mᴴ) ⟨r + a, by omega⟩ k * M k ⟨r + b, by omega⟩ = (M₂₂ᴴ * M₂₂) a b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_bij (fun k hk ↦ ⟨(k : ℕ) - r, by
          have := not_lt.mp (Finset.mem_filter.mp hk).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h ↦ Fin.ext (by
          have := not_lt.mp (Finset.mem_filter.mp hk₁).2
          have := not_lt.mp (Finset.mem_filter.mp hk₂).2
          have hv := congrArg Fin.val h; dsimp only at hv; omega))
        (fun c _ ↦ ⟨⟨r + c, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by dsimp; omega)⟩)
        (fun k hk ↦ ?_)
      have hle := not_lt.mp (Finset.mem_filter.mp hk).2
      have hfin : (⟨r + ((k : ℕ) - r), by omega⟩ : Fin p) = k := Fin.ext (Nat.add_sub_of_le hle)
      simp [M₂₂, conjTranspose_apply, hfin]
    exact hbij.symm.trans (hentry.trans (by simp [Matrix.one_apply, Fin.ext_iff]))
  exact ⟨hur, Unitary.mem_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose]; exact ⟨hM₂₂_left, mul_eq_one_comm.mp hM₂₂_left⟩)⟩

private lemma snd_nonneg_and_antitone_of_fst_zero {m n r : ℕ} {ν : Fin (min m n) → ℝ[ε]}
    (hanti : Antitone ν) (hnn : ∀ i, 0 ≤ ν i)
    (hf0 : ∀ i : Fin (min m n), r ≤ (i : ℕ) → (ν i).fst = 0)
    (shiftIdx : Fin (min (m - r) (n - r)) → Fin (min m n))
    (hshift_ge : ∀ k, r ≤ (shiftIdx k : ℕ)) (hshift_mono : Monotone shiftIdx) :
    (∀ k, 0 ≤ (ν (shiftIdx k)).snd) ∧ Antitone (fun k ↦ (ν (shiftIdx k)).snd) := by
  refine ⟨fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
  · have hle := (le_iff 0 (ν (shiftIdx k))).mp (hnn (shiftIdx k))
    exact (hle.resolve_left (by simp [hf0 _ (hshift_ge k)])).2
  · have hle := (le_iff _ _).mp (hanti (hshift_mono hk))
    exact (hle.resolve_left (by simp [hf0 _ (hshift_ge k₁), hf0 _ (hshift_ge k₂)])).2

private lemma snd_tail_eq_of_intertwining {m n r : ℕ} (hr_min : r ≤ min m n)
    {μ μ₂ : Fin (min m n) → ℝ[ε]}
    (hμ_anti : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ₂_anti : Antitone μ₂) (hμ₂_nn : ∀ i, 0 ≤ μ₂ i)
    (hfst_eq : ∀ i, (μ i).fst = (μ₂ i).fst)
    (hr_pos : ∀ i : Fin (min m n), (i : ℕ) < r → 0 < (μ i).fst)
    (hfst_zero : ∀ i : Fin (min m n), r ≤ (i : ℕ) → (μ i).fst = 0)
    {P : Matrix (Fin m) (Fin m) ℂ[ε]} {Q : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hP : IsDualUnitary P) (hQ : IsDualUnitary Q)
    (hinter : P * rectDiagonal m n (ofReal ∘ μ) =
      rectDiagonal m n (ofReal ∘ μ₂) * Q) :
    ∀ i : Fin (min m n), r ≤ (i : ℕ) → (μ i).snd = (μ₂ i).snd := by
  have hr_m : r ≤ m := hr_min.trans (min_le_left m n)
  have hr_n : r ≤ n := hr_min.trans (min_le_right m n)
  have hP₀_unit : P.map fst ∈ unitary (Matrix (Fin m) (Fin m) ℂ) :=
    ((mem_unitary_dualNumber_iff P).mp ((isDualUnitary_iff_mem_unitary P).mp hP)).1
  have hQ₀_unit : Q.map fst ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
    ((mem_unitary_dualNumber_iff Q).mp ((isDualUnitary_iff_mem_unitary Q).mp hQ)).1
  have hP₀_ll : ∀ (i j₀ : Fin m), r ≤ (i : ℕ) → (j₀ : ℕ) < r → (P.map fst) i j₀ = 0 := by
    intro i j₀ hi hj₀
    let j : Fin n := ⟨j₀, lt_of_lt_of_le hj₀ hr_n⟩
    have hf := congrArg fst (congr_fun₂ hinter i j)
    rw [mul_rectDiagonal_apply, dite_eq_left ⟨j₀.2, lt_of_lt_of_le hj₀ hr_min⟩,
      rectDiagonal_mul_apply] at hf
    dsimp only [Function.comp_apply] at hf
    have hrhs : ((if h : (i : ℕ) < n ∧ (i : ℕ) < min m n then
        ofReal (μ₂ ⟨i, h.2⟩) * Q ⟨i, h.1⟩ j else 0) : ℂ[ε]).fst = 0 := by
      split_ifs with h
      · simp [← hfst_eq ⟨i, h.2⟩, hfst_zero ⟨i, h.2⟩ hi]
      · simp
    rw [hrhs] at hf; simp only [fst_mul, fst_ofReal] at hf
    have hp0 := (mul_eq_zero.mp hf).resolve_right
      (Complex.ofReal_ne_zero.mpr (hr_pos ⟨j₀, lt_of_lt_of_le hj₀ hr_min⟩ hj₀).ne')
    simpa [j] using hp0
  have hQ₀_ur : ∀ (i₀ j : Fin n), (i₀ : ℕ) < r → r ≤ (j : ℕ) → (Q.map fst) i₀ j = 0 := by
    intro i₀ j hi₀ hj
    let i : Fin m := ⟨i₀, lt_of_lt_of_le hi₀ hr_m⟩
    have hf := congrArg fst (congr_fun₂ hinter i j)
    rw [rectDiagonal_mul_apply, dite_eq_left ⟨i₀.2, lt_of_lt_of_le hi₀ hr_min⟩,
      mul_rectDiagonal_apply] at hf
    dsimp only [Function.comp_apply] at hf
    have hlhs : ((if h : (j : ℕ) < m ∧ (j : ℕ) < min m n then
        P i ⟨j, h.1⟩ * ofReal (μ ⟨j, h.2⟩) else 0) : ℂ[ε]).fst = 0 := by
      split_ifs with h
      · simp [hfst_zero ⟨j, h.2⟩ hj]
      · simp
    rw [hlhs] at hf; simp only [fst_mul, fst_ofReal] at hf
    have hpos : ((μ₂ ⟨i₀, lt_of_lt_of_le hi₀ hr_min⟩).fst : ℂ) ≠ 0 := by
      rw [← hfst_eq]
      exact Complex.ofReal_ne_zero.mpr (hr_pos ⟨i₀, lt_of_lt_of_le hi₀ hr_min⟩ hi₀).ne'
    simpa [i] using (mul_eq_zero.mp hf.symm).resolve_left hpos
  obtain ⟨_, hP₂₂_unit⟩ := unitary_subblock_of_lower_left_zero hr_m hP₀_unit hP₀_ll
  have hQ₀H_unit : (Q.map fst)ᴴ ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hQ₀_unit
  obtain ⟨_, hQ₂₂H_unit⟩ := unitary_subblock_of_lower_left_zero hr_n hQ₀H_unit
    (fun j i₀ hj hi₀ ↦ by rw [conjTranspose_apply, hQ₀_ur i₀ j hi₀ hj, star_zero])
  let P₂₂ : Matrix (Fin (m - r)) (Fin (m - r)) ℂ :=
    Matrix.of fun a b ↦ (P.map fst) ⟨r + a, by omega⟩ ⟨r + b, by omega⟩
  let Q₂₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℂ :=
    Matrix.of fun a b ↦ (Q.map fst) ⟨r + a, by omega⟩ ⟨r + b, by omega⟩
  have hQ₂₂_unit : Q₂₂ ∈ unitary (Matrix (Fin (n - r)) (Fin (n - r)) ℂ) := by
    have hstar : Q₂₂ = (Matrix.of fun a b : Fin (n - r) ↦
        (Q.map fst)ᴴ ⟨r + a, by omega⟩ ⟨r + b, by omega⟩)ᴴ := by
      ext a b; simp [Q₂₂, conjTranspose_apply]
    rw [hstar, ← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hQ₂₂H_unit
  let shiftIdx (k : Fin (min (m - r) (n - r))) : Fin (min m n) := ⟨r + k, by
    have := (Nat.lt_min.mp k.2).1; have := (Nat.lt_min.mp k.2).2
    exact lt_min (by omega) (by omega)⟩
  let s₁ : Fin (min (m - r) (n - r)) → ℝ := fun k ↦ (μ (shiftIdx k)).snd
  let s₂ : Fin (min (m - r) (n - r)) → ℝ := fun k ↦ (μ₂ (shiftIdx k)).snd
  obtain ⟨hs₁_nn, hs₁_anti⟩ := snd_nonneg_and_antitone_of_fst_zero hμ_anti hμ_nn hfst_zero
    shiftIdx (fun _ ↦ by simp [shiftIdx])
    (fun _ _ hk ↦ by simp [shiftIdx, Fin.le_iff_val_le_val, hk])
  obtain ⟨hs₂_nn, hs₂_anti⟩ := snd_nonneg_and_antitone_of_fst_zero hμ₂_anti hμ₂_nn
    (fun idx h ↦ (hfst_eq idx).symm.trans (hfst_zero idx h))
    shiftIdx (fun _ ↦ by simp [shiftIdx])
    (fun _ _ hk ↦ by simp [shiftIdx, Fin.le_iff_val_le_val, hk])
  have hsnd_inter :
      P₂₂ * rectDiagonal (m - r) (n - r) (fun k ↦ (s₁ k : ℂ)) =
        rectDiagonal (m - r) (n - r) (fun k ↦ (s₂ k : ℂ)) * Q₂₂ := Matrix.ext fun a b ↦ by
    let i : Fin m := ⟨r + a, by omega⟩; let j : Fin n := ⟨r + b, by omega⟩
    have hs := congrArg snd (congr_fun₂ hinter i j)
    rw [mul_rectDiagonal_apply, rectDiagonal_mul_apply] at hs ⊢
    have hlhs : ((if h : (j : ℕ) < m ∧ (j : ℕ) < min m n then
        P i ⟨j, h.1⟩ * ofReal (μ ⟨j, h.2⟩) else 0) : ℂ[ε]).snd =
        if hb : (b : ℕ) < m - r ∧ (b : ℕ) < min (m - r) (n - r) then
          P₂₂ a ⟨b, hb.1⟩ * (s₁ ⟨b, hb.2⟩ : ℂ) else 0 := by
      by_cases hb : (b : ℕ) < m - r ∧ (b : ℕ) < min (m - r) (n - r)
      · have hj : (j : ℕ) < m ∧ (j : ℕ) < min m n := by
          have := (Nat.lt_min.mp hb.2).1; have := (Nat.lt_min.mp hb.2).2
          exact ⟨by dsimp [j]; omega, lt_min (by dsimp [j]; omega) (by dsimp [j]; omega)⟩
        rw [dite_eq_left hj, dite_eq_left hb]
        simp [P₂₂, s₁, shiftIdx, i, j, hfst_zero ⟨j, hj.2⟩ (by simp [j])]
      · have hnj : ¬((j : ℕ) < m ∧ (j : ℕ) < min m n) := fun hj ↦ hb (by
          have := (Nat.lt_min.mp hj.2).1; have := (Nat.lt_min.mp hj.2).2
          exact ⟨by dsimp [j] at *; omega,
            lt_min (by dsimp [j] at *; omega) (by dsimp [j] at *; omega)⟩)
        rw [dite_eq_right hnj, dite_eq_right hb, snd_zero]
    have hrhs : ((if h : (i : ℕ) < n ∧ (i : ℕ) < min m n then
        ofReal (μ₂ ⟨i, h.2⟩) * Q ⟨i, h.1⟩ j else 0) : ℂ[ε]).snd =
        if ha : (a : ℕ) < n - r ∧ (a : ℕ) < min (m - r) (n - r) then
          (s₂ ⟨a, ha.2⟩ : ℂ) * Q₂₂ ⟨a, ha.1⟩ b else 0 := by
      by_cases ha : (a : ℕ) < n - r ∧ (a : ℕ) < min (m - r) (n - r)
      · have hi : (i : ℕ) < n ∧ (i : ℕ) < min m n := by
          have := (Nat.lt_min.mp ha.2).1; have := (Nat.lt_min.mp ha.2).2
          exact ⟨by dsimp [i]; omega, lt_min (by dsimp [i]; omega) (by dsimp [i]; omega)⟩
        rw [dite_eq_left hi, dite_eq_left ha]
        have hf0 : (μ₂ ⟨i, hi.2⟩).fst = 0 :=
          (hfst_eq ⟨i, hi.2⟩).symm.trans (hfst_zero ⟨i, hi.2⟩ (by simp [i]))
        simp [Q₂₂, s₂, shiftIdx, i, j, hf0]
      · have hni : ¬((i : ℕ) < n ∧ (i : ℕ) < min m n) := fun hi ↦ ha (by
          have := (Nat.lt_min.mp hi.2).1; have := (Nat.lt_min.mp hi.2).2
          exact ⟨by dsimp [i] at *; omega,
            lt_min (by dsimp [i] at *; omega) (by dsimp [i] at *; omega)⟩)
        rw [dite_eq_right hni, dite_eq_right ha, snd_zero]
    exact hlhs.symm.trans (hs.trans hrhs)
  have hQ₂₂_right : Q₂₂ * Q₂₂ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hQ₂₂_unit
  have hsvd_eq : rectDiagonal (m - r) (n - r) (fun k ↦ (s₂ k : ℂ)) =
      P₂₂ * rectDiagonal (m - r) (n - r) (fun k ↦ (s₁ k : ℂ)) * Q₂₂ᴴ := by
    rw [hsnd_inter, Matrix.mul_assoc, hQ₂₂_right, Matrix.mul_one]
  intro i hle
  let k : Fin (min (m - r) (n - r)) := ⟨(i : ℕ) - r, by
    have := (Nat.lt_min.mp i.2).1; have := (Nat.lt_min.mp i.2).2
    exact lt_min (by omega) (by omega)⟩
  have hk_eq : s₁ k = s₂ k :=
    (singularValues_toEuclideanLin_of_ordered_svd hP₂₂_unit hQ₂₂_unit hs₁_anti hs₁_nn
      hsvd_eq k).symm.trans
      (singularValues_toEuclideanLin_of_ordered_svd (U := 1) (V := 1) (one_mem _) (one_mem _)
        hs₂_anti hs₂_nn (by simp [s₂]) k)
  have hidx : shiftIdx k = i := Fin.ext (Nat.add_sub_of_le hle)
  simpa [s₁, s₂, hidx] using hk_eq

/-- **Uniqueness of dual singular values**: for any dual unitary matrices `Vhat`, `Uhat` and any
nonincreasing nonnegative `μ : Fin (min m n) → ℝ[ε]` satisfying
`Vhatᴴ * B * Uhat = rectDiagonal m n (ofReal ∘ μ)`, `μ = dualSingularValues B`. -/
theorem dualSingularValues_eq_of_unitary_rectDiagonal {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℂ[ε]}
    {Vhat : Matrix (Fin m) (Fin m) ℂ[ε]} {Uhat : Matrix (Fin n) (Fin n) ℂ[ε]}
    {μ : Fin (min m n) → ℝ[ε]}
    (hVhat : IsDualUnitary Vhat) (hUhat : IsDualUnitary Uhat)
    (hμ_anti : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (hrect : Vhatᴴ * B * Uhat = rectDiagonal m n (ofReal ∘ μ)) :
    μ = dualSingularValues B := by
  classical
  set μ₂ := dualSingularValues B
  obtain ⟨V₂, U₂, hV₂, hU₂, hrect₂⟩ := exists_dualSVD_rectDiagonal B
  have hsq_eq : ∀ i : Fin (min m n), μ i ^ 2 = μ₂ i ^ 2 := fun i ↦ by
    let j : Fin n := ⟨i, lt_of_lt_of_le i.2 (min_le_right m n)⟩
    have h₁ := gram_diagonal_of_unitary_rectDiagonal hVhat hUhat hμ_anti hμ_nn hrect j
    have h₂ := dualEigenvalues_conjTranspose_mul_self_eq_dualSingularValues_sq B j
    rw [dite_eq_left (show (j : ℕ) < min m n from i.2)] at h₁ h₂
    exact h₁.symm.trans h₂
  have hfst_eq : ∀ i : Fin (min m n), (μ i).fst = (μ₂ i).fst := fun i ↦
    (sq_eq_sq₀ (fst_nonneg_of_nonneg (hμ_nn i))
      (fst_nonneg_of_nonneg (dualSingularValues_nonneg B i))).mp
      (by simpa [fst_pow] using congrArg fst (hsq_eq i))
  let r := (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < (μ i).fst).card
  have hr_min : r ≤ min m n := (Finset.card_filter_le _ _).trans (by simp)
  have hf_anti : Antitone (fun i : Fin (min m n) ↦ (μ i).fst) :=
    fun _ _ hij ↦ fst_mono (hμ_anti hij)
  have hr_iff : ∀ i : Fin (min m n), 0 < (μ i).fst ↔ (i : ℕ) < r :=
    antitone_lt_iff_lt_card hf_anti 0
  have hfst_zero : ∀ i : Fin (min m n), r ≤ (i : ℕ) → (μ i).fst = 0 := fun i hi ↦
    le_antisymm (not_lt.mp (mt (hr_iff i).mp (not_lt.mpr hi)))
      (fst_nonneg_of_nonneg (hμ_nn i))
  have hinter : (V₂ᴴ * Vhat) * rectDiagonal m n (ofReal ∘ μ) =
      rectDiagonal m n (ofReal ∘ μ₂) * (U₂ᴴ * Uhat) := by
    calc (V₂ᴴ * Vhat) * rectDiagonal m n (ofReal ∘ μ)
        = (V₂ᴴ * Vhat) * (Vhatᴴ * B * Uhat) := by rw [← hrect]
      _ = V₂ᴴ * (Vhat * Vhatᴴ) * B * (U₂ * U₂ᴴ) * Uhat := by
          rw [hU₂.mul_conjTranspose_self]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = (V₂ᴴ * B * U₂) * (U₂ᴴ * Uhat) := by
          rw [hVhat.mul_conjTranspose_self]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = rectDiagonal m n (ofReal ∘ μ₂) * (U₂ᴴ * Uhat) := by rw [hrect₂]
  have hsnd_ge := snd_tail_eq_of_intertwining hr_min hμ_anti hμ_nn
    (antitone_dualSingularValues B) (dualSingularValues_nonneg B) hfst_eq
    (fun i hi ↦ (hr_iff i).mpr hi) hfst_zero
    (hV₂.conjTranspose.mul hVhat) (hU₂.conjTranspose.mul hUhat) hinter
  funext i
  by_cases hi : (i : ℕ) < r
  · have hpos : 0 < (μ i).fst := (hr_iff i).mpr hi
    exact (eq_dualSqrt_of_sq_eq hpos (hsq_eq i)).trans
      (eq_dualSqrt_of_sq_eq (hfst_eq i ▸ hpos) rfl).symm
  · exact TrivSqZeroExt.ext (hfst_eq i) (hsnd_ge i (not_lt.mp hi))

/-- All dual singular values of the zero matrix vanish. -/
@[simp, grind =]
theorem dualSingularValues_zero {m n : ℕ} :
    dualSingularValues (0 : Matrix (Fin m) (Fin n) ℂ[ε]) = 0 := by
  symm
  refine dualSingularValues_eq_of_unitary_rectDiagonal (Vhat := 1) (Uhat := 1)
    isDualUnitary_one isDualUnitary_one (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl) ?_
  refine Matrix.ext fun i j ↦ ?_
  simp [rectDiagonal_def]

private lemma rectDiagonal_trunc_eq_of_zero_above {R : Type*} [Zero R] {m n t k : ℕ}
    (ht : t ≤ k) (f : Fin k → R) (hf : ∀ j : Fin k, t ≤ (j : ℕ) → f j = 0) :
    rectDiagonal m n (fun i : Fin t ↦ f ⟨i, lt_of_lt_of_le i.2 ht⟩) = rectDiagonal m n f := by
  ext row col
  by_cases hrc : (row : ℕ) = (col : ℕ)
  · by_cases hlt : (row : ℕ) < t
    · rw [rectDiagonal_apply_same m n _ row col hrc hlt,
        rectDiagonal_apply_same m n _ row col hrc (lt_of_lt_of_le hlt ht)]
    · rw [rectDiagonal_apply_of_ge m n _ (not_lt.mp hlt)]
      by_cases hk : (row : ℕ) < k
      · rw [rectDiagonal_apply_same m n _ row col hrc hk, hf ⟨row, hk⟩ (not_lt.mp hlt)]
      · rw [rectDiagonal_apply_of_ge m n _ (not_lt.mp hk)]
  · rw [rectDiagonal_apply_ne m n _ hrc, rectDiagonal_apply_ne m n _ hrc]

/-- **Full `(r, t, Σ_t)` singular value decomposition of dual complex matrices**: for every
`B : Matrix (Fin m) (Fin n) ℂ[ε]`, there exist integers `r ≤ t ≤ min m n`, dual unitary matrices
`Vhat` (`m × m`) and `Uhat` (`n × n`), and an antitone tuple `mu : Fin t → ℝ[ε]` whose first `r`
entries are strictly positive appreciable dual numbers and whose remaining `t - r` entries are
strictly positive infinitesimal dual numbers, such that
`Vhatᴴ * B * Uhat = rectDiagonal m n (ofReal ∘ mu)`. -/
theorem exists_dualSVD {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    ∃ (r t : ℕ) (ht : t ≤ min m n)
      (Vhat : Matrix (Fin m) (Fin m) ℂ[ε]) (Uhat : Matrix (Fin n) (Fin n) ℂ[ε])
      (mu : Fin t → ℝ[ε]),
      r ≤ t ∧ IsDualUnitary Vhat ∧ IsDualUnitary Uhat ∧ Antitone mu ∧
      (∀ i : Fin t, (i : ℕ) < r → 0 < mu i ∧ IsAppreciable (mu i)) ∧
      (∀ i : Fin t, r ≤ (i : ℕ) → 0 < mu i ∧ IsInfinitesimal (mu i)) ∧
      Vhatᴴ * B * Uhat = rectDiagonal m n (ofReal ∘ mu) ∧
      (∀ i : Fin t, mu i = dualSingularValues B ⟨i, lt_of_lt_of_le i.2 ht⟩) ∧
      (∀ j : Fin (min m n), t ≤ (j : ℕ) → dualSingularValues B j = 0) := by
  classical
  set σ := dualSingularValues B
  have hσ_anti : Antitone σ := antitone_dualSingularValues B
  have hσ_nn : ∀ j, 0 ≤ σ j := dualSingularValues_nonneg B
  obtain ⟨Vhat, Uhat, hVhat, hUhat, hrect⟩ := exists_dualSVD_rectDiagonal B
  let t := (Finset.univ.filter fun j : Fin (min m n) ↦ 0 < σ j).card
  let r := (Finset.univ.filter fun j : Fin (min m n) ↦ 0 < (σ j).fst).card
  have ht_le : t ≤ min m n := (Finset.card_filter_le _ _).trans (by simp)
  have hr_le_t : r ≤ t := Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, (lt_iff 0 (σ j)).mpr (Or.inl (Finset.mem_filter.mp hj).2)⟩
  have ht_iff : ∀ j : Fin (min m n), 0 < σ j ↔ (j : ℕ) < t := antitone_lt_iff_lt_card hσ_anti 0
  have hf_anti : Antitone (fun j : Fin (min m n) ↦ (σ j).fst) :=
    fun _ _ hij ↦ fst_mono (hσ_anti hij)
  have hr_iff : ∀ j : Fin (min m n), 0 < (σ j).fst ↔ (j : ℕ) < r :=
    antitone_lt_iff_lt_card hf_anti 0
  have hσ_zero : ∀ j : Fin (min m n), t ≤ (j : ℕ) → σ j = 0 := fun j hj ↦
    le_antisymm (not_lt.mp (mt (ht_iff j).mp (not_lt.mpr hj))) (hσ_nn j)
  let mu : Fin t → ℝ[ε] := fun i ↦ σ ⟨i, lt_of_lt_of_le i.2 ht_le⟩
  refine ⟨r, t, ht_le, Vhat, Uhat, mu, hr_le_t, hVhat, hUhat, fun _ _ hij ↦ hσ_anti hij,
    fun i hi ↦ ⟨(ht_iff ⟨i, lt_of_lt_of_le i.2 ht_le⟩).mpr i.2,
      (isAppreciable_iff _).mpr ((hr_iff ⟨i, lt_of_lt_of_le i.2 ht_le⟩).mpr hi).ne'⟩,
    fun i hi ↦ ⟨(ht_iff ⟨i, lt_of_lt_of_le i.2 ht_le⟩).mpr i.2,
      (isInfinitesimal_iff _).mpr
        (le_antisymm (not_lt.mp (mt (hr_iff ⟨i, lt_of_lt_of_le i.2 ht_le⟩).mp (not_lt.mpr hi)))
          (fst_nonneg_of_nonneg (hσ_nn _)))⟩,
    hrect.trans (rectDiagonal_trunc_eq_of_zero_above ht_le (ofReal ∘ σ)
      fun j hj ↦ by simp [hσ_zero j hj]).symm,
    fun _ ↦ rfl, hσ_zero⟩

/-- In any `(r, t, Σ_t)` singular value decomposition of `B`, the padded vector of `mu` equals
`dualSingularValues B`, `r` is the number of singular values with positive standard part, and `t`
is the number of strictly positive singular values. -/
theorem eq_dualSingularValues_of_dualSVD {m n r t : ℕ} (B : Matrix (Fin m) (Fin n) ℂ[ε])
    (hr : r ≤ t) (ht : t ≤ min m n)
    {Vhat : Matrix (Fin m) (Fin m) ℂ[ε]} {Uhat : Matrix (Fin n) (Fin n) ℂ[ε]}
    {mu : Fin t → ℝ[ε]}
    (hV : IsDualUnitary Vhat) (hU : IsDualUnitary Uhat) (hanti : Antitone mu)
    (happ : ∀ i : Fin t, (i : ℕ) < r → 0 < mu i ∧ IsAppreciable (mu i))
    (hinf : ∀ i : Fin t, r ≤ (i : ℕ) → 0 < mu i ∧ IsInfinitesimal (mu i))
    (hrect : Vhatᴴ * B * Uhat = rectDiagonal m n (ofReal ∘ mu)) :
    (∀ i : Fin t, mu i = dualSingularValues B ⟨i, lt_of_lt_of_le i.2 ht⟩) ∧
      (∀ j : Fin (min m n), t ≤ (j : ℕ) → dualSingularValues B j = 0) ∧
      (∀ j : Fin (min m n), (j : ℕ) < r ↔ 0 < (dualSingularValues B j).fst) ∧
      (∀ j : Fin (min m n), (j : ℕ) < t ↔ 0 < dualSingularValues B j) := by
  have hmu_pos : ∀ i : Fin t, 0 < mu i := fun i ↦
    if hi : (i : ℕ) < r then (happ i hi).1 else (hinf i (not_lt.mp hi)).1
  let padMu : Fin (min m n) → ℝ[ε] := fun j ↦ if hj : (j : ℕ) < t then mu ⟨j, hj⟩ else 0
  have hpad_nn : ∀ j, 0 ≤ padMu j := fun j ↦ by
    dsimp only [padMu]; split_ifs with hj; exacts [(hmu_pos ⟨j, hj⟩).le, le_rfl]
  have hpad_anti : Antitone padMu := fun j₁ j₂ hj ↦ by
    dsimp only [padMu]
    by_cases h₁ : (j₁ : ℕ) < t <;> by_cases h₂ : (j₂ : ℕ) < t
    · rw [dite_eq_left h₁, dite_eq_left h₂]; exact hanti hj
    · rw [dite_eq_left h₁, dite_eq_right h₂]; exact (hmu_pos ⟨j₁, h₁⟩).le
    · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hj) h₂) h₁
    · rw [dite_eq_right h₁, dite_eq_right h₂]
  have hrect_pad : Vhatᴴ * B * Uhat = rectDiagonal m n (ofReal ∘ padMu) := by
    refine hrect.trans ((congrArg (rectDiagonal m n) (funext fun i : Fin t ↦ ?_)).trans
      (rectDiagonal_trunc_eq_of_zero_above ht (ofReal ∘ padMu)
        fun j hj ↦ by simp [padMu, not_lt.mpr hj]))
    simp [padMu, i.2]
  have hpad_eq : padMu = dualSingularValues B :=
    dualSingularValues_eq_of_unitary_rectDiagonal hV hU hpad_anti hpad_nn hrect_pad
  refine ⟨fun i ↦ by simpa [padMu, i.2] using congrFun hpad_eq ⟨i, lt_of_lt_of_le i.2 ht⟩,
    fun j hj ↦ by simpa [padMu, not_lt.mpr hj] using (congrFun hpad_eq j).symm,
    fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [← hpad_eq]; dsimp only [padMu]
    refine ⟨fun hjr ↦ ?_, fun hf_pos ↦ ?_⟩
    · have hjt : (j : ℕ) < t := lt_of_lt_of_le hjr hr
      rw [dite_eq_left hjt]
      obtain ⟨hpos, happ_j⟩ := happ ⟨j, hjt⟩ hjr
      exact lt_of_le_of_ne (fst_nonneg_of_nonneg hpos.le)
        (Ne.symm ((isAppreciable_iff _).mp happ_j))
    · by_cases hjt : (j : ℕ) < t
      · rw [dite_eq_left hjt] at hf_pos
        by_contra hnot
        exact hf_pos.ne' ((isInfinitesimal_iff _).mp (hinf ⟨j, hjt⟩ (not_lt.mp hnot)).2)
      · rw [dite_eq_right hjt, fst_zero] at hf_pos; exact absurd hf_pos (lt_irrefl 0)
  · rw [← hpad_eq]; dsimp only [padMu]
    exact ⟨fun hjt ↦ by rw [dite_eq_left hjt]; exact hmu_pos ⟨j, hjt⟩,
      fun hpos ↦ by by_contra hnot; rw [dite_eq_right hnot] at hpos; exact lt_irrefl 0 hpos⟩

/-- **Uniqueness of the `(r, t, Σ_t)` dual SVD**: any two `(r, t, Σ_t)` singular value
decompositions of `B : Matrix (Fin m) (Fin n) ℂ[ε]` have identical appreciable count `r`, total
positive count `t`, and diagonal entries `mu`. -/
theorem dualSVD_unique {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ[ε])
    {r₁ t₁ r₂ t₂ : ℕ} (hr₁ : r₁ ≤ t₁) (ht₁ : t₁ ≤ min m n)
    (hr₂ : r₂ ≤ t₂) (ht₂ : t₂ ≤ min m n)
    {Vhat₁ Vhat₂ : Matrix (Fin m) (Fin m) ℂ[ε]}
    {Uhat₁ Uhat₂ : Matrix (Fin n) (Fin n) ℂ[ε]}
    {mu₁ : Fin t₁ → ℝ[ε]} {mu₂ : Fin t₂ → ℝ[ε]}
    (hV₁ : IsDualUnitary Vhat₁) (hU₁ : IsDualUnitary Uhat₁) (hanti₁ : Antitone mu₁)
    (happ₁ : ∀ i : Fin t₁, (i : ℕ) < r₁ → 0 < mu₁ i ∧ IsAppreciable (mu₁ i))
    (hinf₁ : ∀ i : Fin t₁, r₁ ≤ (i : ℕ) → 0 < mu₁ i ∧ IsInfinitesimal (mu₁ i))
    (hrect₁ : Vhat₁ᴴ * B * Uhat₁ = rectDiagonal m n (ofReal ∘ mu₁))
    (hV₂ : IsDualUnitary Vhat₂) (hU₂ : IsDualUnitary Uhat₂) (hanti₂ : Antitone mu₂)
    (happ₂ : ∀ i : Fin t₂, (i : ℕ) < r₂ → 0 < mu₂ i ∧ IsAppreciable (mu₂ i))
    (hinf₂ : ∀ i : Fin t₂, r₂ ≤ (i : ℕ) → 0 < mu₂ i ∧ IsInfinitesimal (mu₂ i))
    (hrect₂ : Vhat₂ᴴ * B * Uhat₂ = rectDiagonal m n (ofReal ∘ mu₂)) :
    r₁ = r₂ ∧ t₁ = t₂ ∧
      ∀ (i₁ : Fin t₁) (i₂ : Fin t₂), (i₁ : ℕ) = (i₂ : ℕ) → mu₁ i₁ = mu₂ i₂ := by
  classical
  obtain ⟨hmu₁, _, hr₁_iff, ht₁_iff⟩ :=
    eq_dualSingularValues_of_dualSVD B hr₁ ht₁ hV₁ hU₁ hanti₁ happ₁ hinf₁ hrect₁
  obtain ⟨hmu₂, _, hr₂_iff, ht₂_iff⟩ :=
    eq_dualSingularValues_of_dualSVD B hr₂ ht₂ hV₂ hU₂ hanti₂ happ₂ hinf₂ hrect₂
  refine ⟨?_, ?_, fun i₁ i₂ hij ↦ by
    rw [hmu₁ i₁, hmu₂ i₂]; exact congrArg (dualSingularValues B) (Fin.ext hij)⟩
  · rw [← card_fin_lt (hr₁.trans ht₁), ← card_fin_lt (hr₂.trans ht₂)]
    congr 1; ext j; simp [hr₁_iff j, hr₂_iff j]
  · rw [← card_fin_lt ht₁, ← card_fin_lt ht₂]
    congr 1; ext j; simp [ht₁_iff j, ht₂_iff j]

/-- Outer-product sum identity for any rectangular diagonal dual SVD
`Vhatᴴ * B * Uhat = rectDiagonal m n (ofReal ∘ mu)` with `t ≤ min m n`:
`B = ∑ j : Fin t, ofReal (mu j) • vecMulVec v_j (star u_j)`. -/
theorem eq_sum_vecMulVec_of_unitary_rectDiagonal {m n t : ℕ} (ht : t ≤ min m n)
    {B : Matrix (Fin m) (Fin n) ℂ[ε]}
    {Vhat : Matrix (Fin m) (Fin m) ℂ[ε]} {Uhat : Matrix (Fin n) (Fin n) ℂ[ε]}
    {mu : Fin t → ℝ[ε]}
    (hVhat : IsDualUnitary Vhat) (hUhat : IsDualUnitary Uhat)
    (hrect : Vhatᴴ * B * Uhat = rectDiagonal m n (ofReal ∘ mu)) :
    B = ∑ j : Fin t,
      ofReal (mu j) •
        vecMulVec (fun i ↦ Vhat i ⟨j, lt_of_lt_of_le j.2 (ht.trans (min_le_left m n))⟩)
          (star fun k ↦ Uhat k ⟨j, lt_of_lt_of_le j.2 (ht.trans (min_le_right m n))⟩) := by
  have hB : B = Vhat * rectDiagonal m n (ofReal ∘ mu) * Uhatᴴ := by
    rw [← hrect]; simp only [Matrix.mul_assoc]
    rw [hUhat.mul_conjTranspose_self, Matrix.mul_one, ← Matrix.mul_assoc,
      hVhat.mul_conjTranspose_self, Matrix.one_mul]
  rw [hB]; refine Matrix.ext fun i k ↦ ?_
  have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ ¬(l : ℕ) < t),
      (Vhat * rectDiagonal m n (ofReal ∘ mu)) i l * (Uhatᴴ) l k = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      rw [mul_rectDiagonal_apply, dite_eq_right (fun h ↦ (Finset.mem_filter.mp hl).2 h.2),
        zero_mul]
  rw [Matrix.mul_apply, Matrix.sum_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ (l : ℕ) < t),
    hzero, add_zero, sum_fin_lt_eq (ht.trans (min_le_right m n))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_rectDiagonal_apply,
    dite_eq_left ⟨lt_of_lt_of_le j.2 (ht.trans (min_le_left m n)), j.2⟩]
  simp only [Function.comp_apply, conjTranspose_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.star_apply, smul_eq_mul]
  ring

end DualSVDUniqueness

/-! ### 4. Intended-domain benchmark witness -/

section BenchmarkWitness

private lemma isDualUnitary_one_add_map_inr {p : ℕ} {K : Matrix (Fin p) (Fin p) ℂ}
    (hK : K ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℂ)) :
    IsDualUnitary (1 + K.map inr) := by
  rw [isDualUnitary_iff_mem_unitary, mem_unitary_dualNumber_iff_exists_skewAdjoint]
  refine ⟨1, one_mem _, K, hK, ?_⟩
  have h1 : (1 : Matrix (Fin p) (Fin p) ℂ).map (inl : ℂ → ℂ[ε]) = 1 := by
    ext i j : 2 <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1, Matrix.mul_one]

/-- Concrete non-diagonal `3 × 2` dual complex matrix witness constructed via nontrivial unitary
twists on both sides, exhibiting `r = 1 < t = 2 = min 3 2` with one strictly positive appreciable
singular value `⟨2, 3⟩` and one strictly positive infinitesimal singular value `⟨0, 5⟩`, while its
Gram matrix `Bᴴ * B` has sorted dual eigenvalues `![⟨4, 12⟩, 0]`. -/
theorem exists_fin_three_two_dualSVD_witness :
    ∃ B : Matrix (Fin 3) (Fin 2) ℂ[ε],
      B 2 0 ≠ 0 ∧ B 0 1 ≠ 0 ∧
      dualEigenvalues (isHermitian_conjTranspose_mul_self B) = ![⟨4, 12⟩, 0] ∧
      dualSingularValues B = ![⟨2, 3⟩, ⟨0, 5⟩] ∧
      0 < dualSingularValues B ⟨0, by decide⟩ ∧
      IsAppreciable (dualSingularValues B ⟨0, by decide⟩) ∧
      0 < dualSingularValues B ⟨1, by decide⟩ ∧
      IsInfinitesimal (dualSingularValues B ⟨1, by decide⟩) := by
  let μ : Fin (min 3 2) → ℝ[ε] := ![inl 2 + inr 3, inr 5]
  have hμ_mk : μ = ![⟨2, 3⟩, ⟨0, 5⟩] := by funext i; fin_cases i <;> ext <;> simp [μ]
  let D : Matrix (Fin 3) (Fin 2) ℂ[ε] := rectDiagonal 3 2 (ofReal ∘ μ)
  let K₃ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![0, 0, Complex.I], ![0, 0, 0], ![Complex.I, 0, 0]]
  have hV : IsDualUnitary (1 + K₃.map inr) := isDualUnitary_one_add_map_inr (by
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [K₃, conjTranspose_apply])
  let K₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, Complex.I], ![Complex.I, 0]]
  have hU : IsDualUnitary (1 + K₂.map inr) := isDualUnitary_one_add_map_inr (by
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [K₂, conjTranspose_apply])
  let V : Matrix (Fin 3) (Fin 3) ℂ[ε] := 1 + K₃.map inr
  let U : Matrix (Fin 2) (Fin 2) ℂ[ε] := 1 + K₂.map inr
  let B : Matrix (Fin 3) (Fin 2) ℂ[ε] := V * D * Uᴴ
  have hrect : Vᴴ * B * U = D := by
    dsimp only [B]
    calc Vᴴ * (V * D * Uᴴ) * U = (Vᴴ * V) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hV, hU, Matrix.one_mul, Matrix.mul_one]
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [μ, le_iff] at hij ⊢
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by fin_cases i <;> simp [μ, le_iff]
  have hsv₀ : dualSingularValues B = μ :=
    (dualSingularValues_eq_of_unitary_rectDiagonal hV hU hμ_anti hμ_nn hrect).symm
  have hsv : dualSingularValues B = ![⟨2, 3⟩, ⟨0, 5⟩] := hsv₀.trans hμ_mk
  have heig : dualEigenvalues (isHermitian_conjTranspose_mul_self B) = ![⟨4, 12⟩, 0] := by
    funext j
    rw [dualEigenvalues_conjTranspose_mul_self_eq_dualSingularValues_sq B j, hsv₀]
    fin_cases j
    · simp only [show (0 : ℕ) < min 3 2 by decide, ↓reduceDIte]
      change (inl 2 + inr 3 : ℝ[ε]) ^ 2 = ⟨4, 12⟩
      rw [sq]; ext <;> simp <;> norm_num
    · simp only [show (1 : ℕ) < min 3 2 by decide, ↓reduceDIte]
      change (inr 5 : ℝ[ε]) ^ 2 = 0
      rw [sq]; ext <;> simp
  have hB20 : B 2 0 ≠ 0 := fun h0 ↦ by
    have hs := congrArg (Complex.im ∘ snd) h0
    simp [B, V, U, D, K₃, K₂, μ, rectDiagonal_def, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_two, conjTranspose_apply] at hs
  have hB01 : B 0 1 ≠ 0 := fun h0 ↦ by
    have hs := congrArg (Complex.im ∘ snd) h0
    simp [B, V, U, D, K₃, K₂, μ, rectDiagonal_def, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_two, conjTranspose_apply] at hs
  exact ⟨B, hB20, hB01, heig, hsv,
    by rw [hsv₀]; change (0 : ℝ[ε]) < inl 2 + inr 3; rw [lt_iff]; left; norm_num,
    by rw [hsv₀, isAppreciable_iff]; change (inl 2 + inr 3 : ℝ[ε]).fst ≠ 0; simp,
    by rw [hsv₀]; change (0 : ℝ[ε]) < inr 5; rw [lt_iff]; right; norm_num,
    by rw [hsv₀, isInfinitesimal_iff]; change (inr 5 : ℝ[ε]).fst = 0; simp⟩

end BenchmarkWitness

end Papers.arxiv_2201_12781
