module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v1),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_02633.Bipartite
public import Papers.arxiv_2202_02633.DominatingVertex

import Papers.arxiv_2202_02633.BigraphPattern
import Mathlib.Data.Matrix.Block

/-!
# Complete Bipartite Graphs and the `(2, 2)` Obstruction for `K₄`

This module formalizes Section 4.1 (`Complete bipartite graphs` and Proposition 4.6 on `K₄`) of
`arXiv:2202.02633v1` (`main.tex`, lines 647--681) on canonical
`SimpleGraph` and `Matrix` carriers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `mem_hollowSymmPattern_completeBipartiteGraph_iff` and
  `fromBlocks_mem_hollowSymmPattern_completeBipartiteGraph_iff`:
  block characterization of matrices in `hollowSymmPattern (completeBipartiteGraph V W) K`.
- **Theorem 4.3 (`\label{t:IEPG0-Kmn}`)**:
  `exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff`,
  solving the hollow inverse eigenvalue problem for `K_{m,n}` (`1 ≤ m ≤ n`).
- **Corollary 4.4 (`\label{q0Kmn}`) & `main.tex:661`**:
  `minHollowDistinctEigenvalues_completeBipartiteGraph_self`
  ($q_0(K_{n,n}) = 2$ for $n \ge 1$),
  `minHollowDistinctEigenvalues_completeBipartiteGraph_of_lt`
  ($q_0(K_{m,n}) = 3$ for $1 \le m < n$),
  `minDistinctEigenvalues_completeBipartiteGraph_self` ($q(K_{n,n}) = 2$), and
  `minDistinctEigenvalues_completeBipartiteGraph_of_lt` ($q(K_{m,n}) = 3$).
- **Remark (`main.tex:662`)**:
  `isBipartiteSpectrallyArbitrary_completeBipartiteGraph_of_mem`,
  showing every hollow ordered multiplicity list of `K_{m,n}` (`1 ≤ m ≤ n`) is bipartite
  spectrally arbitrary.
- **Proposition 4.6 (`\label{no22forK4}`)**:
  `not_mem_hollowOrderedMultiplicityLists_completeGraph_four_two_two`,
  proving `[2, 2] ∉ hollowOrderedMultiplicityLists (⊤ : SimpleGraph (Fin 4))` via
  `IsPotentiallyHollowOrthogonal` and the `(0, 1)`, `(0, 2)`, `(0, 3)` entries of `U ^ 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v1`), Section 4.1
(lines 647--681): Theorem `\label{t:IEPG0-Kmn}`, Corollary `\label{q0Kmn}`, the bipartite spectral
arbitrariness remark at line 662, and Proposition `\label{no22forK4}`.
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix Polynomial SimpleGraph

/-! ### 1. Block Characterization and Rank Helpers -/

section BlockHelpers

/-- Characterization of matrices in `hollowSymmPattern (completeBipartiteGraph V W) K` in
`2 × 2` block form. -/
theorem mem_hollowSymmPattern_completeBipartiteGraph_iff {V W K : Type*} [Zero K]
    {B : Matrix (V ⊕ W) (V ⊕ W) K} :
    B ∈ hollowSymmPattern (completeBipartiteGraph V W) K ↔
      B.toBlocks₁₁ = 0 ∧ B.toBlocks₂₂ = 0 ∧ B.toBlocks₂₁ = B.toBlocks₁₂ᵀ ∧
        ∀ i j, B.toBlocks₁₂ i j ≠ 0 := by
  constructor
  · intro hB
    have hB_mem := mem_hollowSymmPattern_iff.mp hB
    have hSym : B.IsSymm := hB_mem.1.1
    have hAdj := hB_mem.1.2
    have hHol := isHollow_iff.mp hB_mem.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      rcases eq_or_ne i j with rfl | hij
      · exact hHol (Sum.inl i)
      · exact not_ne_iff.mp ((hAdj _ _ (Sum.inl_injective.ne hij)).not.mpr (by simp))
    · ext i j
      rcases eq_or_ne i j with rfl | hij
      · exact hHol (Sum.inr i)
      · exact not_ne_iff.mp ((hAdj _ _ (Sum.inr_injective.ne hij)).not.mpr (by simp))
    · ext j i
      exact (hSym.apply (.inr j) (.inl i)).symm
    · intro i j
      exact (hAdj (.inl i) (.inr j) Sum.inl_ne_inr).mpr (by simp)
  · rintro ⟨h11, h22, h21, h12⟩
    rw [mem_hollowSymmPattern_iff, mem_symmPattern_iff, isHollow_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext (i | i) (j | j)
      · change B.toBlocks₁₁ j i = B.toBlocks₁₁ i j; rw [h11]; rfl
      · change B.toBlocks₂₁ j i = B.toBlocks₁₂ i j; rw [h21]; rfl
      · change B.toBlocks₁₂ j i = B.toBlocks₂₁ i j; rw [h21]; rfl
      · change B.toBlocks₂₂ j i = B.toBlocks₂₂ i j; rw [h22]; rfl
    · rintro (i | i) (j | j) _
      · simp [show B (.inl i) (.inl j) = B.toBlocks₁₁ i j from rfl, h11]
      · simp [show B (.inl i) (.inr j) = B.toBlocks₁₂ i j from rfl, h12 i j]
      · have hval : B (.inr i) (.inl j) = B.toBlocks₁₂ j i := by
          change B.toBlocks₂₁ i j = B.toBlocks₁₂ j i; rw [h21]; rfl
        simp [hval, h12 j i]
      · simp [show B (.inr i) (.inr j) = B.toBlocks₂₂ i j from rfl, h22]
    · rintro (i | j)
      · change B.toBlocks₁₁ i i = 0; rw [h11]; rfl
      · change B.toBlocks₂₂ j j = 0; rw [h22]; rfl

/-- Block-off-diagonal matrix membership in `hollowSymmPattern (completeBipartiteGraph V W) K`. -/
theorem fromBlocks_mem_hollowSymmPattern_completeBipartiteGraph_iff {V W K : Type*} [Zero K]
    {A : Matrix V W K} :
    Matrix.fromBlocks (0 : Matrix V V K) A Aᵀ (0 : Matrix W W K) ∈
        hollowSymmPattern (completeBipartiteGraph V W) K ↔
      ∀ i j, A i j ≠ 0 := by
  rw [mem_hollowSymmPattern_completeBipartiteGraph_iff]
  simp [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]

private lemma rank_fromBlocks_zero_diag {U W : Type*} [Fintype U] [Fintype W]
    (A : Matrix U W ℝ) :
    (Matrix.fromBlocks (0 : Matrix U U ℝ) A Aᵀ (0 : Matrix W W ℝ)).rank = 2 * A.rank := by
  let M : Matrix (U ⊕ W) (U ⊕ W) ℝ := Matrix.fromBlocks 0 A Aᵀ 0
  have hmulVec (v : U ⊕ W → ℝ) :
      M *ᵥ v = Sum.elim (A *ᵥ (v ∘ Sum.inr)) (Aᵀ *ᵥ (v ∘ Sum.inl)) := by
    simp [M, Matrix.fromBlocks_mulVec]
  let e : LinearMap.range M.mulVecLin ≃ₗ[ℝ]
      (LinearMap.range A.mulVecLin) × (LinearMap.range Aᵀ.mulVecLin) :=
    { toFun := fun ⟨z, hz⟩ ↦
        (⟨z ∘ Sum.inl, by obtain ⟨v, hv⟩ := hz; exact ⟨v ∘ Sum.inr,
            by simpa [hmulVec] using congrArg (· ∘ Sum.inl) hv⟩⟩,
         ⟨z ∘ Sum.inr, by obtain ⟨v, hv⟩ := hz; exact ⟨v ∘ Sum.inl,
            by simpa [hmulVec, Matrix.mulVec_transpose] using congrArg (· ∘ Sum.inr) hv⟩⟩)
      invFun := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ ↦ ⟨Sum.elim u w, by
        obtain ⟨y, hy⟩ := hu; obtain ⟨x, hx⟩ := hw
        refine ⟨Sum.elim x y, ?_⟩
        change M *ᵥ Sum.elim x y = Sum.elim u w
        rw [hmulVec, show A *ᵥ (Sum.elim x y ∘ Sum.inr) = u by simpa using hy,
          show Aᵀ *ᵥ (Sum.elim x y ∘ Sum.inl) = w by
            rw [Matrix.mulVec_transpose]; simpa using hx]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ by rcases i with i | i <;> rfl)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have hfin : M.rank = A.rank + Aᵀ.rank := by
    change Module.finrank ℝ (LinearMap.range M.mulVecLin) =
      Module.finrank ℝ (LinearMap.range A.mulVecLin) +
        Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin)
    rw [e.finrank_eq, Module.finrank_prod]
  rw [hfin, Matrix.rank_transpose, two_mul]

private lemma one_le_rank_of_ne_zero {U W : Type*} [Fintype W]
    {A : Matrix U W ℝ} (hA : A ≠ 0) : 1 ≤ A.rank := by
  classical
  by_contra! hlt
  have h0 : A.rank = 0 := by omega
  apply hA
  ext i j
  have hmem : A.mulVecLin (Pi.single j (1 : ℝ)) ∈ (⊥ : Submodule ℝ (U → ℝ)) :=
    (Submodule.finrank_eq_zero.mp h0) ▸ LinearMap.mem_range_self _ _
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using
    congrFun ((Submodule.mem_bot ℝ).mp hmem) i

private lemma rank_le_card_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : A.rank ≤ m := by
  have hle : Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤
      Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le _
  simpa [Matrix.rank] using hle

end BlockHelpers

/-! ### 2. Multiset Helpers for Symmetric and Squared Spectra -/

section MultisetHelpers

private lemma multiset_map_val_eq_sum {α β : Type*} (s : Finset α) (g : α → β) :
    s.val.map g = ∑ i ∈ s, ({g i} : Multiset β) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x t hx ih =>
    rw [Finset.insert_val_of_notMem hx, Multiset.map_cons, Finset.sum_insert hx, ih]; rfl

private lemma count_map_sq (M : Multiset ℝ) (x : ℝ) :
    (M.map (· ^ 2)).count (x ^ 2) =
      if x = 0 then M.count 0 else M.count x + M.count (-x) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [zero_pow (by norm_num : 2 ≠ 0), ↓reduceIte, Multiset.count_cons] at ih ⊢
      by_cases ha0 : a = 0
      · simp [ha0, ih]
      · have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
        simp [Ne.symm ha0, Ne.symm ha2, ih]
    · have hne : x ≠ -x := fun h ↦ hx0 (by linarith)
      simp only [hx0, ↓reduceIte, Multiset.count_cons] at ih ⊢
      rw [ih]
      rcases eq_or_ne x a with rfl | hax
      · simp [hne.symm]; omega
      · rcases eq_or_ne (-x) a with rfl | hanx
        · simp [hne, add_assoc]
        · have hnsq : x ^ 2 ≠ a ^ 2 := fun h ↦
            (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim hax fun h2 ↦ hanx (by linarith)
          simp [hax, hanx, hnsq]

private lemma multiset_eq_of_map_neg_of_map_sq {M₁ M₂ : Multiset ℝ}
    (h₁ : M₁.map Neg.neg = M₁) (h₂ : M₂.map Neg.neg = M₂)
    (hsq : M₁.map (· ^ 2) = M₂.map (· ^ 2)) : M₁ = M₂ := by
  ext x
  have hc := congrArg (Multiset.count (x ^ 2)) hsq
  rw [count_map_sq M₁ x, count_map_sq M₂ x] at hc
  by_cases hx0 : x = 0
  · simpa [hx0] using hc
  · have hsym (M : Multiset ℝ) (hM : M.map Neg.neg = M) : M.count (-x) = M.count x := by
      conv_lhs => rw [← hM]
      exact Multiset.count_map_eq_count' Neg.neg M neg_injective x
    simp only [hx0, ↓reduceIte, hsym M₁ h₁, hsym M₂ h₂] at hc
    omega

private lemma multiset_filter_ne_zero_neg_split {S : Multiset ℝ} (hS : S.map Neg.neg = S) :
    let S_pos := S.filter (fun x : ℝ ↦ 0 < x)
    let S_neg := S.filter (fun x : ℝ ↦ x < 0)
    S_neg = S_pos.map Neg.neg ∧ S.filter (· ≠ 0) = S_pos + S_neg ∧
      S = S_pos + S_neg + Multiset.replicate (S.count 0) 0 := by
  intro S_pos S_neg
  refine ⟨?_, ?_, ?_⟩
  · ext x
    have hcnt : S.count (-x) = S.count x := by
      conv_lhs => rw [← hS]
      exact Multiset.count_map_eq_count' Neg.neg S neg_injective x
    have hmap : (S_pos.map Neg.neg).count x = S_pos.count (-x) := by
      simpa using Multiset.count_map_eq_count' Neg.neg S_pos neg_injective (-x)
    rw [hmap]
    simp only [S_pos, S_neg, Multiset.count_filter, hcnt]
    by_cases hx : x < 0
    · simp [hx, neg_pos.mpr hx]
    · simp [hx, show ¬ 0 < -x by linarith]
  · ext x
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [hx, hx.ne, not_lt_of_gt hx]
    · simp
    · simp [hx, hx.ne', not_lt_of_gt hx]
  · ext x
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_filter, Multiset.count_filter,
      Multiset.count_replicate]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [hx, hx.ne.symm, not_lt_of_gt hx]
    · simp
    · simp [hx, hx.ne, not_lt_of_gt hx]

private lemma map_diagSq_eq {l r : ℕ} (hlr : l ≤ r) (lam : Fin l → ℝ) :
    Finset.univ.val.map
        (fun i : Fin r ↦ if hi : i.1 < l then lam ⟨i.1, hi⟩ ^ 2 else 0) =
      Finset.univ.val.map (fun i : Fin l ↦ lam i ^ 2) + Multiset.replicate (r - l) 0 := by
  let f : Fin r → ℝ := fun i ↦ if hi : i.1 < l then lam ⟨i.1, hi⟩ ^ 2 else 0
  let e : Fin (l + (r - l)) ≃ Fin r := finCongr (by omega)
  rw [multiset_map_val_eq_sum, ← Equiv.sum_comp e, Fin.sum_univ_add]
  have h1 : (∑ i : Fin l, ({f (e (Fin.castAdd (r - l) i))} : Multiset ℝ)) =
      Finset.univ.val.map (fun i : Fin l ↦ lam i ^ 2) := by
    rw [multiset_map_val_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (e (Fin.castAdd (r - l) i)).1 = i.1 := rfl
    simp only [f, hi, i.isLt, ↓reduceDIte]
  have h2 : (∑ i : Fin (r - l), ({f (e (Fin.natAdd l i))} : Multiset ℝ)) =
      Multiset.replicate (r - l) 0 := by
    have hterm : ∀ i : Fin (r - l), ({f (e (Fin.natAdd l i))} : Multiset ℝ) = {0} := fun i ↦ by
      have hi : ¬ (e (Fin.natAdd l i)).1 < l := by
        change ¬ (l + i.1 < l); omega
      simp [f, hi]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, Multiset.nsmul_singleton]
  rw [h1, h2]

end MultisetHelpers

/-! ### 3. Theorem 4.3 (`\label{t:IEPG0-Kmn}`), Corollary 4.4 (`\label{q0Kmn}`), & Remark L662 -/

section CompleteBipartiteHIEPG

/-- **Theorem 4.3 (`\label{t:IEPG0-Kmn}`)**: Suppose `1 ≤ m` and `m ≤ n`. A multiset `S` of
`m + n` real numbers is the spectrum of some `B ∈ hollowSymmPattern (completeBipartiteGraph
(Fin m) (Fin n)) ℝ` if and only if `S` is symmetric about zero (`S.map Neg.neg = S`) and the
number of nonzero entries in `S` satisfies `2 ≤ (S.filter (· ≠ 0)).card ≤ 2 * m`. -/
theorem exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {S : Multiset ℝ} (hS_card : S.card = m + n) :
    (∃ B ∈ hollowSymmPattern (completeBipartiteGraph (Fin m) (Fin n)) ℝ,
        symmSpectrum B = S) ↔
      S.map Neg.neg = S ∧ 2 ≤ (S.filter (· ≠ 0)).card ∧ (S.filter (· ≠ 0)).card ≤ 2 * m := by
  classical
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hsym := symmSpectrum_map_neg_of_isBipartite
      (SimpleGraph.IsBipartite.completeBipartiteGraph (Fin m) (Fin n)) hB
    obtain ⟨h11, h22, h21, h12⟩ := mem_hollowSymmPattern_completeBipartiteGraph_iff.mp hB
    let A : Matrix (Fin m) (Fin n) ℝ := B.toBlocks₁₂
    have hB_eq : B = Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) A Aᵀ
        (0 : Matrix (Fin n) (Fin n) ℝ) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks B, h11, h22, h21]
    have hA_ne : A ≠ 0 := fun h0 ↦ by
      have h00 := h12 ⟨0, hm⟩ ⟨0, by omega⟩
      simp [A, h0] at h00
    have hA_lo : 1 ≤ A.rank := one_le_rank_of_ne_zero hA_ne
    have hA_hi : A.rank ≤ m := rank_le_card_rows A
    have hB_rank : B.rank = 2 * A.rank := by
      rw [hB_eq]; exact rank_fromBlocks_zero_diag A
    have hB_sym : B.IsSymm := (mem_hollowSymmPattern_iff.mp hB).1.1
    have hfilt : ((symmSpectrum B).filter (· ≠ 0)).card = B.rank := by
      rw [rank_eq_countP_symmSpectrum_ne_zero hB_sym, Multiset.countP_eq_card_filter]
    exact ⟨hsym, by omega, by omega⟩
  · rintro ⟨hS_neg, hS_lo, hS_hi⟩
    obtain ⟨hSneg_eq, hSfilt_eq, hS_decomp⟩ := multiset_filter_ne_zero_neg_split hS_neg
    set S_pos := S.filter (fun x : ℝ ↦ 0 < x)
    let l : ℕ := S_pos.card
    have hfilt_card : (S.filter (· ≠ 0)).card = 2 * l := by
      rw [hSfilt_eq, hSneg_eq, Multiset.card_add, Multiset.card_map]; omega
    have hl_lo : 1 ≤ l := by omega
    have hlm : l ≤ m := by omega
    have hln : l ≤ n := hlm.trans hmn
    have hz_eq : S.count 0 = m + n - 2 * l := by
      have hc := congrArg Multiset.card hS_decomp
      rw [hS_card, Multiset.card_add, Multiset.card_add, hSneg_eq, Multiset.card_map,
        Multiset.card_replicate] at hc
      omega
    let lam : Fin l → ℝ := fun i ↦ S_pos.toList[i.1]'(by simp [l])
    have hlam_pos : ∀ i : Fin l, 0 < lam i := fun i ↦ by
      have hmem : lam i ∈ S_pos := Multiset.mem_toList.mp (List.getElem_mem _)
      exact (Multiset.mem_filter.mp hmem).2
    have hSpos_map : Finset.univ.val.map lam = S_pos := by
      rw [Fin.univ_val_map, show List.ofFn lam = S_pos.toList from
        List.ext_getElem (by simp [l]) fun _ _ _ ↦ by simp [lam], Multiset.coe_toList]
    obtain ⟨W, hW_orth, hW_ne⟩ := exists_orthogonal_all_ne_zero m
    have hWWt : W * Wᵀ = 1 := mul_eq_one_comm.mp hW_orth
    let v : Fin m → Fin n → ℝ := fun i k ↦
      if hk : k.1 < l then W i ⟨k.1, by omega⟩ * lam ⟨k.1, hk⟩ else 0
    have hv : ∀ i : Fin m, v i ≠ 0 := fun i h0 ↦ by
      have h0' := congrFun h0 ⟨0, by omega⟩
      have h0l : (0 : ℕ) < l := hl_lo
      simp only [v, h0l, ↓reduceDIte, Pi.zero_apply, mul_eq_zero] at h0'
      rcases h0' with hW0 | hlam0
      · exact hW_ne i ⟨0, by omega⟩ hW0
      · exact (hlam_pos ⟨0, hl_lo⟩).ne' hlam0
    obtain ⟨U, hU_orth, hU_dot⟩ := exists_orthogonal_dotProduct_ne_zero n hv
    have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hU_orth
    let Dhat : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun a b ↦
      if h : a.1 = b.1 ∧ a.1 < l then lam ⟨a.1, h.2⟩ else 0
    let A : Matrix (Fin m) (Fin n) ℝ := W * Dhat * U
    have hWD : ∀ (i : Fin m) (k : Fin n), (W * Dhat) i k = v i k := fun i k ↦ by
      rw [Matrix.mul_apply]
      by_cases hk : k.1 < l
      · let a₀ : Fin m := ⟨k.1, by omega⟩
        rw [Finset.sum_eq_single a₀]
        · simp [a₀, Dhat, v, hk]
        · intro a _ ha
          have hne : a.1 ≠ k.1 := fun heq ↦ ha (Fin.ext heq)
          simp [Dhat, hne]
        · simp
      · have h0 : ∀ a : Fin m, W i a * Dhat a k = 0 := fun a ↦ by
          have hnot : ¬ (a.1 = k.1 ∧ a.1 < l) := fun h ↦ hk (h.1 ▸ h.2)
          simp [Dhat, hnot]
        simp [v, hk, h0]
    have hA_ne : ∀ (i : Fin m) (j : Fin n), A i j ≠ 0 := fun i j ↦ by
      have hAij : A i j = ∑ k : Fin n, v i k * U k j := by
        change ((W * Dhat) * U) i j = _
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hWD]
      rw [hAij]
      exact hU_dot i j
    let B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks 0 A Aᵀ 0
    have hB_mem : B ∈ hollowSymmPattern (completeBipartiteGraph (Fin m) (Fin n)) ℝ :=
      fromBlocks_mem_hollowSymmPattern_completeBipartiteGraph_iff.mpr hA_ne
    have hB_sym : B.IsSymm := (mem_hollowSymmPattern_iff.mp hB_mem).1.1
    have hB_sq : B ^ 2 = Matrix.fromBlocks (A * Aᵀ) 0 0 (Aᵀ * A) := by
      simp [B, sq, Matrix.fromBlocks_multiply]
    have hAAt : A * Aᵀ = (Wᵀ)ᵀ * (Dhat * Dhatᵀ) * Wᵀ := by
      calc A * Aᵀ
          = (W * Dhat * U) * (Uᵀ * Dhatᵀ * Wᵀ) := by
              simp only [A, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = W * Dhat * (U * Uᵀ) * Dhatᵀ * Wᵀ := by simp only [Matrix.mul_assoc]
        _ = (Wᵀ)ᵀ * (Dhat * Dhatᵀ) * Wᵀ := by
              rw [hUUt, Matrix.mul_one, Matrix.transpose_transpose]
              simp only [Matrix.mul_assoc]
    have hAtA : Aᵀ * A = Uᵀ * (Dhatᵀ * Dhat) * U := by
      calc Aᵀ * A
          = (Uᵀ * Dhatᵀ * Wᵀ) * (W * Dhat * U) := by
              simp only [A, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Uᵀ * Dhatᵀ * (Wᵀ * W) * Dhat * U := by simp only [Matrix.mul_assoc]
        _ = Uᵀ * (Dhatᵀ * Dhat) * U := by
              rw [hW_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hDDt_eq : Dhat * Dhatᵀ = Matrix.diagonal (fun i : Fin m ↦
        if hi : i.1 < l then lam ⟨i.1, hi⟩ ^ 2 else 0) := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq]
        by_cases hi : i.1 < l
        · let k₀ : Fin n := ⟨i.1, by omega⟩
          rw [Finset.sum_eq_single k₀]
          · simp [k₀, Dhat, hi, sq]
          · intro k _ hk
            have hne : i.1 ≠ k.1 := fun heq ↦ hk (Fin.ext heq.symm)
            simp [Dhat, hne]
          · simp
        · have hD0 : ∀ k : Fin n, Dhat i k = 0 := fun k ↦ by simp [Dhat, hi]
          simp [hi, hD0]
      · rw [Matrix.diagonal_apply_ne _ hij]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hik : i.1 = k.1
        · have hjk : j.1 ≠ k.1 := fun heq ↦ hij (Fin.ext (hik.trans heq.symm))
          simp [Dhat, hjk]
        · simp [Dhat, hik]
    have hDtD_eq : Dhatᵀ * Dhat = Matrix.diagonal (fun k : Fin n ↦
        if hk : k.1 < l then lam ⟨k.1, hk⟩ ^ 2 else 0) := by
      ext j₁ j₂
      rw [Matrix.mul_apply]
      by_cases hj : j₁ = j₂
      · subst hj
        rw [Matrix.diagonal_apply_eq]
        by_cases hj₁ : j₁.1 < l
        · let i₀ : Fin m := ⟨j₁.1, by omega⟩
          rw [Finset.sum_eq_single i₀]
          · simp [i₀, Dhat, hj₁, sq]
          · intro i _ hi
            have hne : i.1 ≠ j₁.1 := fun heq ↦ hi (Fin.ext heq)
            simp [Dhat, hne]
          · simp
        · have hD0 : ∀ i : Fin m, Dhat i j₁ = 0 := fun i ↦ by
            have hnot : ¬ (i.1 = j₁.1 ∧ i.1 < l) := fun h ↦ hj₁ (h.1 ▸ h.2)
            simp [Dhat, hnot]
          simp [hj₁, hD0]
      · rw [Matrix.diagonal_apply_ne _ hj]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hij₁ : i.1 = j₁.1
        · have hij₂ : i.1 ≠ j₂.1 := fun heq ↦ hj (Fin.ext (hij₁.symm.trans heq))
          simp [Dhat, hij₂]
        · simp [Dhat, hij₁]
    have hDDt_sym : (Dhat * Dhatᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hDtD_sym : (Dhatᵀ * Dhat).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hWWt' : (Wᵀ)ᵀ * Wᵀ = 1 := by
      rw [Matrix.transpose_transpose]; exact hWWt
    have hspec_AAt : symmSpectrum (A * Aᵀ) =
        Finset.univ.val.map (fun i : Fin l ↦ lam i ^ 2) + Multiset.replicate (m - l) 0 := by
      rw [hAAt, symmSpectrum_conj_of_orthogonal hDDt_sym hWWt', hDDt_eq, symmSpectrum_diagonal]
      exact map_diagSq_eq hlm lam
    have hspec_AtA : symmSpectrum (Aᵀ * A) =
        Finset.univ.val.map (fun i : Fin l ↦ lam i ^ 2) + Multiset.replicate (n - l) 0 := by
      rw [hAtA, symmSpectrum_conj_of_orthogonal hDtD_sym hU_orth, hDtD_eq, symmSpectrum_diagonal]
      exact map_diagSq_eq hln lam
    have hB_sq_spec : (symmSpectrum B).map (· ^ 2) = S.map (· ^ 2) := by
      rw [← symmSpectrum_sq hB_sym, hB_sq, symmSpectrum_fromBlocks_zero, hspec_AAt, hspec_AtA]
      have hS_sq : S.map (· ^ 2) =
          (Finset.univ.val.map (fun i : Fin l ↦ lam i ^ 2) +
            Finset.univ.val.map (fun i : Fin l ↦ lam i ^ 2)) +
            Multiset.replicate (m + n - 2 * l) 0 := by
        conv_lhs => rw [hS_decomp, hSneg_eq, ← hSpos_map, hz_eq]
        rw [Multiset.map_add, Multiset.map_add, Multiset.map_map, Multiset.map_map,
          Multiset.map_map, Multiset.map_replicate]
        simp only [Function.comp_def, neg_sq, zero_pow (by norm_num : 2 ≠ 0)]
      rw [hS_sq, show m + n - 2 * l = (m - l) + (n - l) by omega, Multiset.replicate_add]
      abel
    have hB_neg := symmSpectrum_map_neg_of_isBipartite
      (SimpleGraph.IsBipartite.completeBipartiteGraph (Fin m) (Fin n)) hB_mem
    exact ⟨B, hB_mem, multiset_eq_of_map_neg_of_map_sq hB_neg hS_neg hB_sq_spec⟩

/-- **Corollary 4.4 (`\label{q0Kmn}`, balanced case)**: For every `n ≥ 1`,
`minHollowDistinctEigenvalues (completeBipartiteGraph (Fin n) (Fin n)) = 2`. -/
theorem minHollowDistinctEigenvalues_completeBipartiteGraph_self {n : ℕ} (hn : 1 ≤ n) :
    minHollowDistinctEigenvalues (completeBipartiteGraph (Fin n) (Fin n)) = 2 := by
  let G := completeBipartiteGraph (Fin n) (Fin n)
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  have hG_ne : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj (.inl ⟨0, hn⟩) (.inr ⟨0, hn⟩) := by simp [G]
    rw [hbot] at hadj
    exact hadj
  have hlo : 2 ≤ minHollowDistinctEigenvalues G := by
    have hpos : 0 < minHollowDistinctEigenvalues G := minHollowDistinctEigenvalues_pos G
    have hne1 : minHollowDistinctEigenvalues G ≠ 1 :=
      fun h1 ↦ hG_ne (minHollowDistinctEigenvalues_eq_one_iff.mp h1)
    omega
  let S : Multiset ℝ := Multiset.replicate n (-1) + Multiset.replicate n 1
  have hS_card : S.card = n + n := by simp [S]
  have hS_neg : S.map Neg.neg = S := by
    simp [S, add_comm]
  have hS_filt : S.filter (· ≠ 0) = S :=
    Multiset.filter_eq_self.mpr fun x hx ↦ by
      rcases Multiset.mem_add.mp hx with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;>
        norm_num
  have hS_filt_card : (S.filter (· ≠ 0)).card = 2 * n := by
    rw [hS_filt, hS_card]; ring
  obtain ⟨B, hB, hB_spec⟩ :=
    (exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff
      hn le_rfl hS_card).mpr ⟨hS_neg, by omega, by omega⟩
  have hup : minHollowDistinctEigenvalues G ≤ 2 := by
    refine (minHollowDistinctEigenvalues_le hB).trans ?_
    rw [distinctEigenvalueCount_def, hB_spec]
    have hsub : S.toFinset ⊆ ({-1, 1} : Finset ℝ) := fun x hx ↦ by
      rw [Multiset.mem_toFinset] at hx
      rcases Multiset.mem_add.mp hx with h | h <;> simp [(Multiset.mem_replicate.mp h).2]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  exact le_antisymm hup hlo

/-- **Corollary 4.4 (`\label{q0Kmn}`, unbalanced case)**: For `1 ≤ m` and `m < n`,
`minHollowDistinctEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) = 3`. -/
theorem minHollowDistinctEigenvalues_completeBipartiteGraph_of_lt {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) :
    minHollowDistinctEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) = 3 := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  let S : Multiset ℝ := {(-1 : ℝ)} + {1} + Multiset.replicate (m + n - 2) 0
  have hS_card : S.card = m + n := by
    simp [S]; omega
  have hS_neg : S.map Neg.neg = S := by
    simp only [S, Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate, neg_neg,
      neg_zero]
    rw [add_comm {(-1 : ℝ)} {1}]
  have hS_filt : S.filter (· ≠ 0) = {(-1 : ℝ)} + {1} := by
    rw [Multiset.filter_add, Multiset.filter_add]
    have h1 : ({(-1 : ℝ)} : Multiset ℝ).filter (· ≠ 0) = {-1} :=
      Multiset.filter_eq_self.mpr fun x hx ↦ by
        rw [Multiset.mem_singleton.mp hx]; norm_num
    have h2 : ({(1 : ℝ)} : Multiset ℝ).filter (· ≠ 0) = {1} :=
      Multiset.filter_eq_self.mpr fun x hx ↦ by
        rw [Multiset.mem_singleton.mp hx]; norm_num
    have h3 : (Multiset.replicate (m + n - 2) (0 : ℝ)).filter (· ≠ 0) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx ↦ by
        simp [(Multiset.mem_replicate.mp hx).2]
    rw [h1, h2, h3, add_zero]
  have hS_filt_card : (S.filter (· ≠ 0)).card = 2 := by
    simp [hS_filt]
  obtain ⟨B₀, hB₀, hB₀_spec⟩ :=
    (exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff
      hm hmn.le hS_card).mpr ⟨hS_neg, by omega, by omega⟩
  have hup : minHollowDistinctEigenvalues G ≤ 3 := by
    refine (minHollowDistinctEigenvalues_le hB₀).trans ?_
    rw [distinctEigenvalueCount_def, hB₀_spec]
    have hsub : S.toFinset ⊆ ({-1, 0, 1} : Finset ℝ) := fun x hx ↦ by
      rw [Multiset.mem_toFinset] at hx
      simp only [S, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hx
      rcases hx with (rfl | rfl) | ⟨_, rfl⟩ <;> simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_three
  have hlo : 3 ≤ minHollowDistinctEigenvalues G := by
    rw [le_minHollowDistinctEigenvalues_iff]
    intro B hB
    have hB_sym : B.IsSymm := (mem_hollowSymmPattern_iff.mp hB).1.1
    have hcard_B : (symmSpectrum B).card = m + n := by
      simpa using card_symmSpectrum hB_sym
    obtain ⟨hB_neg, hB_lo, hB_hi⟩ :=
      (exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff
        hm hmn.le hcard_B).mp ⟨B, hB, rfl⟩
    have h0_mem : (0 : ℝ) ∈ symmSpectrum B := by
      by_contra h0
      have hfilt : (symmSpectrum B).filter (· ≠ 0) = symmSpectrum B :=
        Multiset.filter_eq_self.mpr fun x hx hxz ↦ h0 (hxz ▸ hx)
      rw [hfilt, hcard_B] at hB_hi
      omega
    have hfilt_ne : (symmSpectrum B).filter (· ≠ 0) ≠ 0 := by
      intro h0
      simp [h0] at hB_lo
    obtain ⟨ν, hν⟩ := Multiset.exists_mem_of_ne_zero hfilt_ne
    obtain ⟨hν_mem, hν_ne⟩ := Multiset.mem_filter.mp hν
    have hnegν_mem : -ν ∈ symmSpectrum B :=
      hB_neg ▸ Multiset.mem_map.mpr ⟨ν, hν_mem, rfl⟩
    have hnegν_ne : -ν ≠ 0 := neg_ne_zero.mpr hν_ne
    have hν_nneg : ν ≠ -ν := fun h ↦ hν_ne (by linarith)
    have hsub : ({0, ν, -ν} : Finset ℝ) ⊆ (symmSpectrum B).toFinset := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [Multiset.mem_toFinset, h0_mem, hν_mem, hnegν_mem]
    have h3 : ({0, ν, -ν} : Finset ℝ).card = 3 :=
      Finset.card_eq_three.mpr ⟨0, ν, -ν, hν_ne.symm, hnegν_ne.symm, hν_nneg, rfl⟩
    rw [distinctEigenvalueCount_def]
    exact h3.symm.trans_le (Finset.card_le_card hsub)
  exact le_antisymm hup hlo

/-- **Corollary (`main.tex:661`, balanced case)**: For every `n ≥ 1`,
`minDistinctEigenvalues (completeBipartiteGraph (Fin n) (Fin n)) = 2`. -/
theorem minDistinctEigenvalues_completeBipartiteGraph_self {n : ℕ} (hn : 1 ≤ n) :
    minDistinctEigenvalues (completeBipartiteGraph (Fin n) (Fin n)) = 2 := by
  let G := completeBipartiteGraph (Fin n) (Fin n)
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  have hG_ne : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj (.inl ⟨0, hn⟩) (.inr ⟨0, hn⟩) := by simp [G]
    rw [hbot] at hadj
    exact hadj
  have hlo : 2 ≤ minDistinctEigenvalues G := by
    have hpos : 0 < minDistinctEigenvalues G := minDistinctEigenvalues_pos G
    have hne1 : minDistinctEigenvalues G ≠ 1 :=
      fun h1 ↦ hG_ne (minDistinctEigenvalues_eq_one_iff.mp h1)
    omega
  have hup : minDistinctEigenvalues G ≤ 2 :=
    (minDistinctEigenvalues_le_minHollowDistinctEigenvalues G).trans_eq
      (minHollowDistinctEigenvalues_completeBipartiteGraph_self hn)
  exact le_antisymm hup hlo

/-- **Corollary (`main.tex:661`, unbalanced case)**: For `1 ≤ m` and `m < n`,
`minDistinctEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) = 3`. -/
theorem minDistinctEigenvalues_completeBipartiteGraph_of_lt {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) :
    minDistinctEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) = 3 := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, hm⟩⟩
  have hG_ne : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj (.inl ⟨0, hm⟩) (.inr ⟨0, by omega⟩) := by simp [G]
    rw [hbot] at hadj
    exact hadj
  have hbip : G.IsBipartite := SimpleGraph.IsBipartite.completeBipartiteGraph (Fin m) (Fin n)
  have hnoiso : ∀ v : Fin m ⊕ Fin n, ¬ G.IsIsolated v := by
    rintro (i | j) hv
    · exact hv (.inr ⟨0, by omega⟩) (by simp [G])
    · exact hv (.inl ⟨0, hm⟩) (by simp [G])
  have hup : minDistinctEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) ≤ 3 :=
    (minDistinctEigenvalues_le_minHollowDistinctEigenvalues G).trans_eq
      (minHollowDistinctEigenvalues_completeBipartiteGraph_of_lt hm hmn)
  have hpos : 0 < minDistinctEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) :=
    minDistinctEigenvalues_pos G
  have hne1 : minDistinctEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) ≠ 1 :=
    fun h1 ↦ hG_ne (minDistinctEigenvalues_eq_one_iff.mp h1)
  have hne2 : minDistinctEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) ≠ 2 := fun h2 ↦ by
    have hq0 := (minHollowDistinctEigenvalues_eq_two_iff_minDistinctEigenvalues_eq_two
      hbip hnoiso).mpr h2
    exact absurd (hq0.symm.trans (minHollowDistinctEigenvalues_completeBipartiteGraph_of_lt hm hmn))
      (by norm_num)
  omega

private lemma multiset_filter_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℝ)
    (p : ℝ → Prop) [DecidablePred p] :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Multiset.filter_add, ih, Finset.sum_insert hx]

private lemma sum_ofFn_eq_list_sum (l : List ℕ) :
    (∑ j : Fin l.length, l[j.1]) = l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ, ih]

private lemma list_getElem_eq_of_eq {α : Type*} {l : List α} {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (h : a = b) : l[a] = l[b] := by
  subst h; rfl

private lemma card_bipartiteSymmMultiset_eq_sum {ms : List ℕ} (hrev : ms.reverse = ms)
    (μ : Fin (ms.length / 2) → ℝ) :
    (bipartiteSymmMultiset ms μ).card = ms.sum := by
  rw [bipartiteSymmMultiset_def, Multiset.card_add, Multiset.card_add]
  simp only [Multiset.card_sum, Multiset.card_replicate]
  let q := ms.length
  let h := q / 2
  have hsym (j : Fin q) : ms[q - 1 - j.1]'(by omega) = ms[j.1] := by
    have h1 : ms.reverse[j.1]'(by simp [q]) = ms[j.1] := by simp [hrev]
    rwa [List.getElem_reverse] at h1
  rw [← sum_ofFn_eq_list_sum ms]
  by_cases hodd : q % 2 = 1
  · let e : Fin (h + (1 + h)) ≃ Fin q := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
    have hL : (∑ i : Fin h, ms[(e (Fin.castAdd (1 + h) i)).1]) = ∑ i : Fin h, ms[i.1] := rfl
    have hM : ms[(e (Fin.natAdd h (Fin.castAdd h 0))).1] = ms[h] :=
      list_getElem_eq_of_eq _ _ (Nat.add_zero h)
    have hR : (∑ i : Fin h, ms[(e (Fin.natAdd h (Fin.natAdd 1 i))).1]) =
        ∑ i : Fin h, ms[i.1] := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx : (e (Fin.natAdd h (Fin.natAdd 1 (Fin.revPerm i)))).1 = q - 1 - i.1 := by
        have := i.2
        dsimp [e, Fin.revPerm]
        omega
      exact (list_getElem_eq_of_eq _ _ hidx).trans (hsym ⟨i.1, by omega⟩)
    have hodd' : ms.length % 2 = 1 := hodd
    simp only [hodd', ↓reduceDIte, Multiset.card_replicate]
    rw [hL, hM, hR]
    change (∑ i : Fin h, ms[i.1]) + ms[h] + (∑ i : Fin h, ms[i.1]) =
      (∑ i : Fin h, ms[i.1]) + (ms[h] + ∑ i : Fin h, ms[i.1])
    ring
  · let e : Fin (h + h) ≃ Fin q := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have hL : (∑ i : Fin h, ms[(e (Fin.castAdd h i)).1]) = ∑ i : Fin h, ms[i.1] := rfl
    have hR : (∑ i : Fin h, ms[(e (Fin.natAdd h i)).1]) = ∑ i : Fin h, ms[i.1] := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx : (e (Fin.natAdd h (Fin.revPerm i))).1 = q - 1 - i.1 := by
        have := i.2
        dsimp [e, Fin.revPerm]
        omega
      exact (list_getElem_eq_of_eq _ _ hidx).trans (hsym ⟨i.1, by omega⟩)
    have hodd' : ms.length % 2 ≠ 1 := hodd
    simp only [hodd', ↓reduceDIte, Multiset.card_zero, add_zero]
    rw [hL, hR]

private lemma map_neg_bipartiteSymmMultiset (ms : List ℕ) (μ : Fin (ms.length / 2) → ℝ) :
    (bipartiteSymmMultiset ms μ).map Neg.neg = bipartiteSymmMultiset ms μ := by
  have hmap (g : Fin (ms.length / 2) → Multiset ℝ) :
      (∑ i, g i).map Neg.neg = ∑ i, (g i).map Neg.neg :=
    map_sum (Multiset.mapAddMonoidHom Neg.neg) g Finset.univ
  rw [bipartiteSymmMultiset_def, Multiset.map_add, Multiset.map_add, hmap, hmap]
  simp only [Multiset.map_replicate, neg_neg]
  split_ifs <;> simp only [Multiset.map_replicate, neg_zero, Multiset.map_zero] <;> abel

private lemma card_filter_ne_zero_bipartiteSymmMultiset (ms : List ℕ)
    {μ : Fin (ms.length / 2) → ℝ} (hneg : ∀ i, μ i < 0) :
    ((bipartiteSymmMultiset ms μ).filter (· ≠ 0)).card =
      2 * ∑ i : Fin (ms.length / 2), ms[i.1]'(by have := i.2; omega) := by
  classical
  rw [bipartiteSymmMultiset_def, Multiset.filter_add, Multiset.filter_add, multiset_filter_sum,
    multiset_filter_sum]
  have h1 (i : Fin (ms.length / 2)) :
      (Multiset.replicate (ms[i.1]'(by have := i.2; omega)) (μ i)).filter (· ≠ 0) =
        Multiset.replicate (ms[i.1]'(by have := i.2; omega)) (μ i) :=
    Multiset.filter_eq_self.mpr fun x hx ↦ by
      rw [(Multiset.mem_replicate.mp hx).2]; exact (hneg i).ne
  have h2 (i : Fin (ms.length / 2)) :
      (Multiset.replicate (ms[i.1]'(by have := i.2; omega)) (-μ i)).filter (· ≠ 0) =
        Multiset.replicate (ms[i.1]'(by have := i.2; omega)) (-μ i) :=
    Multiset.filter_eq_self.mpr fun x hx ↦ by
      rw [(Multiset.mem_replicate.mp hx).2]; exact neg_ne_zero.mpr (hneg i).ne
  have hmid :
      (if h : ms.length % 2 = 1 then
          Multiset.replicate (ms[ms.length / 2]'(by omega)) (0 : ℝ)
        else 0).filter (· ≠ 0) = 0 := by
    split_ifs
    · exact Multiset.filter_eq_nil.mpr fun x hx ↦ by simp [(Multiset.mem_replicate.mp hx).2]
    · simp
  simp_rw [h1, h2, hmid]
  simp only [Multiset.card_add, add_zero, Multiset.card_sum, Multiset.card_replicate]
  omega

private lemma ofList_flatMap_zip_ofFn :
    ∀ (m : List ℕ) (μ : Fin m.length → ℝ),
      Multiset.ofList
          (List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2) (List.zip m (List.ofFn μ))) =
        ∑ i : Fin m.length, Multiset.replicate m[i.1] (μ i)
  | [], _ => by simp
  | k :: ms, μ => by
    rw [List.ofFn_succ, List.zip_cons_cons, List.flatMap_cons]
    change Multiset.ofList (List.replicate k (μ 0) ++
        List.flatMap (fun p : ℕ × ℝ ↦ List.replicate p.1 p.2)
          (List.zip ms (List.ofFn fun i ↦ μ i.succ))) =
      ∑ i : Fin (ms.length + 1), Multiset.replicate ((k :: ms)[i.1]) (μ i)
    rw [← Multiset.coe_add, Multiset.coe_replicate,
      ofList_flatMap_zip_ofFn ms (fun i ↦ μ i.succ), Fin.sum_univ_succ]; rfl

/-- **Remark (`main.tex:662`)**: For `1 ≤ m ≤ n`, every hollow ordered multiplicity list
`ms ∈ hollowOrderedMultiplicityLists (completeBipartiteGraph (Fin m) (Fin n))` is bipartite
spectrally arbitrary. -/
theorem isBipartiteSpectrallyArbitrary_completeBipartiteGraph_of_mem
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {ms : List ℕ}
    (hms : ms ∈ hollowOrderedMultiplicityLists (completeBipartiteGraph (Fin m) (Fin n))) :
    IsBipartiteSpectrallyArbitrary (completeBipartiteGraph (Fin m) (Fin n)) ms := by
  classical
  let G := completeBipartiteGraph (Fin m) (Fin n)
  have hG : G.IsBipartite := IsBipartite.completeBipartiteGraph (Fin m) (Fin n)
  obtain ⟨A, hA, homl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hms
  have hrev : ms.reverse = ms := homl ▸ orderedMultiplicityList_reverse_of_isBipartite hG hA
  have hA_sym : A.IsSymm := (mem_hollowSymmPattern_iff.mp hA).1.1
  have hlen_d : (distinctEigenvalues A).length = ms.length := by
    rw [length_distinctEigenvalues, ← length_orderedMultiplicityList, homl]
  have hA_card : (symmSpectrum A).card = m + n := by
    simpa using card_symmSpectrum hA_sym
  obtain ⟨_, hA_lo, hA_hi⟩ :=
    (exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff
      hm hmn hA_card).mp ⟨A, hA, rfl⟩
  have hA_filt_card : ((symmSpectrum A).filter (· ≠ 0)).card =
      2 * ∑ i : Fin (ms.length / 2), ms[i.1]'(by have := i.2; omega) := by
    let f : Fin ms.length → ℝ := fun j ↦ (distinctEigenvalues A)[j.1]'(by omega)
    have hd_ofFn : distinctEigenvalues A = List.ofFn f :=
      List.ext_getElem (by simp [hlen_d]) fun j _ _ ↦ by simp [f]
    have hA_spec : symmSpectrum A = ∑ j : Fin ms.length, Multiset.replicate ms[j.1] (f j) := by
      rw [symmSpectrum_eq_flatMap_orderedMultiplicityList A, homl, hd_ofFn,
        ofList_flatMap_zip_ofFn]
    have hdsym := distinctEigenvalues_reverse_map_neg_of_isBipartite hG hA
    have hf_sym (j : Fin ms.length) : f j = -(f ⟨ms.length - 1 - j.1, by omega⟩) := by
      have hc := congrArg (fun l : List ℝ ↦ l[j.1]?) hdsym.symm
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_map,
        List.getElem?_eq_getElem (by simp [hlen_d]), List.getElem_reverse] at hc
      simpa [f, hlen_d] using Option.some.inj hc
    have hpair := List.pairwise_iff_getElem.mp (pairwise_lt_distinctEigenvalues A)
    have hf_zero_iff (j : Fin ms.length) :
        f j = 0 ↔ ms.length % 2 = 1 ∧ j.1 = ms.length / 2 := by
      constructor
      · intro hj0
        have hj_sym : f ⟨ms.length - 1 - j.1, by omega⟩ = 0 := by
          have := hf_sym j; linarith
        by_contra hnot
        rcases lt_trichotomy j.1 (ms.length - 1 - j.1) with hlt | heq | hgt
        · have := hpair j.1 (ms.length - 1 - j.1) (by omega) (by omega) hlt
          change f j < f ⟨ms.length - 1 - j.1, by omega⟩ at this
          linarith
        · exact hnot ⟨by omega, by omega⟩
        · have := hpair (ms.length - 1 - j.1) j.1 (by omega) (by omega) hgt
          change f ⟨ms.length - 1 - j.1, by omega⟩ < f j at this
          linarith
      · rintro ⟨hodd, heq⟩
        have hself : (⟨ms.length - 1 - j.1, by omega⟩ : Fin ms.length) = j :=
          Fin.ext (by dsimp; omega)
        have := hf_sym j
        rw [hself] at this
        linarith
    rw [hA_spec, multiset_filter_sum]
    simp only [Multiset.card_sum]
    have hfilt_term (j : Fin ms.length) :
        ((Multiset.replicate ms[j.1] (f j)).filter (· ≠ 0)).card =
          if ms.length % 2 = 1 ∧ j.1 = ms.length / 2 then 0 else ms[j.1] := by
      by_cases hmid : ms.length % 2 = 1 ∧ j.1 = ms.length / 2
      · have hj0 : f j = 0 := (hf_zero_iff j).mpr hmid
        rw [Multiset.filter_eq_nil.mpr fun x hx ↦ by
          simp [(Multiset.mem_replicate.mp hx).2, hj0]]
        simp [hmid]
      · have hj_ne : f j ≠ 0 := fun h0 ↦ hmid ((hf_zero_iff j).mp h0)
        rw [Multiset.filter_eq_self.mpr fun x hx ↦
          (Multiset.mem_replicate.mp hx).2 ▸ hj_ne]
        simp [hmid]
    simp_rw [hfilt_term]
    let h := ms.length / 2
    have hms_sym (j : Fin ms.length) : ms[ms.length - 1 - j.1]'(by omega) = ms[j.1] := by
      have h1 : ms.reverse[j.1]'(by simp) = ms[j.1] := by simp [hrev]
      rwa [List.getElem_reverse] at h1
    by_cases hodd : ms.length % 2 = 1
    · let e : Fin (h + (1 + h)) ≃ Fin ms.length := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
      have hL : (∑ i : Fin h, if ms.length % 2 = 1 ∧ (e (Fin.castAdd (1 + h) i)).1 = h
          then 0 else ms[(e (Fin.castAdd (1 + h) i)).1]) = ∑ i : Fin h, ms[i.1] := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (e (Fin.castAdd (1 + h) i)).1 ≠ h := by change i.1 ≠ h; omega
        rw [ite_eq_right_iff.mpr fun ⟨_, heq⟩ ↦ absurd heq hi]; rfl
      have hM : (if ms.length % 2 = 1 ∧ (e (Fin.natAdd h (Fin.castAdd h 0))).1 = h
          then 0 else ms[(e (Fin.natAdd h (Fin.castAdd h 0))).1]) = 0 :=
        ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hodd, rfl⟩ hnot
      have hR : (∑ i : Fin h, if ms.length % 2 = 1 ∧ (e (Fin.natAdd h (Fin.natAdd 1 i))).1 = h
          then 0 else ms[(e (Fin.natAdd h (Fin.natAdd 1 i))).1]) = ∑ i : Fin h, ms[i.1] := by
        rw [← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx : (e (Fin.natAdd h (Fin.natAdd 1 i.rev))).1 = ms.length - 1 - i.1 := by
          have := i.2; dsimp [e]; omega
        have hi : (e (Fin.natAdd h (Fin.natAdd 1 i.rev))).1 ≠ h := by
          rw [hidx]; have := i.2; omega
        rw [ite_eq_right_iff.mpr fun ⟨_, heq⟩ ↦ absurd heq hi]
        exact (list_getElem_eq_of_eq _ _ hidx).trans (hms_sym ⟨i.1, by have := i.2; omega⟩)
      rw [hL, hM, hR]
      change (∑ i : Fin h, ms[i.1]) + (0 + ∑ i : Fin h, ms[i.1]) = 2 * ∑ i : Fin h, ms[i.1]
      ring
    · let e : Fin (h + h) ≃ Fin ms.length := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_add]
      have hL : (∑ i : Fin h, if ms.length % 2 = 1 ∧ (e (Fin.castAdd h i)).1 = h
          then 0 else ms[(e (Fin.castAdd h i)).1]) = ∑ i : Fin h, ms[i.1] := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ absurd h1 hodd]; rfl
      have hR : (∑ i : Fin h, if ms.length % 2 = 1 ∧ (e (Fin.natAdd h i)).1 = h
          then 0 else ms[(e (Fin.natAdd h i)).1]) = ∑ i : Fin h, ms[i.1] := by
        rw [← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx : (e (Fin.natAdd h i.rev)).1 = ms.length - 1 - i.1 := by
          have := i.2; dsimp [e]; omega
        rw [ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ absurd h1 hodd]
        exact (list_getElem_eq_of_eq _ _ hidx).trans (hms_sym ⟨i.1, by have := i.2; omega⟩)
      rw [hL, hR]
      change (∑ i : Fin h, ms[i.1]) + ∑ i : Fin h, ms[i.1] = 2 * ∑ i : Fin h, ms[i.1]
      ring
  rw [isBipartiteSpectrallyArbitrary_iff_bipartiteSymmMultiset]
  refine ⟨hms, hrev, fun μ _ hneg ↦ ?_⟩
  have hsum_card : ms.sum = m + n := by
    rw [← homl]; simpa using sum_orderedMultiplicityList hA_sym
  have hS_card : (bipartiteSymmMultiset ms μ).card = m + n :=
    (card_bipartiteSymmMultiset_eq_sum hrev μ).trans hsum_card
  have hS_filt : ((bipartiteSymmMultiset ms μ).filter (· ≠ 0)).card =
      ((symmSpectrum A).filter (· ≠ 0)).card := by
    rw [card_filter_ne_zero_bipartiteSymmMultiset ms hneg, hA_filt_card]
  exact (exists_mem_hollowSymmPattern_completeBipartiteGraph_symmSpectrum_eq_iff
    hm hmn hS_card).mpr
    ⟨map_neg_bipartiteSymmMultiset ms μ, hS_filt ▸ hA_lo, hS_filt ▸ hA_hi⟩

end CompleteBipartiteHIEPG

/-! ### 4. Proposition 4.6 (`\label{no22forK4}`): Non-realizability of `[2, 2]` on `K₄` -/

section Proposition46

/-- **Proposition 4.6 (`\label{no22forK4}`)**: The ordered multiplicity list `[2, 2]` cannot be
realized by any matrix in `hollowSymmPattern (⊤ : SimpleGraph (Fin 4)) ℝ`, proved via
`IsPotentiallyHollowOrthogonal` and solving for `U 1 3` and `U 2 3` from `(U ^ 2) 0 1 = 0`
and `(U ^ 2) 0 2 = 0` to obtain `(U ^ 2) 0 3 ≠ 0`. -/
theorem not_mem_hollowOrderedMultiplicityLists_completeGraph_four_two_two :
    [2, 2] ∉ hollowOrderedMultiplicityLists (⊤ : SimpleGraph (Fin 4)) := by
  intro hmem
  have hpo : IsPotentiallyHollowOrthogonal (⊤ : SimpleGraph (Fin 4)) :=
    (mem_hollowOrderedMultiplicityLists_pair_iff_isPotentiallyHollowOrthogonal
      (r := 2) (by norm_num) (by simp)).mp hmem
  obtain ⟨U, hU_mem, hU_orth⟩ := isPotentiallyHollowOrthogonal_iff_mul_eq_one.mp hpo
  obtain ⟨hU_sym, hU_hol, hU_off⟩ := (mem_hollowSymmPattern_top_iff ℝ).mp hU_mem
  have hU_hol' := isHollow_iff.mp hU_hol
  have hUU : U ^ 2 = 1 := by
    calc U ^ 2 = U * U := sq U
      _ = Uᵀ * U := by rw [hU_sym.eq]
      _ = 1 := hU_orth
  have hsq_zero (k : Fin 4) (hk : 0 ≠ k) : (U ^ 2) 0 k = 0 := by
    rw [hUU, Matrix.one_apply_ne hk]
  have h01 := hsq_zero 1 (by decide)
  have h02 := hsq_zero 2 (by decide)
  have h03 := hsq_zero 3 (by decide)
  rw [sq, Matrix.mul_apply, Fin.sum_univ_four] at h01 h02 h03
  simp only [hU_hol', zero_mul, mul_zero, zero_add, add_zero,
    hU_sym.apply 1 2, hU_sym.apply 1 3, hU_sym.apply 2 3] at h01 h02 h03
  have h01_ne : U 0 1 ≠ 0 := hU_off 0 1 (by decide)
  have h02_ne : U 0 2 ≠ 0 := hU_off 0 2 (by decide)
  have h03_ne : U 0 3 ≠ 0 := hU_off 0 3 (by decide)
  have h12_ne : U 1 2 ≠ 0 := hU_off 1 2 (by decide)
  have h13 : U 1 3 = -(U 0 2 * U 1 2) / U 0 3 := by
    field_simp [h03_ne]; linarith
  have h23 : U 2 3 = -(U 0 1 * U 1 2) / U 0 3 := by
    field_simp [h03_ne]; linarith
  have h03_val : U 0 1 * U 1 3 + U 0 2 * U 2 3 = -(2 * U 0 1 * U 0 2 * U 1 2) / U 0 3 := by
    rw [h13, h23]
    field_simp [h03_ne]
    ring
  rw [h03_val, div_eq_zero_iff] at h03
  rcases h03 with hnum | hden
  · have hprod : U 0 1 * U 0 2 * U 1 2 = 0 := by linarith
    exact mul_ne_zero (mul_ne_zero h01_ne h02_ne) h12_ne hprod
  · exact h03_ne hden

end Proposition46

end Papers.arxiv_2202_02633
