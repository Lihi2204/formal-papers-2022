module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Moscariello, "On the boundedness of
   the type of an almost Gorenstein monomial curve in $\mathbb{A}^5$", arXiv:2208.14100,
   https://arxiv.org/abs/2208.14100, DOI: https://doi.org/10.1080/00927872.2022.2131803.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14100.RFMatrix
import Mathlib.Tactic.FinCases

/-!
# Type Boundedness for Almost Symmetric Numerical Semigroups of Embedding Dimension 5

This module formalizes the core embedding-dimension-5 boundedness proof from Alessio
Moscariello, *"On the boundedness of the type of an almost Gorenstein monomial curve in
$\mathbb{A}^5$"* (`arXiv:2208.14100`): the good/bad pseudo-Frobenius partition, the bound
`|PF_g(S)| ≤ 40`, properties `(a)` and `(b)` and $0$-configuration uniqueness for bad
pseudo-Frobenius numbers, the structural row and key lemmas (`lemma_rows` and `lemma_key`), the
bound `|PF_b(S)| ≤ 2 N`, the exact count `N = 216` of valid $5 \times 5$ $0$-configurations,
and the main boundedness theorem `t(S) ≤ 473`.

## Main declarations

- `mem_pseudoFrobeniusSet_sub_of_isAlmostSymmetric`, `isGoodPF_sub_iff`,
  `numericalType_eq_ncard_goodPF_add_badPF`: symmetry of `goodPF` under `f ↦ F(S) - f` and the
  partition identity `t(S) = |PF_g(S)| + |PF_b(S)| + 1`.
- `prop_good`: the upper bound `(goodPF S g).ncard ≤ 40` for `e = 5`.
- `hasPropA_and_hasPropB_of_badPF`, `hasSameZeroConfig_of_badPF`, `zeroConfig_eq_of_badPF`:
  properties `(a)` and `(b)` and uniqueness of the $0$-configuration of an RF-matrix of
  `f ∈ badPF S g`.
- `lemma_rows`, `lemma_key`: structural overlap lemma for `HasTwoPosTwoZeroLines` matrices and
  uniqueness of bad pseudo-Frobenius numbers sharing aligned positive-entry patterns.
- `prop_bad`, `card_isValidZeroConfig5_eq`, `numericalType_le_of_isAlmostSymmetric_e5`,
  `thm_type`, `remark_bound`: the bound `(badPF S g).ncard ≤ 2 * N`, the exact count `N = 216`,
  and `S.numericalType ≤ 473` for all almost symmetric numerical semigroups with `e(S) = 5`.

## Source correspondence

- `main.tex` lines 150–254 (`arXiv:2208.14100`):
  - Lines 152–156: `mem_pseudoFrobeniusSet_sub_of_isAlmostSymmetric`,
    `isGoodPF_sub_iff`, `numericalType_eq_ncard_goodPF_add_badPF`.
  - Lines 158–164: `prop_good`.
  - Lines 166–189: `hasPropA_and_hasPropB_of_badPF`, `hasSameZeroConfig_of_badPF`,
    `zeroConfig_eq_of_badPF`.
  - Lines 190–196: `lemma_rows`.
  - Lines 198–220: `lemma_key`.
  - Lines 224–238: `prop_bad`.
  - Lines 240–243: `numericalType_le_of_isAlmostSymmetric_e5`, `thm_type`.
  - Lines 246–248: `card_isValidZeroConfig5_eq`, `remark_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14100

section GoodBadPartition

/-- For an almost symmetric numerical semigroup `S`, if `f ∈ PF(S)` and `f ≠ F(S)`, then
`F(S) - f ∈ PF(S)` and `F(S) - f ≠ F(S)`. -/
theorem mem_pseudoFrobeniusSet_sub_of_isAlmostSymmetric {S : AddSubmonoid ℕ}
    (hS : S.IsAlmostSymmetricNumerical) {f : ℤ} (hf : f ∈ S.pseudoFrobeniusSet)
    (hne : f ≠ S.numericalFrobenius) :
    S.numericalFrobenius - f ∈ S.pseudoFrobeniusSet ∧
      S.numericalFrobenius - f ≠ S.numericalFrobenius := by
  have hS_ns : S.IsNumericalSemigroup := ((AddSubmonoid.isAlmostSymmetricNumerical_iff S).mp hS).1
  have hf_not : ∀ s ∈ S, (s : ℤ) ≠ f := (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hf).1
  have hFf_pf : S.numericalFrobenius - f ∈ S.pseudoFrobeniusSet := by
    rcases ((AddSubmonoid.isAlmostSymmetricNumerical_iff S).mp hS).2 f hf_not with
      ⟨s, hsS, hs_eq⟩ | ⟨_, hFf⟩
    · exfalso
      have hs0 : s ≠ 0 := fun h0 ↦ hne (by omega)
      obtain ⟨t, htS, ht_eq⟩ := (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hf).2 s hsS hs0
      exact (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp
        (AddSubmonoid.numericalFrobenius_mem_pseudoFrobeniusSet hS_ns)).1 t htS (by omega)
    · exact hFf
  refine ⟨hFf_pf, fun hsub ↦ ?_⟩
  have hf0 : f = 0 := by omega
  exact hf_not 0 S.zero_mem hf0.symm

private lemma isGoodPF_sub_of_isGoodPF {S : AddSubmonoid ℕ} (hS : S.IsAlmostSymmetricNumerical)
    {e : ℕ} {g : Fin e → ℕ} {f : ℤ} (hf : IsGoodPF S g f) :
    IsGoodPF S g (S.numericalFrobenius - f) := by
  rw [isGoodPF_iff] at hf ⊢
  obtain ⟨hf_pf, hf_ne, i, j, hij, k, hk_pos, hcases⟩ := hf
  have hsub := mem_pseudoFrobeniusSet_sub_of_isAlmostSymmetric hS hf_pf hf_ne
  refine ⟨hsub.1, hsub.2, i, j, hij, k, hk_pos, ?_⟩
  rw [sub_sub_cancel]
  exact hcases.symm

/-- For an almost symmetric numerical semigroup `S`, `f` is good if and only if `F(S) - f` is
good. -/
theorem isGoodPF_sub_iff {S : AddSubmonoid ℕ} (hS : S.IsAlmostSymmetricNumerical)
    {e : ℕ} {g : Fin e → ℕ} {f : ℤ} :
    IsGoodPF S g f ↔ IsGoodPF S g (S.numericalFrobenius - f) := by
  refine ⟨isGoodPF_sub_of_isGoodPF hS, fun h ↦ ?_⟩
  have h' := isGoodPF_sub_of_isGoodPF hS h
  rwa [sub_sub_cancel] at h'

/-- Both `goodPF S g` and `badPF S g` are finite, and
`S.numericalType = (goodPF S g).ncard + (badPF S g).ncard + 1`. -/
theorem numericalType_eq_ncard_goodPF_add_badPF {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {e : ℕ} (g : Fin e → ℕ) :
    (goodPF S g).Finite ∧ (badPF S g).Finite ∧
      S.numericalType = (goodPF S g).ncard + (badPF S g).ncard + 1 := by
  let P' : Set ℤ := S.pseudoFrobeniusSet \ {S.numericalFrobenius}
  have hP'_fin : P'.Finite := (AddSubmonoid.finite_pseudoFrobeniusSet hS).subset Set.sdiff_subset
  have hgood_sub : goodPF S g ⊆ P' := fun f hf ↦ by
    rw [mem_goodPF_iff, isGoodPF_iff] at hf
    exact ⟨hf.1, hf.2.1⟩
  have hbad_sub : badPF S g ⊆ P' := fun f hf ↦ by
    rw [mem_badPF_iff] at hf
    exact ⟨hf.1, hf.2.1⟩
  have hgood_fin : (goodPF S g).Finite := hP'_fin.subset hgood_sub
  have hbad_fin : (badPF S g).Finite := hP'_fin.subset hbad_sub
  have hunion : goodPF S g ∪ badPF S g = P' := by
    ext f
    simp only [Set.mem_union, mem_goodPF_iff, mem_badPF_iff, P', Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro (hf | hf)
      · rw [isGoodPF_iff] at hf
        exact ⟨hf.1, hf.2.1⟩
      · exact ⟨hf.1, hf.2.1⟩
    · rintro ⟨hf_pf, hf_ne⟩
      by_cases hg : IsGoodPF S g f
      · exact Or.inl hg
      · exact Or.inr ⟨hf_pf, hf_ne, hg⟩
  have hdisj : Disjoint (goodPF S g) (badPF S g) := by
    rw [Set.disjoint_left]
    intro f hf1 hf2
    rw [mem_goodPF_iff] at hf1
    rw [mem_badPF_iff] at hf2
    exact hf2.2.2 hf1
  have hF_mem : S.numericalFrobenius ∈ S.pseudoFrobeniusSet :=
    AddSubmonoid.numericalFrobenius_mem_pseudoFrobeniusSet hS
  have hF_not : S.numericalFrobenius ∉ P' := fun h ↦ h.2 rfl
  have hins : insert S.numericalFrobenius P' = S.pseudoFrobeniusSet := by
    ext f
    simp only [Set.mem_insert_iff, P', Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hf, _⟩)
      · exact hF_mem
      · exact hf
    · intro hf
      by_cases hfeq : f = S.numericalFrobenius
      · exact Or.inl hfeq
      · exact Or.inr ⟨hf, hfeq⟩
  refine ⟨hgood_fin, hbad_fin, ?_⟩
  rw [AddSubmonoid.numericalType_def, ← hins, Set.ncard_insert_of_notMem hF_not hP'_fin, ← hunion,
    Set.ncard_union_eq hdisj hgood_fin hbad_fin]

/-- For an almost symmetric numerical semigroup `S` with `5` positive elements `g : Fin 5 → ℕ` in
`S`, there are at most `40` good pseudo-Frobenius numbers: `(goodPF S g).ncard ≤ 40`. -/
theorem prop_good {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ}
    (hS : S.IsAlmostSymmetricNumerical) (hg_mem : ∀ i : Fin 5, g i ∈ S)
    (hg_pos : ∀ i : Fin 5, 0 < g i) : (goodPF S g).ncard ≤ 40 := by
  classical
  let L : Finset ℤ := (lambdaMultiset S g).toFinset
  let T : Finset (ℤ × Bool) := L ×ˢ ({false, true} : Finset Bool)
  let φ : ℤ → ℤ × Bool := fun f ↦ if f ∈ L then (f, false) else (S.numericalFrobenius - f, true)
  have hmaps : Set.MapsTo φ (goodPF S g) (T : Set (ℤ × Bool)) := by
    intro f hf
    rw [mem_goodPF_iff, isGoodPF_iff] at hf
    obtain ⟨hf_pf, hf_ne, i, j, hij, k, _, hcases⟩ := hf
    have hFf_pf := (mem_pseudoFrobeniusSet_sub_of_isAlmostSymmetric hS hf_pf hf_ne).1
    rw [Finset.mem_coe, Finset.mem_product]
    dsimp only [φ]
    split_ifs with hfL
    · exact ⟨hfL, by simp⟩
    · refine ⟨?_, by simp⟩
      rcases hcases with hfeq | hFfeq
      · have hk_pf : (k : ℤ) * (g j : ℤ) - (g i : ℤ) ∈ S.pseudoFrobeniusSet := hfeq ▸ hf_pf
        obtain ⟨_, hbig, hmem⟩ := remark_lambda (hg_mem j) (hg_pos j) hij hk_pf
        have hf_ms : f ∈ lambdaMultiset S g := by rwa [hfeq, hbig]
        exact absurd (Multiset.mem_toFinset.mpr hf_ms) hfL
      · have hk_pf : (k : ℤ) * (g j : ℤ) - (g i : ℤ) ∈ S.pseudoFrobeniusSet := hFfeq ▸ hFf_pf
        obtain ⟨_, hbig, hmem⟩ := remark_lambda (hg_mem j) (hg_pos j) hij hk_pf
        have hFf_ms : S.numericalFrobenius - f ∈ lambdaMultiset S g := by rwa [hFfeq, hbig]
        exact Multiset.mem_toFinset.mpr hFf_ms
  have hinj : Set.InjOn φ (goodPF S g) := by
    intro f₁ _ f₂ _ hfeq
    dsimp only [φ] at hfeq
    by_cases h1 : f₁ ∈ L <;> by_cases h2 : f₂ ∈ L <;> simp only [h1, h2, ↓reduceIte] at hfeq
    · exact (Prod.ext_iff.mp hfeq).1
    · have h2nd := (Prod.ext_iff.mp hfeq).2
      simp at h2nd
    · have h2nd := (Prod.ext_iff.mp hfeq).2
      simp at h2nd
    · have hsub := (Prod.ext_iff.mp hfeq).1
      omega
  have hle := Set.ncard_le_ncard_of_injOn φ hmaps hinj T.finite_toSet
  have hT_card : (T : Set (ℤ × Bool)).ncard ≤ 40 := by
    rw [Set.ncard_coe_finset]
    have hL_card : L.card ≤ 20 := by
      calc L.card ≤ (lambdaMultiset S g).card := Multiset.toFinset_card_le _
        _ = 5 * (5 - 1) := lambdaMultiset_card S g
        _ = 20 := by decide
    calc T.card = L.card * ({false, true} : Finset Bool).card := Finset.card_product _ _
      _ = L.card * 2 := by simp
      _ ≤ 20 * 2 := Nat.mul_le_mul_right 2 hL_card
      _ = 40 := by decide
  exact hle.trans hT_card

end GoodBadPartition

section BadPFProperties

private lemma ne_top_of_badPF {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {f : ℤ}
    (hf : f ∈ badPF S g) : S ≠ ⊤ := by
  rintro rfl
  rw [mem_badPF_iff, AddSubmonoid.pseudoFrobeniusSet_top, AddSubmonoid.numericalFrobenius_top,
    Set.mem_singleton_iff] at hf
  exact hf.2.1 hf.1

private lemma zero_card_row_le_two_of_badPF {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {f f' : ℤ}
    {M : Matrix (Fin 5) (Fin 5) ℤ} (hS : S.IsAlmostSymmetricNumerical)
    (hg_mem : ∀ i : Fin 5, g i ∈ S ∧ 0 < g i) (hf : f ∈ badPF S g)
    (hf' : f' ∈ S.pseudoFrobeniusSet) (hcases : f' = f ∨ f' = S.numericalFrobenius - f)
    (hM : IsRFMatrix S g f' M) :
    ∀ i : Fin 5, (Finset.univ.filter fun j : Fin 5 ↦ M i j = 0).card ≤ 2 := by
  intro i
  have hS_ns : S.IsNumericalSemigroup := ((AddSubmonoid.isAlmostSymmetricNumerical_iff S).mp hS).1
  have hne : S ≠ ⊤ := ne_top_of_badPF hf
  have hMdiag : ∀ l : Fin 5, M l l = -1 := hM.diag_eq_neg_one hg_mem hf'
  let off : Finset (Fin 5) := Finset.univ.erase i
  let Z : Finset (Fin 5) := Finset.univ.filter fun j : Fin 5 ↦ M i j = 0
  change Z.card ≤ 2
  by_contra! hgt
  have hZ_sub : Z ⊆ off := fun j hj ↦ by
    have hj0 : M i j = 0 := (Finset.mem_filter.mp hj).2
    refine Finset.mem_erase.mpr ⟨fun hji ↦ ?_, Finset.mem_univ j⟩
    rw [hji, hMdiag i] at hj0
    omega
  let P : Finset (Fin 5) := off \ Z
  have hP_card : P.card ≤ 1 := by
    have hoff_card : off.card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_sdiff_of_subset hZ_sub]
    omega
  have hP_ne : P.Nonempty := by
    by_contra hP_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hP_empty
    have hoff_sub : off ⊆ Z := Finset.sdiff_eq_empty_iff_subset.mp hP_empty
    have hrow_zero : ∀ j ∈ off, M i j = 0 := fun j hj ↦ (Finset.mem_filter.mp (hoff_sub hj)).2
    have hsum : f' = -(g i : ℤ) := by
      have hrs := hM.row_sum_eq i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrs
      have h0 : ∑ j ∈ off, M i j * (g j : ℤ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hrow_zero j hj]
      rw [show Finset.univ.erase i = off from rfl, h0, add_zero, hMdiag i] at hrs
      linarith
    have hf'_pos := AddSubmonoid.pos_of_mem_pseudoFrobeniusSet hS_ns hne hf'
    have hgi_pos := (hg_mem i).2
    omega
  have hP_eq_one : P.card = 1 := le_antisymm hP_card (Finset.one_le_card.mpr hP_ne)
  obtain ⟨j, hPj⟩ := Finset.card_eq_one.mp hP_eq_one
  have hj_mem : j ∈ P := hPj ▸ Finset.mem_singleton_self j
  have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj_mem).1).1
  have hij : i ≠ j := hji.symm
  have hj_ne0 : M i j ≠ 0 := fun hj0 ↦
    (Finset.mem_sdiff.mp hj_mem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)
  have hj_pos : 0 < M i j := lt_of_le_of_ne (hM.nonneg_of_ne hji) hj_ne0.symm
  have hother_zero : ∀ l : Fin 5, l ≠ i → l ≠ j → M i l = 0 := by
    intro l hli hlj
    have hl_off : l ∈ off := Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩
    have hl_notP : l ∉ P := by rw [hPj, Finset.mem_singleton]; exact hlj
    by_contra hl_ne
    exact hl_notP (Finset.mem_sdiff.mpr ⟨hl_off, by simp [Z, hl_ne]⟩)
  have hf'_eq : f' = (M i j : ℤ) * (g j : ℤ) - (g i : ℤ) := by
    have hrs := hM.row_sum_eq i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrs
    have hj_off : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_off] at hrs
    have h0 : ∑ l ∈ (Finset.univ.erase i).erase j, M i l * (g l : ℤ) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        have hl1 := Finset.mem_erase.mp hl
        have hl2 := Finset.mem_erase.mp hl1.2
        simp [hother_zero l hl2.1 hl1.1]
    rw [h0, add_zero, hMdiag i] at hrs
    linarith
  let k : ℕ := (M i j).toNat
  have hk_pos : 0 < k := by omega
  have hk_cast : (k : ℤ) = M i j := Int.toNat_of_nonneg hj_pos.le
  rw [mem_badPF_iff] at hf
  apply hf.2.2
  rw [isGoodPF_iff]
  refine ⟨hf.1, hf.2.1, i, j, hij, k, hk_pos, ?_⟩
  rcases hcases with rfl | rfl
  · exact Or.inl (by rw [hk_cast]; exact hf'_eq)
  · exact Or.inr (by rw [hk_cast]; exact hf'_eq)

private lemma sum_filter_eq_zero_rows5 (M : Matrix (Fin 5) (Fin 5) ℤ) :
    (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ M p.1 p.2 = 0).card =
      ∑ i : Fin 5, (Finset.univ.filter fun j : Fin 5 ↦ M i j = 0).card := by
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type _

private lemma pos_card_eq_two_of_zero_card_eq_two {M : Matrix (Fin 5) (Fin 5) ℤ} {i : Fin 5}
    (hdiag : M i i = -1) (hnn : ∀ j : Fin 5, j ≠ i → 0 ≤ M i j)
    (hz : (Finset.univ.filter fun j : Fin 5 ↦ M i j = 0).card = 2) :
    (Finset.univ.filter fun j : Fin 5 ↦ 0 < M i j).card = 2 := by
  let Z : Finset (Fin 5) := Finset.univ.filter fun j : Fin 5 ↦ M i j = 0
  let P : Finset (Fin 5) := Finset.univ.filter fun j : Fin 5 ↦ 0 < M i j
  let D : Finset (Fin 5) := {i}
  have hpart : P = (Finset.univ \ D) \ Z := by
    ext j
    simp only [P, Z, D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · intro hj_pos
      refine ⟨fun hji ↦ ?_, fun hj0 ↦ by omega⟩
      rw [hji, hdiag] at hj_pos
      omega
    · rintro ⟨hji, hj0⟩
      exact lt_of_le_of_ne (hnn j hji) (Ne.symm hj0)
  have hZ_sub : Z ⊆ Finset.univ \ D := fun j hj ↦ by
    have hj0 : M i j = 0 := (Finset.mem_filter.mp hj).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, ?_⟩
    rw [Finset.mem_singleton]
    intro hji
    rw [hji, hdiag] at hj0
    omega
  have hD_card : (Finset.univ \ D).card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]
  change P.card = 2
  rw [hpart, Finset.card_sdiff_of_subset hZ_sub, hD_card]
  have hz' : Z.card = 2 := hz
  change 4 - Z.card = 2
  omega

/-- If `f ∈ badPF S g` and `A, B` are RF-matrices for `f` and `F(S) - f` respectively, then `A`
and `B` satisfy properties `(a)` and `(b)`, and `zeroConfig A` satisfies `IsValidZeroConfig5`. -/
theorem hasPropA_and_hasPropB_of_badPF {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {f : ℤ}
    {A B : Matrix (Fin 5) (Fin 5) ℤ} (hS : S.IsAlmostSymmetricNumerical)
    (hg_gen : AddSubmonoid.closure (Set.range g) = S) (hg_pos : ∀ i : Fin 5, 0 < g i)
    (hf : f ∈ badPF S g) (hA : IsRFMatrix S g f A)
    (hB : IsRFMatrix S g (S.numericalFrobenius - f) B) :
    HasPropA A B ∧ HasPropB A B ∧ IsValidZeroConfig5 (zeroConfig A) := by
  have hS_ns : S.IsNumericalSemigroup := ((AddSubmonoid.isAlmostSymmetricNumerical_iff S).mp hS).1
  have hg_mem : ∀ i : Fin 5, g i ∈ S ∧ 0 < g i := fun i ↦
    ⟨hg_gen ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩, hg_pos i⟩
  have hf_mem := (mem_badPF_iff.mp hf).1
  have hf_ne := (mem_badPF_iff.mp hf).2.1
  have hFf_mem := (mem_pseudoFrobeniusSet_sub_of_isAlmostSymmetric hS hf_mem hf_ne).1
  have hAdiag : ∀ i : Fin 5, A i i = -1 := hA.diag_eq_neg_one hg_mem hf_mem
  have hBdiag : ∀ i : Fin 5, B i i = -1 := hB.diag_eq_neg_one hg_mem hFf_mem
  have hrowA_le := zero_card_row_le_two_of_badPF hS hg_mem hf hf_mem (Or.inl rfl) hA
  have hrowB_le := zero_card_row_le_two_of_badPF hS hg_mem hf hFf_mem (Or.inr rfl) hB
  let zA : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p ↦ A p.1 p.2 = 0
  let zB : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p ↦ B p.1 p.2 = 0
  have hzA_le : zA.card ≤ 10 := by
    calc zA.card = ∑ i : Fin 5, (Finset.univ.filter fun j : Fin 5 ↦ A i j = 0).card :=
          sum_filter_eq_zero_rows5 A
      _ ≤ ∑ _ : Fin 5, 2 := Finset.sum_le_sum fun i _ ↦ hrowA_le i
      _ = 10 := by decide
  have hzB_le : zB.card ≤ 10 := by
    calc zB.card = ∑ i : Fin 5, (Finset.univ.filter fun j : Fin 5 ↦ B i j = 0).card :=
          sum_filter_eq_zero_rows5 B
      _ ≤ ∑ _ : Fin 5, 2 := Finset.sum_le_sum fun i _ ↦ hrowB_le i
      _ = 10 := by decide
  have hge := prop1_zero_card_ge hS_ns hg_mem hf_mem hFf_mem hA hB
  change 5 * (5 - 1) ≤ zA.card + zB.card at hge
  have hsum20 : zA.card + zB.card = 20 := by omega
  have hzA_eq : zA.card = 10 := by omega
  have hzB_eq : zB.card = 10 := by omega
  have hrowA_eq : ∀ i : Fin 5, (Finset.univ.filter fun j : Fin 5 ↦ A i j = 0).card = 2 := by
    intro i
    by_contra hne
    have hlt : (Finset.univ.filter fun j : Fin 5 ↦ A i j = 0).card < 2 :=
      lt_of_le_of_ne (hrowA_le i) hne
    have hsum_lt : zA.card < 10 := by
      calc zA.card = ∑ l : Fin 5, (Finset.univ.filter fun j : Fin 5 ↦ A l j = 0).card :=
            sum_filter_eq_zero_rows5 A
        _ < ∑ _ : Fin 5, 2 :=
            Finset.sum_lt_sum (fun l _ ↦ hrowA_le l) ⟨i, Finset.mem_univ i, hlt⟩
        _ = 10 := by decide
    omega
  have hrowB_eq : ∀ i : Fin 5, (Finset.univ.filter fun j : Fin 5 ↦ B i j = 0).card = 2 := by
    intro i
    by_contra hne
    have hlt : (Finset.univ.filter fun j : Fin 5 ↦ B i j = 0).card < 2 :=
      lt_of_le_of_ne (hrowB_le i) hne
    have hsum_lt : zB.card < 10 := by
      calc zB.card = ∑ l : Fin 5, (Finset.univ.filter fun j : Fin 5 ↦ B l j = 0).card :=
            sum_filter_eq_zero_rows5 B
        _ < ∑ _ : Fin 5, 2 :=
            Finset.sum_lt_sum (fun l _ ↦ hrowB_le l) ⟨i, Finset.mem_univ i, hlt⟩
        _ = 10 := by decide
    omega
  have hdisj : Disjoint zA (zB.image Prod.swap) := by
    by_contra hnd
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨p, hpA, hpB⟩ := hnd
    let off : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun q ↦ q.1 ≠ q.2
    have hsub : off ⊆ zA ∪ zB.image Prod.swap := by
      intro q hq
      have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      have hmul := prop1_mul_eq_zero hS_ns hg_mem hf_mem hFf_mem hA hB q.1 q.2 hne
      rcases mul_eq_zero.mp hmul with hA0 | hB0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hA0⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(q.2, q.1), ?_, by simp⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0⟩
    have hoff_card : off.card = 20 := by decide
    have hinter_pos : 0 < (zA ∩ zB.image Prod.swap).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨hpA, hpB⟩⟩
    have hunion_lt : (zA ∪ zB.image Prod.swap).card < 20 := by
      have h1 := Finset.card_union_add_card_inter zA (zB.image Prod.swap)
      have h2 : (zB.image Prod.swap).card ≤ zB.card := Finset.card_image_le
      omega
    have hle := Finset.card_le_card hsub
    omega
  have hcomp : ∀ i j : Fin 5, i ≠ j → (A i j = 0 ↔ B j i ≠ 0) := by
    intro i j hij
    constructor
    · intro hA0 hB0
      have hpA : (i, j) ∈ zA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA0⟩
      have hpB : (i, j) ∈ zB.image Prod.swap :=
        Finset.mem_image.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0⟩, rfl⟩
      exact Finset.disjoint_left.mp hdisj hpA hpB
    · intro hBne
      have hmul := prop1_mul_eq_zero hS_ns hg_mem hf_mem hFf_mem hA hB i j hij
      exact (mul_eq_zero.mp hmul).resolve_right hBne
  have hpropA : HasPropA A B := by
    rw [hasPropA_iff]
    exact ⟨by simpa [zA, zB] using hsum20, hcomp⟩
  have hrowA_pos : ∀ i : Fin 5, (Finset.univ.filter fun j : Fin 5 ↦ 0 < A i j).card = 2 :=
    fun i ↦ pos_card_eq_two_of_zero_card_eq_two (hAdiag i) (fun _ hji ↦ hA.nonneg_of_ne hji)
      (hrowA_eq i)
  have hrowB_pos : ∀ i : Fin 5, (Finset.univ.filter fun j : Fin 5 ↦ 0 < B i j).card = 2 :=
    fun i ↦ pos_card_eq_two_of_zero_card_eq_two (hBdiag i) (fun _ hji ↦ hB.nonneg_of_ne hji)
      (hrowB_eq i)
  have hA_col_zero : ∀ i j : Fin 5, (A i j = 0) ↔ (0 < B j i) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [hAdiag i, hBdiag i]
      simp
    · rw [hcomp i j hij]
      have hnn := hB.nonneg_of_ne hij
      omega
  have hA_col_pos : ∀ i j : Fin 5, (0 < A i j) ↔ (B j i = 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [hAdiag i, hBdiag i]
      simp
    · have h := hcomp i j hij
      have hnn := hA.nonneg_of_ne (Ne.symm hij)
      omega
  have hpropB : HasPropB A B := by
    rw [hasPropB_iff, hasTwoPosTwoZeroLines_iff, hasTwoPosTwoZeroLines_iff]
    refine ⟨⟨fun i ↦ ⟨hrowA_pos i, hrowA_eq i⟩, fun j ↦ ⟨?_, ?_⟩⟩,
      ⟨fun i ↦ ⟨hrowB_pos i, hrowB_eq i⟩, fun j ↦ ⟨?_, ?_⟩⟩⟩
    · simp_rw [hA_col_pos]
      exact hrowB_eq j
    · simp_rw [hA_col_zero]
      exact hrowB_pos j
    · simp_rw [← hA_col_zero]
      exact hrowA_eq j
    · simp_rw [← hA_col_pos]
      exact hrowA_pos j
  have hval : IsValidZeroConfig5 (zeroConfig A) := by
    rw [isValidZeroConfig5_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp [zeroConfig_apply, hAdiag i]
    · simp only [zeroConfig_apply, decide_eq_true_eq]
      exact hrowA_eq i
    · simp only [zeroConfig_apply, decide_eq_true_eq]
      simp_rw [hA_col_zero]
      exact hrowB_pos j
  exact ⟨hpropA, hpropB, hval⟩

/-- All RF-matrices of a bad pseudo-Frobenius number `f ∈ badPF S g` have the same
$0$-configuration. -/
theorem hasSameZeroConfig_of_badPF {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {f : ℤ}
    {A A' : Matrix (Fin 5) (Fin 5) ℤ} (hS : S.IsAlmostSymmetricNumerical)
    (hg_gen : AddSubmonoid.closure (Set.range g) = S) (hg_pos : ∀ i : Fin 5, 0 < g i)
    (hf : f ∈ badPF S g) (hA : IsRFMatrix S g f A) (hA' : IsRFMatrix S g f A') :
    HasSameZeroConfig A A' := by
  have hf_mem := (mem_badPF_iff.mp hf).1
  have hf_ne := (mem_badPF_iff.mp hf).2.1
  have hFf_mem := (mem_pseudoFrobeniusSet_sub_of_isAlmostSymmetric hS hf_mem hf_ne).1
  obtain ⟨B, hB⟩ := exists_rfMatrix_of_mem_pseudoFrobeniusSet hg_gen hg_pos hFf_mem
  have hAB := (hasPropA_and_hasPropB_of_badPF hS hg_gen hg_pos hf hA hB).1
  have hA'B := (hasPropA_and_hasPropB_of_badPF hS hg_gen hg_pos hf hA' hB).1
  rw [hasPropA_iff] at hAB hA'B
  have hg_mem : ∀ i : Fin 5, g i ∈ S ∧ 0 < g i := fun i ↦
    ⟨hg_gen ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩, hg_pos i⟩
  have hAdiag := hA.diag_eq_neg_one hg_mem hf_mem
  have hA'diag := hA'.diag_eq_neg_one hg_mem hf_mem
  rw [hasSameZeroConfig_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [hAdiag i, hA'diag i]
  · exact (hAB.2 i j hij).trans (hA'B.2 i j hij).symm

/-- Equal `zeroConfig` form of `hasSameZeroConfig_of_badPF`: any two RF-matrices of `f ∈ badPF S g`
satisfy `zeroConfig A = zeroConfig A'`. -/
theorem zeroConfig_eq_of_badPF {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} {f : ℤ}
    {A A' : Matrix (Fin 5) (Fin 5) ℤ} (hS : S.IsAlmostSymmetricNumerical)
    (hg_gen : AddSubmonoid.closure (Set.range g) = S) (hg_pos : ∀ i : Fin 5, 0 < g i)
    (hf : f ∈ badPF S g) (hA : IsRFMatrix S g f A) (hA' : IsRFMatrix S g f A') :
    zeroConfig A = zeroConfig A' :=
  (zeroConfig_eq_iff_hasSameZeroConfig A A').mpr
    (hasSameZeroConfig_of_badPF hS hg_gen hg_pos hf hA hA')

end BadPFProperties

section LemmaRowsAndKey

/-- Structural row-overlap lemma: if a `5 × 5` integer matrix `A` has two positive entries and two
zeroes in every row and column and negative diagonal entries, then there exist two distinct rows
`i ≠ p` sharing a unique common positive column `j` (with second positive columns `k` and `q`
satisfying `k ≠ q`). -/
theorem lemma_rows {A : Matrix (Fin 5) (Fin 5) ℤ}
    (hA : HasTwoPosTwoZeroLines A) (hdiag : ∀ i : Fin 5, A i i < 0) :
    ∃ i p j k q : Fin 5,
      i ≠ p ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p ≠ j ∧ p ≠ q ∧ j ≠ q ∧ k ≠ q ∧
        (∀ l : Fin 5, 0 < A i l ↔ l = j ∨ l = k) ∧
        (∀ l : Fin 5, 0 < A p l ↔ l = j ∨ l = q) := by
  rw [hasTwoPosTwoZeroLines_iff] at hA
  let posRow : Fin 5 → Finset (Fin 5) := fun i ↦ Finset.univ.filter fun j : Fin 5 ↦ 0 < A i j
  let posCol : Fin 5 → Finset (Fin 5) := fun j ↦ Finset.univ.filter fun i : Fin 5 ↦ 0 < A i j
  have hrow_card : ∀ i : Fin 5, (posRow i).card = 2 := fun i ↦ (hA.1 i).1
  have hcol_card : ∀ j : Fin 5, (posCol j).card = 2 := fun j ↦ (hA.2 j).1
  have hex : ∃ j i p : Fin 5, i ∈ posCol j ∧ p ∈ posCol j ∧ i ≠ p ∧ posRow i ≠ posRow p := by
    by_contra hnot
    push Not at hnot
    have hfiber : ∀ j : Fin 5,
        (Finset.univ.filter fun m : Fin 5 ↦ posCol m = posCol j).card = 2 := by
      intro j
      obtain ⟨i, p, hip, hcol_eq⟩ := Finset.card_eq_two.mp (hcol_card j)
      have hi_mem : i ∈ posCol j := hcol_eq ▸ Finset.mem_insert_self i {p}
      have hp_mem : p ∈ posCol j := hcol_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p)
      have hrow_eq : posRow i = posRow p := hnot j i p hi_mem hp_mem hip
      have hj_row_i : j ∈ posRow i := by
        simp only [posRow, posCol, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem ⊢
        exact hi_mem
      obtain ⟨a, b, hab, hrow_i_eq⟩ := Finset.card_eq_two.mp (hrow_card i)
      have hj_ab : j = a ∨ j = b := by
        have := hrow_i_eq ▸ hj_row_i
        simpa using this
      obtain ⟨k, hjk, hrow_ik⟩ : ∃ k : Fin 5, j ≠ k ∧ posRow i = {j, k} := by
        rcases hj_ab with rfl | rfl
        · exact ⟨b, hab, hrow_i_eq⟩
        · exact ⟨a, hab.symm, by rw [hrow_i_eq, Finset.pair_comm]⟩
      have hk_row_i : k ∈ posRow i :=
        hrow_ik ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
      have hk_row_p : k ∈ posRow p := hrow_eq ▸ hk_row_i
      have hi_col_k : i ∈ posCol k := by simpa [posRow, posCol] using hk_row_i
      have hp_col_k : p ∈ posCol k := by simpa [posRow, posCol] using hk_row_p
      have hsub_k : {i, p} ⊆ posCol k := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      have hcol_k_eq : posCol k = posCol j := by
        rw [hcol_eq]
        have hle : ({i, p} : Finset (Fin 5)).card ≥ (posCol k).card := by
          rw [hcol_card k, Finset.card_pair hip]
        exact (Finset.eq_of_subset_of_card_le hsub_k hle).symm
      have hflt_eq : (Finset.univ.filter fun m : Fin 5 ↦ posCol m = posCol j) = {j, k} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hm
          have hi_col_m : i ∈ posCol m := hm ▸ hi_mem
          have hm_row_i : m ∈ posRow i := by simpa [posRow, posCol] using hi_col_m
          rw [hrow_ik] at hm_row_i
          simpa using hm_row_i
        · rintro (rfl | rfl)
          · rfl
          · exact hcol_k_eq
      rw [hflt_eq, Finset.card_pair hjk]
    have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 5)))
      (t := (Finset.univ : Finset (Fin 5)).image posCol) (f := posCol)
      (fun m _ ↦ Finset.mem_image_of_mem posCol (Finset.mem_univ m))
    have hcard_5 : (Finset.univ : Finset (Fin 5)).card = 5 := Fintype.card_fin 5
    have hsum_even :
        (∑ y ∈ (Finset.univ : Finset (Fin 5)).image posCol,
          (Finset.univ.filter fun m : Fin 5 ↦ posCol m = y).card) =
          2 * ((Finset.univ : Finset (Fin 5)).image posCol).card := by
      have hconst : ∀ y ∈ (Finset.univ : Finset (Fin 5)).image posCol,
          (Finset.univ.filter fun m : Fin 5 ↦ posCol m = y).card = 2 := by
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact hfiber j
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨j, i, p, hi_mem, hp_mem, hip, hrow_ne⟩ := hex
  have hj_row_i : j ∈ posRow i := by simpa [posRow, posCol] using hi_mem
  have hj_row_p : j ∈ posRow p := by simpa [posRow, posCol] using hp_mem
  obtain ⟨a₁, b₁, hab₁, hrow_i_eq⟩ := Finset.card_eq_two.mp (hrow_card i)
  have hj_ab₁ : j = a₁ ∨ j = b₁ := by
    have := hrow_i_eq ▸ hj_row_i
    simpa using this
  obtain ⟨k, hjk, hrow_ik⟩ : ∃ k : Fin 5, j ≠ k ∧ posRow i = {j, k} := by
    rcases hj_ab₁ with rfl | rfl
    · exact ⟨b₁, hab₁, hrow_i_eq⟩
    · exact ⟨a₁, hab₁.symm, by rw [hrow_i_eq, Finset.pair_comm]⟩
  obtain ⟨a₂, b₂, hab₂, hrow_p_eq⟩ := Finset.card_eq_two.mp (hrow_card p)
  have hj_ab₂ : j = a₂ ∨ j = b₂ := by
    have := hrow_p_eq ▸ hj_row_p
    simpa using this
  obtain ⟨q, hjq, hrow_pq⟩ : ∃ q : Fin 5, j ≠ q ∧ posRow p = {j, q} := by
    rcases hj_ab₂ with rfl | rfl
    · exact ⟨b₂, hab₂, hrow_p_eq⟩
    · exact ⟨a₂, hab₂.symm, by rw [hrow_p_eq, Finset.pair_comm]⟩
  have hkq : k ≠ q := fun h ↦ by
    apply hrow_ne
    rw [hrow_ik, hrow_pq, h]
  have hi_iff : ∀ l : Fin 5, 0 < A i l ↔ l = j ∨ l = k := fun l ↦ by
    have := Finset.ext_iff.mp hrow_ik l
    simpa [posRow] using this
  have hp_iff : ∀ l : Fin 5, 0 < A p l ↔ l = j ∨ l = q := fun l ↦ by
    have := Finset.ext_iff.mp hrow_pq l
    simpa [posRow] using this
  have hij : i ≠ j := fun h ↦ by
    have := (hi_iff i).mpr (Or.inl h)
    linarith [hdiag i]
  have hik : i ≠ k := fun h ↦ by
    have := (hi_iff i).mpr (Or.inr h)
    linarith [hdiag i]
  have hpj : p ≠ j := fun h ↦ by
    have := (hp_iff p).mpr (Or.inl h)
    linarith [hdiag p]
  have hpq : p ≠ q := fun h ↦ by
    have := (hp_iff p).mpr (Or.inr h)
    linarith [hdiag p]
  exact ⟨i, p, j, k, q, hip, hij, hik, hjk, hpj, hpq, hjq, hkq, hi_iff, hp_iff⟩

/-- Key uniqueness lemma: two bad pseudo-Frobenius numbers `f, f'` admitting aligned two-row
representations with `a_ij ≥ a_pj` and `b_ij ≥ b_pj` must be equal. -/
theorem lemma_key {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ}
    (hS : S.IsAlmostSymmetricNumerical)
    (hg_gen : AddSubmonoid.closure (Set.range g) = S)
    (hg_pos : ∀ i : Fin 5, 0 < g i)
    {f f' : ℤ} (hf : f ∈ badPF S g) (hf' : f' ∈ badPF S g)
    {i j k p q : Fin 5}
    (hidx : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p ≠ j ∧ p ≠ q ∧ j ≠ q ∧ q ≠ k)
    {a_ij a_ik a_pj a_pq b_ij b_ik b_pj b_pq : ℤ}
    (ha_pos : 0 < a_ij ∧ 0 < a_ik ∧ 0 < a_pj ∧ 0 < a_pq)
    (hb_pos : 0 < b_ij ∧ 0 < b_ik ∧ 0 < b_pj ∧ 0 < b_pq)
    (ha_ge : a_pj ≤ a_ij) (hb_ge : b_pj ≤ b_ij)
    (hf_eq1 : f = a_ij * (g j : ℤ) + a_ik * (g k : ℤ) - (g i : ℤ))
    (hf_eq2 : f = a_pj * (g j : ℤ) + a_pq * (g q : ℤ) - (g p : ℤ))
    (hf'_eq1 : f' = b_ij * (g j : ℤ) + b_ik * (g k : ℤ) - (g i : ℤ))
    (hf'_eq2 : f' = b_pj * (g j : ℤ) + b_pq * (g q : ℤ) - (g p : ℤ)) :
    f = f' := by
  wlog hle : b_pq ≤ a_pq generalizing f f' a_ij a_ik a_pj a_pq b_ij b_ik b_pj b_pq
  · exact (this hf' hf hb_pos ha_pos hb_ge ha_ge hf'_eq1 hf'_eq2 hf_eq1 hf_eq2 (by omega)).symm
  have hij : i ≠ j := hidx.1
  have hik : i ≠ k := hidx.2.1
  have hjk : j ≠ k := hidx.2.2.1
  have hjq : j ≠ q := hidx.2.2.2.2.2.1
  have hqk : q ≠ k := hidx.2.2.2.2.2.2
  have hg_mem_S : ∀ r : Fin 5, g r ∈ S := fun r ↦ hg_gen ▸ AddSubmonoid.subset_closure ⟨r, rfl⟩
  have hf_pf := (mem_badPF_iff.mp hf).1
  have hf'_pf := (mem_badPF_iff.mp hf').1
  have ha_pj_pos : 0 < a_pj := ha_pos.2.2.1
  have hb_ik_pos : 0 < b_ik := hb_pos.2.1
  have hlin_f :
      f = (a_pj + b_ij - b_pj) * (g j : ℤ) + b_ik * (g k : ℤ) +
        (a_pq - b_pq) * (g q : ℤ) - (g i : ℤ) := by
    linarith
  have hapq_eq : a_pq = b_pq := by
    by_cases hqi : q = i
    · by_contra hne
      have hdiff_ge : 1 ≤ a_pq - b_pq := by omega
      let c₁ : ℕ := (a_pj + b_ij - b_pj).toNat
      let c₂ : ℕ := b_ik.toNat
      let c₃ : ℕ := (a_pq - b_pq - 1).toNat
      have hc₁ : (c₁ : ℤ) = a_pj + b_ij - b_pj := Int.toNat_of_nonneg (by omega)
      have hc₂ : (c₂ : ℤ) = b_ik := Int.toNat_of_nonneg hb_ik_pos.le
      have hc₃ : (c₃ : ℤ) = a_pq - b_pq - 1 := Int.toNat_of_nonneg (by omega)
      let s : ℕ := c₁ * g j + c₂ * g k + c₃ * g i
      have hsS : s ∈ S := by
        refine S.add_mem (S.add_mem ?_ ?_) ?_
        · simpa [smul_eq_mul] using S.nsmul_mem (hg_mem_S j) c₁
        · simpa [smul_eq_mul] using S.nsmul_mem (hg_mem_S k) c₂
        · simpa [smul_eq_mul] using S.nsmul_mem (hg_mem_S i) c₃
      have hs_eq : (s : ℤ) = f := by
        have hs_cast : (s : ℤ) =
            (a_pj + b_ij - b_pj) * (g j : ℤ) + b_ik * (g k : ℤ) +
              (a_pq - b_pq - 1) * (g i : ℤ) := by
          push_cast [s]
          rw [hc₁, hc₂, hc₃]
        rw [hqi] at hlin_f
        linarith
      exact (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hf_pf).1 s hsS hs_eq
    · obtain ⟨A₀, hA₀⟩ := exists_rfMatrix_of_mem_pseudoFrobeniusSet hg_gen hg_pos hf_pf
      let row_i : Fin 5 → ℤ := fun l ↦
        if l = i then -1
        else if l = j then a_pj + b_ij - b_pj
        else if l = k then b_ik
        else if l = q then a_pq - b_pq
        else 0
      let M : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun r l ↦ if r = i then row_i l else A₀ r l
      have hM : IsRFMatrix S g f M := by
        rw [isRFMatrix_iff]
        intro r
        by_cases hri : r = i
        · subst hri
          have hMi : M r r = -1 := by simp [M, row_i]
          refine ⟨?_, ?_, ?_, ?_⟩
          · obtain ⟨t, htS, ht_eq⟩ :=
              (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hf_pf).2 (g r) (hg_mem_S r)
                (hg_pos r).ne'
            refine ⟨t, htS, ?_⟩
            rw [hMi]
            linarith
          · intro s hs hseq
            rw [hMi] at hseq
            exact (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hf_pf).1 s hs (by linarith)
          · intro l hlr
            dsimp only [M, Matrix.of_apply, row_i]
            simp only [↓reduceIte, hlr]
            split_ifs <;> omega
          · have hMi_j : M r j = a_pj + b_ij - b_pj := by
              simp [M, row_i, hij.symm]
            have hMi_k : M r k = b_ik := by
              simp [M, row_i, hik.symm, hjk.symm]
            have hMi_q : M r q = a_pq - b_pq := by
              simp [M, row_i, hqi, hjq.symm, hqk]
            have hMi_other : ∀ l : Fin 5, l ≠ r → l ≠ j → l ≠ k → l ≠ q → M r l = 0 := by
              intro l hlr hlj hlk hlq
              simp [M, row_i, hlr, hlj, hlk, hlq]
            have hsum_split : ∑ l : Fin 5, M r l * (g l : ℤ) =
                -(g r : ℤ) + (a_pj + b_ij - b_pj) * (g j : ℤ) + b_ik * (g k : ℤ) +
                  (a_pq - b_pq) * (g q : ℤ) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
              have hj_er : j ∈ Finset.univ.erase r :=
                Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hj_er]
              have hk_er : k ∈ (Finset.univ.erase r).erase j :=
                Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩⟩
              rw [← Finset.add_sum_erase _ _ hk_er]
              have hq_er : q ∈ ((Finset.univ.erase r).erase j).erase k :=
                Finset.mem_erase.mpr ⟨hqk, Finset.mem_erase.mpr
                  ⟨hjq.symm, Finset.mem_erase.mpr ⟨hqi, Finset.mem_univ _⟩⟩⟩
              rw [← Finset.add_sum_erase _ _ hq_er]
              have hrest : ∑ l ∈ (((Finset.univ.erase r).erase j).erase k).erase q,
                  M r l * (g l : ℤ) = 0 := Finset.sum_eq_zero fun l hl ↦ by
                have h1 := Finset.mem_erase.mp hl
                have h2 := Finset.mem_erase.mp h1.2
                have h3 := Finset.mem_erase.mp h2.2
                have h4 := Finset.mem_erase.mp h3.2
                simp [hMi_other l h4.1 h3.1 h2.1 h1.1]
              rw [hrest, add_zero, hMi, hMi_j, hMi_k, hMi_q]
              ring
            linarith
        · refine ⟨?_, ?_, ?_, ?_⟩
          · simpa [M, hri] using hA₀.sub_diag_mem r
          · simpa [M, hri] using hA₀.sub_diag_succ_notMem r
          · intro l hlr
            simpa [M, hri] using hA₀.nonneg_of_ne hlr
          · simpa [M, hri] using hA₀.row_sum_eq r
      have hf_ne := (mem_badPF_iff.mp hf).2.1
      have hFf_mem := (mem_pseudoFrobeniusSet_sub_of_isAlmostSymmetric hS hf_pf hf_ne).1
      obtain ⟨B₀, hB₀⟩ := exists_rfMatrix_of_mem_pseudoFrobeniusSet hg_gen hg_pos hFf_mem
      have hpropB := (hasPropA_and_hasPropB_of_badPF hS hg_gen hg_pos hf hM hB₀).2.1
      rw [hasPropB_iff, hasTwoPosTwoZeroLines_iff] at hpropB
      have hpos2 : (Finset.univ.filter fun l : Fin 5 ↦ 0 < M i l).card = 2 := (hpropB.1.1 i).1
      by_contra hne
      have hdiff_pos : 0 < a_pq - b_pq := by omega
      have hMj : 0 < M i j := by
        simp only [M, Matrix.of_apply, ↓reduceIte, row_i, hij.symm]
        omega
      have hMk : 0 < M i k := by
        simp only [M, Matrix.of_apply, ↓reduceIte, row_i, hik.symm, hjk.symm]
        omega
      have hMq : 0 < M i q := by
        simp only [M, Matrix.of_apply, ↓reduceIte, row_i, hqi, hjq.symm, hqk]
        omega
      let T : Finset (Fin 5) := {j, k, q}
      have hT_sub : T ⊆ Finset.univ.filter fun l : Fin 5 ↦ 0 < M i l := by
        intro l hl
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hl
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
        rcases hl with rfl | rfl | rfl <;> assumption
      have hT_card : T.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hqk.symm]
        simp [hjk, hjq]
      have hle_card := Finset.card_le_card hT_sub
      omega
  have hdiff_eq : f - f' = (a_pj - b_pj) * (g j : ℤ) := by
    rw [hf_eq2, hf'_eq2, hapq_eq]
    ring
  rcases le_total b_pj a_pj with hba | hab
  · let d : ℕ := (a_pj - b_pj).toNat
    have hd_cast : (d : ℤ) = a_pj - b_pj := Int.toNat_of_nonneg (by omega)
    rcases eq_or_ne d 0 with hd0 | hdne
    · have h0 : a_pj - b_pj = 0 := by omega
      rw [h0, zero_mul] at hdiff_eq
      linarith
    · exfalso
      have hdg_mem : d * g j ∈ S := by
        simpa [smul_eq_mul] using S.nsmul_mem (hg_mem_S j) d
      have hdg_ne : d * g j ≠ 0 := Nat.mul_ne_zero hdne (hg_pos j).ne'
      obtain ⟨t, htS, ht_eq⟩ := (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hf'_pf).2
        (d * g j) hdg_mem hdg_ne
      have htf : (t : ℤ) = f := by
        push_cast at ht_eq
        rw [hd_cast] at ht_eq
        linarith
      exact (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hf_pf).1 t htS htf
  · let d : ℕ := (b_pj - a_pj).toNat
    have hd_cast : (d : ℤ) = b_pj - a_pj := Int.toNat_of_nonneg (by omega)
    rcases eq_or_ne d 0 with hd0 | hdne
    · have h0 : a_pj - b_pj = 0 := by omega
      rw [h0, zero_mul] at hdiff_eq
      linarith
    · exfalso
      have hdg_mem : d * g j ∈ S := by
        simpa [smul_eq_mul] using S.nsmul_mem (hg_mem_S j) d
      have hdg_ne : d * g j ≠ 0 := Nat.mul_ne_zero hdne (hg_pos j).ne'
      obtain ⟨t, htS, ht_eq⟩ := (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hf_pf).2
        (d * g j) hdg_mem hdg_ne
      have htf' : (t : ℤ) = f' := by
        push_cast at ht_eq
        rw [hd_cast] at ht_eq
        linarith
      exact (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hf'_pf).1 t htS htf'

end LemmaRowsAndKey

section BadPFBoundAndMainTheorem

private lemma row_pos_eq_of_zeroConfig_eq {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ}
    (hg_gen : AddSubmonoid.closure (Set.range g) = S) (hg_pos : ∀ i : Fin 5, 0 < g i)
    {f₁ f₂ : ℤ} (hf₁ : f₁ ∈ badPF S g) (hf₂ : f₂ ∈ badPF S g)
    {A₁ A₂ : Matrix (Fin 5) (Fin 5) ℤ} (hA₁ : IsRFMatrix S g f₁ A₁)
    (hA₂ : IsRFMatrix S g f₂ A₂) (hzc : zeroConfig A₁ = zeroConfig A₂) :
    ∀ r l : Fin 5, 0 < A₁ r l ↔ 0 < A₂ r l := by
  have hg_mem : ∀ i : Fin 5, g i ∈ S ∧ 0 < g i := fun i ↦
    ⟨hg_gen ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩, hg_pos i⟩
  have h1d := hA₁.diag_eq_neg_one hg_mem (mem_badPF_iff.mp hf₁).1
  have h2d := hA₂.diag_eq_neg_one hg_mem (mem_badPF_iff.mp hf₂).1
  have hsame := (zeroConfig_eq_iff_hasSameZeroConfig A₁ A₂).mp hzc
  rw [hasSameZeroConfig_iff] at hsame
  intro r l
  by_cases hlr : l = r
  · subst hlr
    rw [h1d l, h2d l]
  · have hnn1 := hA₁.nonneg_of_ne hlr
    have hnn2 := hA₂.nonneg_of_ne hlr
    have h0 := hsame r l
    omega

private lemma badPF_two_pos_sum_eq {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ}
    (hg_gen : AddSubmonoid.closure (Set.range g) = S) (hg_pos : ∀ i : Fin 5, 0 < g i)
    {f : ℤ} (hf : f ∈ badPF S g) {A : Matrix (Fin 5) (Fin 5) ℤ} (hA : IsRFMatrix S g f A)
    {r c₁ c₂ : Fin 5} (hr1 : r ≠ c₁) (hr2 : r ≠ c₂) (hc : c₁ ≠ c₂)
    (hiff : ∀ l : Fin 5, 0 < A r l ↔ l = c₁ ∨ l = c₂) :
    f = A r c₁ * (g c₁ : ℤ) + A r c₂ * (g c₂ : ℤ) - (g r : ℤ) := by
  have hg_mem : ∀ i : Fin 5, g i ∈ S ∧ 0 < g i := fun i ↦
    ⟨hg_gen ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩, hg_pos i⟩
  have hdiag := hA.diag_eq_neg_one hg_mem (mem_badPF_iff.mp hf).1 r
  have hrs := hA.row_sum_eq r
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hrs
  have hc₁_er : c₁ ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hr1.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hc₁_er] at hrs
  have hc₂_er : c₂ ∈ (Finset.univ.erase r).erase c₁ :=
    Finset.mem_erase.mpr ⟨hc.symm, Finset.mem_erase.mpr ⟨hr2.symm, Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase _ _ hc₂_er] at hrs
  have hrest : ∑ l ∈ ((Finset.univ.erase r).erase c₁).erase c₂, A r l * (g l : ℤ) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      have h1 := Finset.mem_erase.mp hl
      have h2 := Finset.mem_erase.mp h1.2
      have h3 := Finset.mem_erase.mp h2.2
      have hnot : ¬ (0 < A r l) := by
        rw [hiff l]
        tauto
      have hnn := hA.nonneg_of_ne h3.1
      have h0 : A r l = 0 := by omega
      simp [h0]
  rw [hrest, add_zero, hdiag] at hrs
  linarith

/-- For an almost symmetric numerical semigroup `S` generated by `5` positive elements `g`, the
number of bad pseudo-Frobenius numbers is at most twice the number of valid `5 × 5`
$0$-configurations: `(badPF S g).ncard ≤ 2 * (Finset.univ.filter IsValidZeroConfig5).card`. -/
theorem prop_bad {S : AddSubmonoid ℕ} {g : Fin 5 → ℕ} (hS : S.IsAlmostSymmetricNumerical)
    (hg_gen : AddSubmonoid.closure (Set.range g) = S) (hg_pos : ∀ i : Fin 5, 0 < g i) :
    (badPF S g).ncard ≤ 2 * (Finset.univ.filter IsValidZeroConfig5).card := by
  classical
  have hS_ns : S.IsNumericalSemigroup := ((AddSubmonoid.isAlmostSymmetricNumerical_iff S).mp hS).1
  have hbad_fin : (badPF S g).Finite := (numericalType_eq_ncard_goodPF_add_badPF hS_ns g).2.1
  let Bfin : Finset ℤ := hbad_fin.toFinset
  let V : Finset (Matrix (Fin 5) (Fin 5) Bool) := Finset.univ.filter IsValidZeroConfig5
  have hmat_ex : ∀ f ∈ Bfin, ∃ A : Matrix (Fin 5) (Fin 5) ℤ,
      IsRFMatrix S g f A ∧ zeroConfig A ∈ V := by
    intro f hf
    have hf_bad : f ∈ badPF S g := hbad_fin.mem_toFinset.mp hf
    have hf_pf := (mem_badPF_iff.mp hf_bad).1
    have hf_ne := (mem_badPF_iff.mp hf_bad).2.1
    have hFf_pf := (mem_pseudoFrobeniusSet_sub_of_isAlmostSymmetric hS hf_pf hf_ne).1
    obtain ⟨A, hA⟩ := exists_rfMatrix_of_mem_pseudoFrobeniusSet hg_gen hg_pos hf_pf
    obtain ⟨B, hB⟩ := exists_rfMatrix_of_mem_pseudoFrobeniusSet hg_gen hg_pos hFf_pf
    have hval := (hasPropA_and_hasPropB_of_badPF hS hg_gen hg_pos hf_bad hA hB).2.2
    exact ⟨A, hA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩⟩
  let matOf : ℤ → Matrix (Fin 5) (Fin 5) ℤ := fun f ↦
    if hf : f ∈ Bfin then Classical.choose (hmat_ex f hf) else 0
  have hmat_spec : ∀ f (hf : f ∈ Bfin),
      IsRFMatrix S g f (matOf f) ∧ zeroConfig (matOf f) ∈ V := fun f hf ↦ by
    simpa [matOf, hf] using Classical.choose_spec (hmat_ex f hf)
  let cfgOf : ℤ → Matrix (Fin 5) (Fin 5) Bool := fun f ↦ zeroConfig (matOf f)
  have hfiber_le : ∀ v ∈ V, (Bfin.filter fun f ↦ cfgOf f = v).card ≤ 2 := by
    intro v _
    by_contra! hgt
    obtain ⟨f₁, hf₁, f₂, hf₂, f₃, hf₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    rw [Finset.mem_filter] at hf₁ hf₂ hf₃
    have h1_bad : f₁ ∈ badPF S g := hbad_fin.mem_toFinset.mp hf₁.1
    have h2_bad : f₂ ∈ badPF S g := hbad_fin.mem_toFinset.mp hf₂.1
    have h3_bad : f₃ ∈ badPF S g := hbad_fin.mem_toFinset.mp hf₃.1
    have hA₁ := (hmat_spec f₁ hf₁.1).1
    have hA₂ := (hmat_spec f₂ hf₂.1).1
    have hA₃ := (hmat_spec f₃ hf₃.1).1
    have hzc12 : zeroConfig (matOf f₁) = zeroConfig (matOf f₂) := hf₁.2.trans hf₂.2.symm
    have hzc13 : zeroConfig (matOf f₁) = zeroConfig (matOf f₃) := hf₁.2.trans hf₃.2.symm
    have hFf₁_pf := (mem_pseudoFrobeniusSet_sub_of_isAlmostSymmetric hS
      (mem_badPF_iff.mp h1_bad).1 (mem_badPF_iff.mp h1_bad).2.1).1
    obtain ⟨B₁, hB₁⟩ := exists_rfMatrix_of_mem_pseudoFrobeniusSet hg_gen hg_pos hFf₁_pf
    have hpropB₁ := (hasPropA_and_hasPropB_of_badPF hS hg_gen hg_pos h1_bad hA₁ hB₁).2.1
    rw [hasPropB_iff] at hpropB₁
    have hg_mem : ∀ r : Fin 5, g r ∈ S ∧ 0 < g r := fun r ↦
      ⟨hg_gen ▸ AddSubmonoid.subset_closure ⟨r, rfl⟩, hg_pos r⟩
    have hdiag₁ : ∀ r : Fin 5, matOf f₁ r r < 0 := fun r ↦ by
      rw [hA₁.diag_eq_neg_one hg_mem (mem_badPF_iff.mp h1_bad).1 r]
      decide
    obtain ⟨i, p, j, k, q, _, hij, hik, hjk, hpj, hpq, hjq, hkq, hi_iff, hp_iff⟩ :=
      lemma_rows hpropB₁.1 hdiag₁
    have hpos_eq12 := row_pos_eq_of_zeroConfig_eq hg_gen hg_pos h1_bad h2_bad hA₁ hA₂ hzc12
    have hpos_eq13 := row_pos_eq_of_zeroConfig_eq hg_gen hg_pos h1_bad h3_bad hA₁ hA₃ hzc13
    have hi_iff2 : ∀ l : Fin 5, 0 < matOf f₂ i l ↔ l = j ∨ l = k := fun l ↦
      (hpos_eq12 i l).symm.trans (hi_iff l)
    have hp_iff2 : ∀ l : Fin 5, 0 < matOf f₂ p l ↔ l = j ∨ l = q := fun l ↦
      (hpos_eq12 p l).symm.trans (hp_iff l)
    have hi_iff3 : ∀ l : Fin 5, 0 < matOf f₃ i l ↔ l = j ∨ l = k := fun l ↦
      (hpos_eq13 i l).symm.trans (hi_iff l)
    have hp_iff3 : ∀ l : Fin 5, 0 < matOf f₃ p l ↔ l = j ∨ l = q := fun l ↦
      (hpos_eq13 p l).symm.trans (hp_iff l)
    have hf₁_1 := badPF_two_pos_sum_eq hg_gen hg_pos h1_bad hA₁ hij hik hjk hi_iff
    have hf₁_2 := badPF_two_pos_sum_eq hg_gen hg_pos h1_bad hA₁ hpj hpq hjq hp_iff
    have hf₂_1 := badPF_two_pos_sum_eq hg_gen hg_pos h2_bad hA₂ hij hik hjk hi_iff2
    have hf₂_2 := badPF_two_pos_sum_eq hg_gen hg_pos h2_bad hA₂ hpj hpq hjq hp_iff2
    have hf₃_1 := badPF_two_pos_sum_eq hg_gen hg_pos h3_bad hA₃ hij hik hjk hi_iff3
    have hf₃_2 := badPF_two_pos_sum_eq hg_gen hg_pos h3_bad hA₃ hpj hpq hjq hp_iff3
    have ha_pos1 : 0 < matOf f₁ i j ∧ 0 < matOf f₁ i k ∧ 0 < matOf f₁ p j ∧ 0 < matOf f₁ p q :=
      ⟨(hi_iff j).mpr (Or.inl rfl), (hi_iff k).mpr (Or.inr rfl),
        (hp_iff j).mpr (Or.inl rfl), (hp_iff q).mpr (Or.inr rfl)⟩
    have ha_pos2 : 0 < matOf f₂ i j ∧ 0 < matOf f₂ i k ∧ 0 < matOf f₂ p j ∧ 0 < matOf f₂ p q :=
      ⟨(hi_iff2 j).mpr (Or.inl rfl), (hi_iff2 k).mpr (Or.inr rfl),
        (hp_iff2 j).mpr (Or.inl rfl), (hp_iff2 q).mpr (Or.inr rfl)⟩
    have ha_pos3 : 0 < matOf f₃ i j ∧ 0 < matOf f₃ i k ∧ 0 < matOf f₃ p j ∧ 0 < matOf f₃ p q :=
      ⟨(hi_iff3 j).mpr (Or.inl rfl), (hi_iff3 k).mpr (Or.inr rfl),
        (hp_iff3 j).mpr (Or.inl rfl), (hp_iff3 q).mpr (Or.inr rfl)⟩
    have hidx1 : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p ≠ j ∧ p ≠ q ∧ j ≠ q ∧ q ≠ k :=
      ⟨hij, hik, hjk, hpj, hpq, hjq, hkq.symm⟩
    have hidx2 : p ≠ j ∧ p ≠ q ∧ j ≠ q ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ k ≠ q :=
      ⟨hpj, hpq, hjq, hij, hik, hjk, hkq⟩
    rcases le_total (matOf f₁ p j) (matOf f₁ i j) with h1 | h1 <;>
      rcases le_total (matOf f₂ p j) (matOf f₂ i j) with h2 | h2 <;>
      rcases le_total (matOf f₃ p j) (matOf f₃ i j) with h3 | h3
    · exact h12 (lemma_key hS hg_gen hg_pos h1_bad h2_bad hidx1 ha_pos1 ha_pos2 h1 h2
        hf₁_1 hf₁_2 hf₂_1 hf₂_2)
    · exact h12 (lemma_key hS hg_gen hg_pos h1_bad h2_bad hidx1 ha_pos1 ha_pos2 h1 h2
        hf₁_1 hf₁_2 hf₂_1 hf₂_2)
    · exact h13 (lemma_key hS hg_gen hg_pos h1_bad h3_bad hidx1 ha_pos1 ha_pos3 h1 h3
        hf₁_1 hf₁_2 hf₃_1 hf₃_2)
    · exact h23 (lemma_key hS hg_gen hg_pos h2_bad h3_bad hidx2
        ⟨ha_pos2.2.2.1, ha_pos2.2.2.2, ha_pos2.1, ha_pos2.2.1⟩
        ⟨ha_pos3.2.2.1, ha_pos3.2.2.2, ha_pos3.1, ha_pos3.2.1⟩ h2 h3
        hf₂_2 hf₂_1 hf₃_2 hf₃_1)
    · exact h23 (lemma_key hS hg_gen hg_pos h2_bad h3_bad hidx1 ha_pos2 ha_pos3 h2 h3
        hf₂_1 hf₂_2 hf₃_1 hf₃_2)
    · exact h13 (lemma_key hS hg_gen hg_pos h1_bad h3_bad hidx2
        ⟨ha_pos1.2.2.1, ha_pos1.2.2.2, ha_pos1.1, ha_pos1.2.1⟩
        ⟨ha_pos3.2.2.1, ha_pos3.2.2.2, ha_pos3.1, ha_pos3.2.1⟩ h1 h3
        hf₁_2 hf₁_1 hf₃_2 hf₃_1)
    · exact h12 (lemma_key hS hg_gen hg_pos h1_bad h2_bad hidx2
        ⟨ha_pos1.2.2.1, ha_pos1.2.2.2, ha_pos1.1, ha_pos1.2.1⟩
        ⟨ha_pos2.2.2.1, ha_pos2.2.2.2, ha_pos2.1, ha_pos2.2.1⟩ h1 h2
        hf₁_2 hf₁_1 hf₂_2 hf₂_1)
    · exact h12 (lemma_key hS hg_gen hg_pos h1_bad h2_bad hidx2
        ⟨ha_pos1.2.2.1, ha_pos1.2.2.2, ha_pos1.1, ha_pos1.2.1⟩
        ⟨ha_pos2.2.2.1, ha_pos2.2.2.2, ha_pos2.1, ha_pos2.2.1⟩ h1 h2
        hf₁_2 hf₁_1 hf₂_2 hf₂_1)
  have hmaps : ∀ f ∈ Bfin, cfgOf f ∈ V := fun f hf ↦ (hmat_spec f hf).2
  have hsum := Finset.card_eq_sum_card_fiberwise (s := Bfin) (t := V) (f := cfgOf) hmaps
  rw [← hbad_fin.coe_toFinset, Set.ncard_coe_finset]
  calc Bfin.card = ∑ v ∈ V, (Bfin.filter fun f ↦ cfgOf f = v).card := hsum
    _ ≤ ∑ _ ∈ V, 2 := Finset.sum_le_sum fun v hv ↦ hfiber_le v hv
    _ = 2 * V.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private def pair4 : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

private lemma pair4_lt (k : Fin 6) : (pair4 k).1 < (pair4 k).2 := by
  fin_cases k <;> decide

private lemma exists_pair4_of_lt {a b : Fin 4} (hab : a < b) : ∃ k : Fin 6, pair4 k = (a, b) := by
  fin_cases a <;> fin_cases b <;> simp at hab
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

private def rowVec (i : Fin 5) (k : Fin 6) (j : Fin 5) : Bool :=
  let p := pair4 k
  decide (j = i.succAbove p.1 ∨ j = i.succAbove p.2)

private lemma rowVec_diag (i : Fin 5) (k : Fin 6) : rowVec i k i = false := by
  simp only [rowVec, decide_eq_false_iff_not, not_or]
  exact ⟨(Fin.succAbove_ne i _).symm, (Fin.succAbove_ne i _).symm⟩

private lemma rowVec_card (i : Fin 5) (k : Fin 6) :
    (Finset.univ.filter fun j : Fin 5 ↦ rowVec i k j = true).card = 2 := by
  have hflt : (Finset.univ.filter fun j : Fin 5 ↦ rowVec i k j = true) =
      {i.succAbove (pair4 k).1, i.succAbove (pair4 k).2} := by
    ext j
    simp [rowVec]
  have hne : i.succAbove (pair4 k).1 ≠ i.succAbove (pair4 k).2 := fun h ↦
    (pair4_lt k).ne (Fin.succAbove_right_injective h)
  rw [hflt, Finset.card_pair hne]

private lemma rowVec_inj (i : Fin 5) : Function.Injective (rowVec i) := by
  intro k₁ k₂ h
  have h1 : rowVec i k₁ (i.succAbove (pair4 k₁).1) = true := by simp [rowVec]
  have h2 : rowVec i k₁ (i.succAbove (pair4 k₁).2) = true := by simp [rowVec]
  rw [h] at h1 h2
  simp only [rowVec, decide_eq_true_eq, Fin.succAbove_right_inj] at h1 h2
  have hlt1 := pair4_lt k₁
  have hlt2 := pair4_lt k₂
  have hp : pair4 k₁ = pair4 k₂ := by
    ext <;> omega
  fin_cases k₁ <;> fin_cases k₂ <;> simp_all [pair4]

private lemma exists_rowVec_of_valid (i : Fin 5) (r : Fin 5 → Bool) (hi : r i = false)
    (hc : (Finset.univ.filter fun j : Fin 5 ↦ r j = true).card = 2) :
    ∃ k : Fin 6, rowVec i k = r := by
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hc
  wlog hab_lt : a < b generalizing a b
  · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab_lt) hab.symm
    exact this b a hab.symm (by rw [hset, Finset.pair_comm]) hba
  have ha_true : r a = true := by
    have ha_mem : a ∈ Finset.univ.filter fun j : Fin 5 ↦ r j = true := by
      rw [hset]
      exact Finset.mem_insert_self a {b}
    exact (Finset.mem_filter.mp ha_mem).2
  have hb_true : r b = true := by
    have hb_mem : b ∈ Finset.univ.filter fun j : Fin 5 ↦ r j = true := by
      rw [hset]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    exact (Finset.mem_filter.mp hb_mem).2
  have hai : a ≠ i := fun h ↦ by rw [h, hi] at ha_true; cases ha_true
  have hbi : b ≠ i := fun h ↦ by rw [h, hi] at hb_true; cases hb_true
  obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hai
  obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hbi
  have ha'b' : a' < b' := by
    rw [← ha', ← hb'] at hab_lt
    exact (Fin.strictMono_succAbove i).lt_iff_lt.mp hab_lt
  obtain ⟨k, hk⟩ := exists_pair4_of_lt ha'b'
  refine ⟨k, funext fun j ↦ ?_⟩
  have hiff : rowVec i k j = true ↔ r j = true := by
    simp only [rowVec, hk, decide_eq_true_eq, ha', hb']
    have hj_mem : j ∈ Finset.univ.filter (fun x : Fin 5 ↦ r x = true) ↔ r j = true := by
      simp
    rw [← hj_mem, hset]
    simp
  cases hL : rowVec i k j <;> cases hR : r j <;> simp_all

private def colCount4 (k₀ k₁ k₂ k₃ : Fin 6) (j : Fin 5) : ℕ :=
  (if rowVec 0 k₀ j then 1 else 0) + (if rowVec 1 k₁ j then 1 else 0) +
    (if rowVec 2 k₂ j then 1 else 0) + (if rowVec 3 k₃ j then 1 else 0)

private def isValidQuad (k₀ k₁ k₂ k₃ : Fin 6) : Bool :=
  let c0 := colCount4 k₀ k₁ k₂ k₃ 0
  let c1 := colCount4 k₀ k₁ k₂ k₃ 1
  let c2 := colCount4 k₀ k₁ k₂ k₃ 2
  let c3 := colCount4 k₀ k₁ k₂ k₃ 3
  let c4 := colCount4 k₀ k₁ k₂ k₃ 4
  (c0 == 1 || c0 == 2) && (c1 == 1 || c1 == 2) &&
    (c2 == 1 || c2 == 2) && (c3 == 1 || c3 == 2) && (c4 == 2)

private def mkConfig5 (k₀ k₁ k₂ k₃ : Fin 6) : Matrix (Fin 5) (Fin 5) Bool :=
  Matrix.of fun i j ↦ match i with
    | 0 => rowVec 0 k₀ j
    | 1 => rowVec 1 k₁ j
    | 2 => rowVec 2 k₂ j
    | 3 => rowVec 3 k₃ j
    | 4 => decide (colCount4 k₀ k₁ k₂ k₃ j = 1)

private lemma mkConfig5_valid {k₀ k₁ k₂ k₃ : Fin 6}
    (h : isValidQuad k₀ k₁ k₂ k₃ = true) :
    IsValidZeroConfig5 (mkConfig5 k₀ k₁ k₂ k₃) := by
  simp only [isValidQuad, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩
  have hcol_all : ∀ j : Fin 5, colCount4 k₀ k₁ k₂ k₃ j = 1 ∨ colCount4 k₀ k₁ k₂ k₃ j = 2 := by
    intro j
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact Or.inr hc4
  have hdiag : ∀ i : Fin 5, mkConfig5 k₀ k₁ k₂ k₃ i i = false := by
    intro i
    fin_cases i
    · exact rowVec_diag 0 k₀
    · exact rowVec_diag 1 k₁
    · exact rowVec_diag 2 k₂
    · exact rowVec_diag 3 k₃
    · simp [mkConfig5, hc4]
  have hrow_eq : ∀ (i : Fin 5) (r : Fin 5 → Bool), (∀ j, mkConfig5 k₀ k₁ k₂ k₃ i j = r j) →
      (Finset.univ.filter fun j : Fin 5 ↦ r j = true).card = 2 →
      (Finset.univ.filter fun j : Fin 5 ↦ mkConfig5 k₀ k₁ k₂ k₃ i j = true).card = 2 := by
    intro i r hr hc
    have hflt : (Finset.univ.filter fun j : Fin 5 ↦ mkConfig5 k₀ k₁ k₂ k₃ i j = true) =
        Finset.univ.filter fun j : Fin 5 ↦ r j = true := by ext j; simp [hr j]
    rw [hflt, hc]
  have hrow0 := hrow_eq 0 (rowVec 0 k₀) (fun _ ↦ rfl) (rowVec_card 0 k₀)
  have hrow1 := hrow_eq 1 (rowVec 1 k₁) (fun _ ↦ rfl) (rowVec_card 1 k₁)
  have hrow2 := hrow_eq 2 (rowVec 2 k₂) (fun _ ↦ rfl) (rowVec_card 2 k₂)
  have hrow3 := hrow_eq 3 (rowVec 3 k₃) (fun _ ↦ rfl) (rowVec_card 3 k₃)
  have hcol : ∀ j : Fin 5,
      (Finset.univ.filter fun i : Fin 5 ↦ mkConfig5 k₀ k₁ k₂ k₃ i j = true).card = 2 := by
    intro j
    have hsum :
        (Finset.univ.filter fun i : Fin 5 ↦ mkConfig5 k₀ k₁ k₂ k₃ i j = true).card =
          colCount4 k₀ k₁ k₂ k₃ j + (if colCount4 k₀ k₁ k₂ k₃ j = 1 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      change colCount4 k₀ k₁ k₂ k₃ j +
        (if decide (colCount4 k₀ k₁ k₂ k₃ j = 1) = true then 1 else 0) = _
      by_cases hc : colCount4 k₀ k₁ k₂ k₃ j = 1 <;> simp [hc]
    rw [hsum]
    rcases hcol_all j with hj1 | hj2
    · simp [hj1]
    · simp [hj2]
  have hrow4 :
      (Finset.univ.filter fun j : Fin 5 ↦ mkConfig5 k₀ k₁ k₂ k₃ 4 j = true).card = 2 := by
    have hdouble :
        (∑ i : Fin 5,
            (Finset.univ.filter fun j : Fin 5 ↦ mkConfig5 k₀ k₁ k₂ k₃ i j = true).card) =
          ∑ j : Fin 5,
            (Finset.univ.filter fun i : Fin 5 ↦ mkConfig5 k₀ k₁ k₂ k₃ i j = true).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hL : (∑ i : Fin 5,
        (Finset.univ.filter fun j : Fin 5 ↦ mkConfig5 k₀ k₁ k₂ k₃ i j = true).card) =
        8 + (Finset.univ.filter fun j : Fin 5 ↦ mkConfig5 k₀ k₁ k₂ k₃ 4 j = true).card := by
      rw [Fin.sum_univ_five, hrow0, hrow1, hrow2, hrow3]
    have hR : (∑ j : Fin 5,
        (Finset.univ.filter fun i : Fin 5 ↦ mkConfig5 k₀ k₁ k₂ k₃ i j = true).card) = 10 := by
      rw [Finset.sum_congr rfl fun j _ ↦ hcol j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      decide
    omega
  rw [isValidZeroConfig5_iff]
  refine ⟨hdiag, fun i ↦ ?_, hcol⟩
  fin_cases i
  · exact hrow0
  · exact hrow1
  · exact hrow2
  · exact hrow3
  · exact hrow4

private def rowCode : ℕ → ℕ → ℕ
  | 0, 0 => 110
  | 0, 1 => 1010
  | 0, 2 => 10010
  | 0, 3 => 1100
  | 0, 4 => 10100
  | 0, 5 => 11000
  | 1, 0 => 101
  | 1, 1 => 1001
  | 1, 2 => 10001
  | 1, 3 => 1100
  | 1, 4 => 10100
  | 1, 5 => 11000
  | 2, 0 => 11
  | 2, 1 => 1001
  | 2, 2 => 10001
  | 2, 3 => 1010
  | 2, 4 => 10010
  | 2, 5 => 11000
  | 3, 0 => 11
  | 3, 1 => 101
  | 3, 2 => 10001
  | 3, 3 => 110
  | 3, 4 => 10010
  | 3, 5 => 10100
  | _, _ => 0

private lemma rowVec_code_eq {i : Fin 5} (hi : i ≠ 4) (k : Fin 6) :
    (if rowVec i k 0 then 1 else 0) +
      10 * (if rowVec i k 1 then 1 else 0) +
      100 * (if rowVec i k 2 then 1 else 0) +
      1000 * (if rowVec i k 3 then 1 else 0) +
      10000 * (if rowVec i k 4 then 1 else 0) = rowCode i.1 k.1 := by
  fin_cases i
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · contradiction

private lemma rowVec_sum_eq {i : Fin 5} (hi : i ≠ 4) (k : Fin 6) :
    (if rowVec i k 0 then 1 else 0) +
      (if rowVec i k 1 then 1 else 0) +
      (if rowVec i k 2 then 1 else 0) +
      (if rowVec i k 3 then 1 else 0) +
      (if rowVec i k 4 then 1 else 0) = 2 := by
  fin_cases i
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · contradiction

private def isValidCode (s : ℕ) : Bool :=
  s == 21122 || s == 21212 || s == 21221 || s == 22112 || s == 22121 || s == 22211

private lemma isValidQuad_eq_isValidCode (k₀ k₁ k₂ k₃ : Fin 6) :
    isValidQuad k₀ k₁ k₂ k₃ =
      isValidCode (rowCode 0 k₀.1 + rowCode 1 k₁.1 + rowCode 2 k₂.1 + rowCode 3 k₃.1) := by
  have hc_sum :
      colCount4 k₀ k₁ k₂ k₃ 0 + colCount4 k₀ k₁ k₂ k₃ 1 + colCount4 k₀ k₁ k₂ k₃ 2 +
        colCount4 k₀ k₁ k₂ k₃ 3 + colCount4 k₀ k₁ k₂ k₃ 4 = 8 := by
    have h0 := rowVec_sum_eq (by decide : (0 : Fin 5) ≠ 4) k₀
    have h1 := rowVec_sum_eq (by decide : (1 : Fin 5) ≠ 4) k₁
    have h2 := rowVec_sum_eq (by decide : (2 : Fin 5) ≠ 4) k₂
    have h3 := rowVec_sum_eq (by decide : (3 : Fin 5) ≠ 4) k₃
    dsimp only [colCount4]
    omega
  have hc0_le : colCount4 k₀ k₁ k₂ k₃ 0 ≤ 4 := by dsimp only [colCount4]; split_ifs <;> omega
  have hc1_le : colCount4 k₀ k₁ k₂ k₃ 1 ≤ 4 := by dsimp only [colCount4]; split_ifs <;> omega
  have hc2_le : colCount4 k₀ k₁ k₂ k₃ 2 ≤ 4 := by dsimp only [colCount4]; split_ifs <;> omega
  have hc3_le : colCount4 k₀ k₁ k₂ k₃ 3 ≤ 4 := by dsimp only [colCount4]; split_ifs <;> omega
  have hc4_le : colCount4 k₀ k₁ k₂ k₃ 4 ≤ 4 := by dsimp only [colCount4]; split_ifs <;> omega
  have hcode :
      rowCode 0 k₀.1 + rowCode 1 k₁.1 + rowCode 2 k₂.1 + rowCode 3 k₃.1 =
        colCount4 k₀ k₁ k₂ k₃ 0 + 10 * colCount4 k₀ k₁ k₂ k₃ 1 +
          100 * colCount4 k₀ k₁ k₂ k₃ 2 + 1000 * colCount4 k₀ k₁ k₂ k₃ 3 +
          10000 * colCount4 k₀ k₁ k₂ k₃ 4 := by
    have h0 : _ = rowCode 0 k₀.1 := rowVec_code_eq (by decide : (0 : Fin 5) ≠ 4) k₀
    have h1 : _ = rowCode 1 k₁.1 := rowVec_code_eq (by decide : (1 : Fin 5) ≠ 4) k₁
    have h2 : _ = rowCode 2 k₂.1 := rowVec_code_eq (by decide : (2 : Fin 5) ≠ 4) k₂
    have h3 : _ = rowCode 3 k₃.1 := rowVec_code_eq (by decide : (3 : Fin 5) ≠ 4) k₃
    rw [← h0, ← h1, ← h2, ← h3]
    dsimp only [colCount4]
    ring
  rw [hcode, Bool.eq_iff_iff]
  simp only [isValidQuad, isValidCode, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rw [h0, h1, h2, h3, h4] at hc_sum ⊢ <;> omega
  · intro h
    rcases h with ((((h | h) | h) | h) | h) | h <;>
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

private def sum6Nat (f : ℕ → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

private lemma sum_fin6_eq_sum6Nat (f : ℕ → ℕ) : (∑ k : Fin 6, f k.1) = sum6Nat f := by
  rw [Fin.sum_univ_six]
  rfl

private def branchCount (k₀ : ℕ) : ℕ :=
  sum6Nat fun k₁ ↦ sum6Nat fun k₂ ↦ sum6Nat fun k₃ ↦
    if isValidCode (rowCode 0 k₀ + rowCode 1 k₁ + rowCode 2 k₂ + rowCode 3 k₃) then 1 else 0

private lemma branch_card_eq (k₀ : Fin 6) :
    (Finset.univ.filter fun t : Fin 6 × Fin 6 × Fin 6 ↦
      isValidQuad k₀ t.1 t.2.1 t.2.2 = true).card = branchCount k₀.1 := by
  rw [Finset.card_filter]
  simp_rw [Fintype.sum_prod_type, isValidQuad_eq_isValidCode, Fin.sum_univ_six]
  rfl

private lemma branchCount_0 : branchCount 0 = 36 := rfl
private lemma branchCount_1 : branchCount 1 = 36 := rfl
private lemma branchCount_2 : branchCount 2 = 36 := rfl
private lemma branchCount_3 : branchCount 3 = 36 := rfl
private lemma branchCount_4 : branchCount 4 = 36 := rfl
private lemma branchCount_5 : branchCount 5 = 36 := rfl

/-- Any pair `(A, B)` of `5 × 5` matrices satisfying properties `(a)` and `(b)` has
`IsValidZeroConfig5 (zeroConfig A)`, showing that every `(a)+(b)` $0$-configuration is counted in
`card_isValidZeroConfig5_eq` (`N ≤ 216`). -/
theorem isValidZeroConfig5_of_hasPropA_hasPropB {A B : Matrix (Fin 5) (Fin 5) ℤ}
    (hA : HasPropA A B) (hB : HasPropB A B) : IsValidZeroConfig5 (zeroConfig A) := by
  classical
  rw [hasPropA_iff] at hA
  rw [hasPropB_iff, hasTwoPosTwoZeroLines_iff, hasTwoPosTwoZeroLines_iff] at hB
  let zA : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p ↦ A p.1 p.2 = 0
  let zB : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p ↦ B p.1 p.2 = 0
  let off : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hzA : zA.card = 10 := by
    rw [show zA.card = _ from sum_filter_eq_zero_rows5 A]
    simp_rw [fun i ↦ (hB.1.1 i).2]; decide
  have hzB : zB.card = 10 := by
    rw [show zB.card = _ from sum_filter_eq_zero_rows5 B]
    simp_rw [fun i ↦ (hB.2.1 i).2]; decide
  have hsub : off ⊆ (zA ∩ off) ∪ zB.image Prod.swap := fun p hp ↦ by
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    by_cases hpA : A p.1 p.2 = 0
    · exact Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpA⟩, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p.2, p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          not_not.mp fun hB0 ↦ hpA ((hA.2 p.1 p.2 hne).mpr hB0)⟩, rfl⟩)
  have hoff : off.card = 20 := by decide
  have hle : 20 ≤ (zA ∩ off).card + zB.card := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (zB.image Prod.swap).card ≤ zB.card := Finset.card_image_le
    omega
  refine isValidZeroConfig5_iff.mpr ⟨fun i ↦ ?_,
    fun i ↦ by simpa [zeroConfig_apply] using (hB.1.1 i).2,
    fun j ↦ by simpa [zeroConfig_apply] using (hB.1.2 j).2⟩
  by_contra h0
  have hii : (i, i) ∈ zA \ (zA ∩ off) := by
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_eq, not_true_eq_false, and_false, not_false_eq_true, and_true, zA, off]
    simpa [zeroConfig_apply] using h0
  have hlt : (zA ∩ off).card < zA.card :=
    Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne fun h ↦ by
      rw [h, Finset.sdiff_self] at hii; exact Finset.notMem_empty _ hii)
  omega

/-- There are exactly `216` valid $0$-configurations of `5 × 5` matrices satisfying property `(b)`
with nonzero diagonal (`IsValidZeroConfig5`). -/
theorem card_isValidZeroConfig5_eq :
    (Finset.univ.filter IsValidZeroConfig5).card = 216 := by
  let B : Fin 6 → Finset (Fin 6 × Fin 6 × Fin 6) := fun k₀ ↦
    Finset.univ.filter fun t ↦ isValidQuad k₀ t.1 t.2.1 t.2.2 = true
  let Q : Finset ((_ : Fin 6) × (Fin 6 × Fin 6 × Fin 6)) := Finset.univ.sigma B
  have hbij : (Finset.univ.filter IsValidZeroConfig5).card = Q.card := by
    refine (Finset.card_bij (fun q _ ↦ mkConfig5 q.1 q.2.1 q.2.2.1 q.2.2.2) ?_ ?_ ?_).symm
    · intro q hq
      rw [Finset.mem_sigma, Finset.mem_filter] at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mkConfig5_valid hq.2.2⟩
    · intro q₁ _ q₂ _ h
      have h0 : rowVec 0 q₁.1 = rowVec 0 q₂.1 := funext fun j ↦ by
        simpa [mkConfig5] using congrFun (congrFun h 0) j
      have h1 : rowVec 1 q₁.2.1 = rowVec 1 q₂.2.1 := funext fun j ↦ by
        simpa [mkConfig5] using congrFun (congrFun h 1) j
      have h2 : rowVec 2 q₁.2.2.1 = rowVec 2 q₂.2.2.1 := funext fun j ↦ by
        simpa [mkConfig5] using congrFun (congrFun h 2) j
      have h3 : rowVec 3 q₁.2.2.2 = rowVec 3 q₂.2.2.2 := funext fun j ↦ by
        simpa [mkConfig5] using congrFun (congrFun h 3) j
      have hk0 : q₁.1 = q₂.1 := rowVec_inj 0 h0
      have hk1 : q₁.2.1 = q₂.2.1 := rowVec_inj 1 h1
      have hk2 : q₁.2.2.1 = q₂.2.2.1 := rowVec_inj 2 h2
      have hk3 : q₁.2.2.2 = q₂.2.2.2 := rowVec_inj 3 h3
      rcases q₁ with ⟨a₀, a₁, a₂, a₃⟩
      rcases q₂ with ⟨b₀, b₁, b₂, b₃⟩
      dsimp only at hk0 hk1 hk2 hk3
      subst hk0 hk1 hk2 hk3
      rfl
    · intro C hC
      have hC_val : IsValidZeroConfig5 C := (Finset.mem_filter.mp hC).2
      rw [isValidZeroConfig5_iff] at hC_val
      obtain ⟨hC_diag, hC_row, hC_col⟩ := hC_val
      obtain ⟨k₀, hk₀⟩ := exists_rowVec_of_valid 0 (C 0) (hC_diag 0) (hC_row 0)
      obtain ⟨k₁, hk₁⟩ := exists_rowVec_of_valid 1 (C 1) (hC_diag 1) (hC_row 1)
      obtain ⟨k₂, hk₂⟩ := exists_rowVec_of_valid 2 (C 2) (hC_diag 2) (hC_row 2)
      obtain ⟨k₃, hk₃⟩ := exists_rowVec_of_valid 3 (C 3) (hC_diag 3) (hC_row 3)
      have hcol_sum : ∀ j : Fin 5,
          colCount4 k₀ k₁ k₂ k₃ j + (if C 4 j = true then 1 else 0) = 2 := by
        intro j
        have hcj := hC_col j
        rw [Finset.card_filter, Fin.sum_univ_five] at hcj
        have h0j : rowVec 0 k₀ j = C 0 j := congrFun hk₀ j
        have h1j : rowVec 1 k₁ j = C 1 j := congrFun hk₁ j
        have h2j : rowVec 2 k₂ j = C 2 j := congrFun hk₂ j
        have h3j : rowVec 3 k₃ j = C 3 j := congrFun hk₃ j
        dsimp only [colCount4]
        rw [h0j, h1j, h2j, h3j]
        linarith
      have hquad : isValidQuad k₀ k₁ k₂ k₃ = true := by
        have hc_opts : ∀ j : Fin 5, colCount4 k₀ k₁ k₂ k₃ j = 1 ∨ colCount4 k₀ k₁ k₂ k₃ j = 2 := by
          intro j
          have := hcol_sum j
          by_cases h4j : C 4 j = true <;> simp_all
        have hc4 : colCount4 k₀ k₁ k₂ k₃ 4 = 2 := by
          have := hcol_sum 4
          rw [hC_diag 4] at this
          simpa using this
        simp only [isValidQuad, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        exact ⟨⟨⟨⟨hc_opts 0, hc_opts 1⟩, hc_opts 2⟩, hc_opts 3⟩, hc4⟩
      refine ⟨⟨k₀, (k₁, k₂, k₃)⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hquad⟩⟩,
        ?_⟩
      ext i j
      fin_cases i
      · exact congrFun hk₀ j
      · exact congrFun hk₁ j
      · exact congrFun hk₂ j
      · exact congrFun hk₃ j
      · have := hcol_sum j
        simp only [mkConfig5, Matrix.of_apply]
        by_cases h4j : C 4 j = true
        · simp_all
        · have hne1 : colCount4 k₀ k₁ k₂ k₃ j ≠ 1 := by simp_all
          simp_all
  have hQ_eq : Q.card = ∑ k₀ : Fin 6, (B k₀).card := by
    dsimp only [Q]
    rw [Finset.card_sigma]
  rw [hbij, hQ_eq]
  simp_rw [B, branch_card_eq, sum_fin6_eq_sum6Nat, sum6Nat]
  rw [branchCount_0, branchCount_1, branchCount_2, branchCount_3, branchCount_4, branchCount_5]

/-- Explicit $0$-configuration bound on the type of an almost symmetric numerical semigroup of
embedding dimension `5`: `S.numericalType ≤ 2 * (Finset.univ.filter IsValidZeroConfig5).card + 41`.
-/
theorem numericalType_le_of_isAlmostSymmetric_e5 {S : AddSubmonoid ℕ}
    (hS : S.IsAlmostSymmetricNumerical) (he : S.embeddingDimension = 5) :
    S.numericalType ≤ 2 * (Finset.univ.filter IsValidZeroConfig5).card + 41 := by
  classical
  have hS_ns : S.IsNumericalSemigroup := ((AddSubmonoid.isAlmostSymmetricNumerical_iff S).mp hS).1
  let Fmin : Finset ℕ := S.finite_minimalGenerators.toFinset
  have hFmin_card : Fmin.card = 5 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← AddSubmonoid.embeddingDimension_def, he]
  let e₀ : Fmin ≃ Fin 5 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hFmin_card])
  let g : Fin 5 → ℕ := fun i ↦ (e₀.symm i).1
  have hrange : Set.range g = S.minimalGenerators := by
    ext x
    simp only [Set.mem_range, g]
    constructor
    · rintro ⟨i, rfl⟩
      exact S.finite_minimalGenerators.mem_toFinset.mp (e₀.symm i).2
    · intro hx
      refine ⟨e₀ ⟨x, S.finite_minimalGenerators.mem_toFinset.mpr hx⟩, ?_⟩
      simp
  have hg_gen : AddSubmonoid.closure (Set.range g) = S := by
    rw [hrange, AddSubmonoid.closure_minimalGenerators]
  have hg_mem : ∀ i : Fin 5, g i ∈ S := fun i ↦
    hg_gen ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩
  have hg_pos : ∀ i : Fin 5, 0 < g i := fun i ↦ by
    have hi : g i ∈ S.minimalGenerators := hrange ▸ ⟨i, rfl⟩
    rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff] at hi
    exact hi.2.1
  have hpart := (numericalType_eq_ncard_goodPF_add_badPF hS_ns g).2.2
  have hgood := prop_good hS hg_mem hg_pos
  have hbad := prop_bad hS hg_gen hg_pos
  omega

/-- Every almost symmetric numerical semigroup of embedding dimension `5` has type bounded by an
absolute constant. -/
theorem thm_type :
    ∃ B : ℕ, ∀ S : AddSubmonoid ℕ,
      S.IsAlmostSymmetricNumerical → S.embeddingDimension = 5 → S.numericalType ≤ B :=
  ⟨473, fun S hS he ↦ by
    have hle := numericalType_le_of_isAlmostSymmetric_e5 hS he
    rw [card_isValidZeroConfig5_eq] at hle
    omega⟩

/-- Explicit numerical bound: every almost symmetric numerical semigroup of embedding dimension `5`
satisfies `S.numericalType ≤ 473`. -/
theorem remark_bound {S : AddSubmonoid ℕ} (hS : S.IsAlmostSymmetricNumerical)
    (he : S.embeddingDimension = 5) : S.numericalType ≤ 473 := by
  have hle := numericalType_le_of_isAlmostSymmetric_e5 hS he
  rw [card_isValidZeroConfig5_eq] at hle
  omega

end BadPFBoundAndMainTheorem

end Papers.arxiv_2208_14100
