module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2210_08167.Metatiles

import Mathlib.Data.Fintype.BigOperators

/-!
# Last-Metatile Recurrence (`arXiv:2210.08167`)

Formalizes the last-metatile decomposition bijection (`tilingSplitLastCutEquiv`) and Lemma 4.1
(`L:rr`, equations `e:rrBn` and `e:rrBnk`) in bounded-length, `Metatile`-subtype, and
finite-metatile forms.

## Main declarations

- **Last-metatile bijection**: `tilingSplitLastCutEquiv`, `tilingSplitLastCutEquiv_numCombs`,
  `tilingSplitLastCutEquiv_symm_numCombs`, `metatileLeEquivSigma`.
- **Lemma 4.1 (`L:rr`)**: `tilingCount_eq_ite_add_sum_metatiles`,
  `tilingKCount_eq_ite_add_sum_metatiles`, `tilingCount_eq_ite_add_sum_metatileSubtype`,
  `tilingKCount_eq_ite_add_sum_metatileSubtype`, `tilingCount_eq_ite_add_sum_finite_metatiles`,
  `tilingKCount_eq_ite_add_sum_finite_metatiles`.
- **Metatile generating functions (Lemmas 2.3 & 4.1)**:
  `sepFreeCount_generatingFunction_mul_metatiles`,
  `sepFreeCount_generatingFunction_eq_mul_inv_metatiles`.

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 4, lines 395–422 (Lemma 4.1, `L:rr`, equations `e:rrBn` and `e:rrBnk`):
  `tilingSplitLastCutEquiv`, `tilingCount_eq_ite_add_sum_metatiles`,
  `tilingKCount_eq_ite_add_sum_metatiles`, `tilingCount_eq_ite_add_sum_finite_metatiles`,
  `tilingKCount_eq_ite_add_sum_finite_metatiles`, `sepFreeCount_generatingFunction_mul_metatiles`,
  `sepFreeCount_generatingFunction_eq_mul_inv_metatiles`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### Last-Metatile Decomposition and Lemma 4.1 (`L:rr`) -/

section LastMetatileRecurrence

private lemma one_mem_combStarts_of_metatile {C : Comb} {n : ℕ}
    {T : RestrictedOverlapTiling C n} (hT : IsMetatile T) (hne : T.combStarts.Nonempty) :
    1 ∈ T.combStarts := by
  let x₀ := T.combStarts.min' hne
  have hx₀ := Finset.min'_mem _ hne
  by_cases hx1 : x₀ = 1
  · exact hx1 ▸ hx₀
  · have := (T.combStarts_subset x₀ hx₀).1
    have := (T.combStarts_subset x₀ hx₀).2
    have := C.length_pos
    exact ((isMetatile_iff.mp hT).2 (x₀ - 1) (by omega) (by omega)
      (hasCut_iff.mpr ⟨by omega, by omega,
        fun x hx ↦ Or.inr (by have := Finset.min'_le _ x hx; omega)⟩)).elim

private lemma length_one_of_combStarts_empty' {C : Comb} {n : ℕ}
    {T : RestrictedOverlapTiling C n} (hT : IsMetatile T) (h0 : T.combStarts = ∅) : n = 1 := by
  by_contra hne
  have hn2 : 1 < n := by have := (isMetatile_iff.mp hT).1; omega
  exact (isMetatile_iff.mp hT).2 1 le_rfl hn2 (hasCut_iff.mpr ⟨le_rfl, hn2, by simp [h0]⟩)

private def tilingPrefix {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n)
    {c : ℕ} (hc_cut : HasCut T c) : RestrictedOverlapTiling C (n - (n - c)) where
  combStarts := T.combStarts.filter (· ≤ c)
  squares := T.squares.filter (· ≤ c)
  combStarts_subset x hx := by
    rcases Finset.mem_filter.mp hx with ⟨hxT, hxc⟩
    have hx1 := (T.combStarts_subset x hxT).1
    have hcn := (hasCut_iff.mp hc_cut).2.1
    rcases (hasCut_iff.mp hc_cut).2.2 x hxT with hle | hge
    · exact ⟨hx1, by omega⟩
    · omega
  squares_subset j hj := by
    rcases Finset.mem_filter.mp hj with ⟨hjT, hjc⟩
    have hj1 := (Finset.mem_Icc.mp (T.squares_subset hjT)).1
    have hcn := (hasCut_iff.mp hc_cut).2.1
    exact Finset.mem_Icc.mpr ⟨hj1, by omega⟩
  combStarts_sepFree := T.combStarts_sepFree.subset (Finset.filter_subset _ _)
  squares_disjoint_combs j hj x hx c' hc' :=
    T.squares_disjoint_combs j (Finset.mem_filter.mp hj).1 x (Finset.mem_filter.mp hx).1 c' hc'
  cover := by
    have hcn := (hasCut_iff.mp hc_cut).2.1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_Icc]
    refine ⟨fun hj ↦ ?_, fun ⟨hj1, hjc⟩ ↦ ?_⟩
    · rcases hj with ⟨hjT, hjc⟩ | ⟨x, ⟨hxT, hxc⟩, c', hc', rfl⟩
      · exact ⟨(Finset.mem_Icc.mp (T.squares_subset hjT)).1, by omega⟩
      · have hx1 := (T.combStarts_subset x hxT).1
        have hc'lt := C.lt_length_of_mem_cells hc'
        rcases (hasCut_iff.mp hc_cut).2.2 x hxT with hle | hge
        · exact ⟨by omega, by omega⟩
        · omega
    · have hj_cov : j ∈ T.squares ∪ T.combStarts.biUnion (fun x ↦ C.cells.image (· + x)) := by
        rw [T.cover]; exact Finset.mem_Icc.mpr ⟨hj1, by omega⟩
      rcases Finset.mem_union.mp hj_cov with hjT | hjc_mem
      · exact Or.inl ⟨hjT, by omega⟩
      · rcases Finset.mem_biUnion.mp hjc_mem with ⟨x, hxT, hcx⟩
        rcases Finset.mem_image.mp hcx with ⟨c', hc', hEq⟩
        rcases (hasCut_iff.mp hc_cut).2.2 x hxT with hle | hge
        · have := C.length_pos
          exact Or.inr ⟨x, ⟨hxT, by omega⟩, c', hc', hEq⟩
        · omega

private def tilingSuffix {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n)
    {c : ℕ} (hc_cut : HasCut T c) : RestrictedOverlapTiling C (n - c) where
  combStarts := (T.combStarts.filter (c + 1 ≤ ·)).image (· - c)
  squares := (T.squares.filter (c + 1 ≤ ·)).image (· - c)
  combStarts_subset y hy := by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxT, hcx⟩
    have hxn := (T.combStarts_subset x hxT).2
    exact ⟨by omega, by omega⟩
  squares_subset j hj := by
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    rcases Finset.mem_filter.mp hi with ⟨hiT, hci⟩
    have hin := (Finset.mem_Icc.mp (T.squares_subset hiT)).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  combStarts_sepFree := by
    rw [isSepFree_iff_forall_lt]
    intro y₁ hy₁ y₂ hy₂ hlt
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
    rcases Finset.mem_filter.mp hx₁ with ⟨hx₁T, hc₁⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨hx₂T, hc₂⟩
    have hdiff : x₂ - c - (x₁ - c) = x₂ - x₁ := by omega
    rw [hdiff]
    exact isSepFree_iff_forall_lt.mp T.combStarts_sepFree x₁ hx₁T x₂ hx₂T (by omega)
  squares_disjoint_combs j hj y hy c' hc' hEq := by
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hi with ⟨hiT, hci⟩
    rcases Finset.mem_filter.mp hx with ⟨hxT, hcx⟩
    exact T.squares_disjoint_combs i hiT x hxT c' hc' (by omega)
  cover := by
    have hcn := (hasCut_iff.mp hc_cut).2.1
    ext j
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_Icc]
    refine ⟨fun hj ↦ ?_, fun ⟨hj1, hjl⟩ ↦ ?_⟩
    · rcases hj with ⟨i, ⟨hiT, hci⟩, rfl⟩ | ⟨y, ⟨x, ⟨hxT, hcx⟩, rfl⟩, c', hc', rfl⟩
      · have hin := (Finset.mem_Icc.mp (T.squares_subset hiT)).2
        exact ⟨by omega, by omega⟩
      · have hxn := (T.combStarts_subset x hxT).2
        have hc'lt := C.lt_length_of_mem_cells hc'
        exact ⟨by omega, by omega⟩
    · have hjc_cov : j + c ∈ T.squares ∪ T.combStarts.biUnion (fun x ↦ C.cells.image (· + x)) :=
        by rw [T.cover]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases Finset.mem_union.mp hjc_cov with hjT | hjc_mem
      · exact Or.inl ⟨j + c, ⟨hjT, by omega⟩, by omega⟩
      · rcases Finset.mem_biUnion.mp hjc_mem with ⟨x, hxT, hcx⟩
        rcases Finset.mem_image.mp hcx with ⟨c', hc', hEq⟩
        rcases (hasCut_iff.mp hc_cut).2.2 x hxT with hle | hge
        · have := C.lt_length_of_mem_cells hc'; omega
        · exact Or.inr ⟨x - c, ⟨x, ⟨hxT, hge⟩, rfl⟩, c', hc', by omega⟩

@[simp] private lemma combStarts_tilingPrefix {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n)
    {c : ℕ} (hc_cut : HasCut T c) :
    (tilingPrefix T hc_cut).combStarts = T.combStarts.filter (· ≤ c) := rfl

@[simp] private lemma combStarts_tilingSuffix {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n)
    {c : ℕ} (hc_cut : HasCut T c) :
    (tilingSuffix T hc_cut).combStarts = (T.combStarts.filter (c + 1 ≤ ·)).image (· - c) := rfl

private lemma isMetatile_tilingSuffix {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n)
    {c : ℕ} (hc_mem : c ∈ (Finset.Ico 1 n).filter (HasCut T))
    (hc_max : ∀ m ∈ (Finset.Ico 1 n).filter (HasCut T), m ≤ c) :
    IsMetatile (tilingSuffix T (Finset.mem_filter.mp hc_mem).2) := by
  have hcn : c < n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hc_mem).1).2
  have hc1 : 1 ≤ c := (Finset.mem_Ico.mp (Finset.mem_filter.mp hc_mem).1).1
  have hc_cut := (Finset.mem_filter.mp hc_mem).2
  refine isMetatile_iff.mpr ⟨by omega, fun m hm1 hml hcut ↦ ?_⟩
  have hTcut : HasCut T (c + m) := by
    refine hasCut_iff.mpr ⟨by omega, by omega, fun x hxT ↦ ?_⟩
    rcases (hasCut_iff.mp hc_cut).2.2 x hxT with hle | hge
    · exact Or.inl (by omega)
    · have hy : x - c ∈ (tilingSuffix T hc_cut).combStarts :=
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxT, hge⟩, rfl⟩
      rcases (hasCut_iff.mp hcut).2.2 (x - c) hy with hyle | hyge
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  have hle := hc_max (c + m)
    (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hTcut⟩)
  omega

private def tilingJoin {C : Comb} {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (T₁ : RestrictedOverlapTiling C (n - l)) (M : RestrictedOverlapTiling C l) :
    RestrictedOverlapTiling C n where
  combStarts := T₁.combStarts ∪ M.combStarts.image (· + (n - l))
  squares := T₁.squares ∪ M.squares.image (· + (n - l))
  combStarts_subset x hx := by
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · have h := T₁.combStarts_subset x hx₁; exact ⟨h.1, by omega⟩
    · rcases Finset.mem_image.mp hx₂ with ⟨y, hy, rfl⟩
      have h := M.combStarts_subset y hy; exact ⟨by omega, by omega⟩
  squares_subset j hj := by
    rcases Finset.mem_union.mp hj with hj₁ | hj₂
    · have h := Finset.mem_Icc.mp (T₁.squares_subset hj₁)
      exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
    · rcases Finset.mem_image.mp hj₂ with ⟨i, hi, rfl⟩
      have h := Finset.mem_Icc.mp (M.squares_subset hi)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  combStarts_sepFree := by
    rw [isSepFree_iff_forall_lt]
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx₁ | hx₂ <;> rcases Finset.mem_union.mp hy with hy₁ | hy₂
    · exact isSepFree_iff_forall_lt.mp T₁.combStarts_sepFree x hx₁ y hy₁ hxy
    · rcases Finset.mem_image.mp hy₂ with ⟨y', hy', rfl⟩
      have hxn := (T₁.combStarts_subset x hx₁).2
      have hy1 := (M.combStarts_subset y' hy').1
      have hlen := C.length_pos
      intro hmem
      have hlt := C.lt_length_of_mem_cells (mem_setOfComb.mp hmem).2
      omega
    · rcases Finset.mem_image.mp hx₂ with ⟨x', hx', rfl⟩
      have hx1 := (M.combStarts_subset x' hx').1
      have hyn := (T₁.combStarts_subset y hy₁).2
      have hlen := C.length_pos
      omega
    · rcases Finset.mem_image.mp hx₂ with ⟨x', hx', rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨y', hy', rfl⟩
      have hdiff : y' + (n - l) - (x' + (n - l)) = y' - x' := by omega
      rw [hdiff]
      exact isSepFree_iff_forall_lt.mp M.combStarts_sepFree x' hx' y' hy' (by omega)
  squares_disjoint_combs j hj x hx c hc hEq := by
    rcases Finset.mem_union.mp hj with hj₁ | hj₂ <;> rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · exact T₁.squares_disjoint_combs j hj₁ x hx₁ c hc hEq
    · rcases Finset.mem_image.mp hx₂ with ⟨y, hy, rfl⟩
      have hj_le := (Finset.mem_Icc.mp (T₁.squares_subset hj₁)).2
      have hy1 := (M.combStarts_subset y hy).1
      omega
    · rcases Finset.mem_image.mp hj₂ with ⟨i, hi, rfl⟩
      have hi1 := (Finset.mem_Icc.mp (M.squares_subset hi)).1
      have hxn := (T₁.combStarts_subset x hx₁).2
      have hc_lt := C.lt_length_of_mem_cells hc
      omega
    · rcases Finset.mem_image.mp hj₂ with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨y, hy, rfl⟩
      exact M.squares_disjoint_combs i hi y hy c hc (by omega)
  cover := by
    ext z
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨fun hz ↦ ?_, fun ⟨hz1, hzn⟩ ↦ ?_⟩
    · rcases hz with (hz₁ | ⟨i, hi, rfl⟩) | ⟨x, hx₁ | ⟨y, hy, rfl⟩, c, hc, rfl⟩
      · have h := Finset.mem_Icc.mp (T₁.squares_subset hz₁); exact ⟨h.1, by omega⟩
      · have h := Finset.mem_Icc.mp (M.squares_subset hi); exact ⟨by omega, by omega⟩
      · have h := T₁.combStarts_subset x hx₁; have hc_lt := C.lt_length_of_mem_cells hc
        exact ⟨by omega, by omega⟩
      · have h := M.combStarts_subset y hy; have hc_lt := C.lt_length_of_mem_cells hc
        exact ⟨by omega, by omega⟩
    · by_cases hle : z ≤ n - l
      · have hz_cov : z ∈ T₁.squares ∪ T₁.combStarts.biUnion (fun x ↦ C.cells.image (· + x)) := by
          rw [T₁.cover]; exact Finset.mem_Icc.mpr ⟨hz1, hle⟩
        rcases Finset.mem_union.mp hz_cov with hz₁ | hz_mem
        · exact Or.inl (Or.inl hz₁)
        · rcases Finset.mem_biUnion.mp hz_mem with ⟨x, hx₁, hcx⟩
          rcases Finset.mem_image.mp hcx with ⟨c, hc, hEq⟩
          exact Or.inr ⟨x, Or.inl hx₁, c, hc, hEq⟩
      · have hz_cov : z - (n - l) ∈
            M.squares ∪ M.combStarts.biUnion (fun y ↦ C.cells.image (· + y)) := by
          rw [M.cover]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rcases Finset.mem_union.mp hz_cov with hi | hy_mem
        · exact Or.inl (Or.inr ⟨z - (n - l), hi, by omega⟩)
        · rcases Finset.mem_biUnion.mp hy_mem with ⟨y, hy, hcy⟩
          rcases Finset.mem_image.mp hcy with ⟨c, hc, hEq⟩
          exact Or.inr ⟨y + (n - l), Or.inr ⟨y, hy, rfl⟩, c, hc, by omega⟩

@[simp] private lemma combStarts_tilingJoin {C : Comb} {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (T₁ : RestrictedOverlapTiling C (n - l)) (M : RestrictedOverlapTiling C l) :
    (tilingJoin hl hln T₁ M).combStarts = T₁.combStarts ∪ M.combStarts.image (· + (n - l)) := rfl

private lemma tilingSplit_eq_aux {C : Comb} {n l₁ l₂ : ℕ}
    (hl1 : l₁ ∈ Finset.Icc 1 n) (hl2 : l₂ ∈ Finset.Icc 1 n) (hl : l₁ = l₂)
    (T₁ : RestrictedOverlapTiling C (n - l₁))
    (M₁ : {M : RestrictedOverlapTiling C l₁ // IsMetatile M})
    (T₂ : RestrictedOverlapTiling C (n - l₂))
    (M₂ : {M : RestrictedOverlapTiling C l₂ // IsMetatile M})
    (h₁ : ∀ _ : l₁ = l₂, T₁.combStarts = T₂.combStarts)
    (h₂ : ∀ _ : l₁ = l₂, M₁.1.combStarts = M₂.1.combStarts) :
    (⟨⟨l₁, hl1⟩, T₁, M₁⟩ :
        Σ l : Finset.Icc 1 n,
          RestrictedOverlapTiling C (n - l.1) ×
            {M : RestrictedOverlapTiling C l.1 // IsMetatile M}) =
      ⟨⟨l₂, hl2⟩, T₂, M₂⟩ := by
  cases hl
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (RestrictedOverlapTiling.ext_combStarts (h₁ rfl))
    (Subtype.ext (RestrictedOverlapTiling.ext_combStarts (h₂ rfl)))))

private def tilingSplitToFun (C : Comb) {n : ℕ} (hn : 1 ≤ n)
    (T : RestrictedOverlapTiling C n) :
    Σ l : Finset.Icc 1 n,
      RestrictedOverlapTiling C (n - l.1) ×
        {M : RestrictedOverlapTiling C l.1 // IsMetatile M} :=
  let cuts := (Finset.Ico 1 n).filter (HasCut T)
  if hcuts : cuts.Nonempty then
    let c := cuts.max' hcuts
    let hc_mem : c ∈ cuts := Finset.max'_mem cuts hcuts
    have hc_lt : c < n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hc_mem).1).2
    have hc1 : 1 ≤ c := (Finset.mem_Ico.mp (Finset.mem_filter.mp hc_mem).1).1
    have hc_cut := (Finset.mem_filter.mp hc_mem).2
    ⟨⟨n - c, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, tilingPrefix T hc_cut,
      ⟨tilingSuffix T hc_cut,
        isMetatile_tilingSuffix T hc_mem (fun m hm ↦ Finset.le_max' cuts m hm)⟩⟩
  else
    have hM : IsMetatile T := isMetatile_iff.mpr ⟨hn, fun m hm1 hmn hcut ↦
      hcuts ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm1, hmn⟩, hcut⟩⟩⟩
    ⟨⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩, RestrictedOverlapTiling.allSquares C (n - n),
      ⟨T, hM⟩⟩

private lemma tilingSplitToFun_of_nonempty {C : Comb} {n : ℕ} (hn : 1 ≤ n)
    {T : RestrictedOverlapTiling C n}
    (hcuts : ((Finset.Ico 1 n).filter (HasCut T)).Nonempty) :
    let cuts := (Finset.Ico 1 n).filter (HasCut T)
    let c := cuts.max' hcuts
    let hc_mem : c ∈ cuts := Finset.max'_mem cuts hcuts
    have hc_lt : c < n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hc_mem).1).2
    have hc1 : 1 ≤ c := (Finset.mem_Ico.mp (Finset.mem_filter.mp hc_mem).1).1
    have hc_cut := (Finset.mem_filter.mp hc_mem).2
    tilingSplitToFun C hn T =
      ⟨⟨n - c, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, tilingPrefix T hc_cut,
        ⟨tilingSuffix T hc_cut,
          isMetatile_tilingSuffix T hc_mem (fun m hm ↦ Finset.le_max' cuts m hm)⟩⟩ := by
  dsimp only [tilingSplitToFun]; split_ifs; rfl

private lemma tilingSplitToFun_of_empty {C : Comb} {n : ℕ} (hn : 1 ≤ n)
    {T : RestrictedOverlapTiling C n}
    (hcuts : ¬ ((Finset.Ico 1 n).filter (HasCut T)).Nonempty) :
    have hM : IsMetatile T := isMetatile_iff.mpr ⟨hn, fun m hm1 hmn hcut ↦
      hcuts ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm1, hmn⟩, hcut⟩⟩⟩
    tilingSplitToFun C hn T =
      ⟨⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩, RestrictedOverlapTiling.allSquares C (n - n),
        ⟨T, hM⟩⟩ := by
  dsimp only [tilingSplitToFun]; split_ifs; rfl

private lemma tilingSplit_right_inv_aux {C : Comb} {n : ℕ} (hn : 1 ≤ n)
    (l : ℕ) (hl : l ∈ Finset.Icc 1 n) (T₁ : RestrictedOverlapTiling C (n - l))
    (M : RestrictedOverlapTiling C l) (hM : IsMetatile M) :
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hln : l ≤ n := (Finset.mem_Icc.mp hl).2
    tilingSplitToFun C hn (tilingJoin hl1 hln T₁ M) = ⟨⟨l, hl⟩, T₁, ⟨M, hM⟩⟩ := by
  intro hl1 hln
  set T := tilingJoin hl1 hln T₁ M
  by_cases hnl : n - l = 0
  · have hln_eq : l = n := by omega
    have hno_cut : ¬ ((Finset.Ico 1 n).filter (HasCut T)).Nonempty := by
      rintro ⟨m, hm⟩
      rcases Finset.mem_filter.mp hm with ⟨hmIco, hcut⟩
      rcases Finset.mem_Ico.mp hmIco with ⟨hm1, hmn⟩
      have hMcut : HasCut M m := by
        refine hasCut_iff.mpr ⟨hm1, by omega, fun y hy ↦ ?_⟩
        have hyT : y + (n - l) ∈ T.combStarts := by
          simp only [T, combStarts_tilingJoin, Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨y, hy, rfl⟩
        rcases (hasCut_iff.mp hcut).2.2 _ hyT with hle | hge
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      exact (isMetatile_iff.mp hM).2 m hm1 (by omega) hMcut
    rw [tilingSplitToFun_of_empty hn hno_cut]
    refine tilingSplit_eq_aux (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hl hln_eq.symm _ _ _ _
      (fun _ ↦ ?_) (fun _ ↦ ?_)
    · have h0 : T₁.combStarts = ∅ := by
        rw [RestrictedOverlapTiling.eq_allSquares_of_lt_length
          (by rw [hnl]; exact C.length_pos) T₁]
        simp
      simp [h0]
    · ext x
      simp only [T, combStarts_tilingJoin, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun hxM ↦ Or.inr ⟨x, hxM, by omega⟩⟩
      rintro (hx₁ | ⟨y, hyM, rfl⟩)
      · have hsub := T₁.combStarts_subset x hx₁; have := C.length_pos; omega
      · rwa [hnl, add_zero]
  · have hc_pos : 1 ≤ n - l := by omega
    have hc_lt : n - l < n := by omega
    have hcut_c : HasCut T (n - l) := by
      refine hasCut_iff.mpr ⟨hc_pos, hc_lt, fun x hx ↦ ?_⟩
      simp only [T, combStarts_tilingJoin, Finset.mem_union, Finset.mem_image] at hx
      rcases hx with hx₁ | ⟨y, hy, rfl⟩
      · exact Or.inl (T₁.combStarts_subset x hx₁).2
      · have := (M.combStarts_subset y hy).1
        exact Or.inr (by omega)
    have hcuts : ((Finset.Ico 1 n).filter (HasCut T)).Nonempty :=
      ⟨n - l, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hc_pos, hc_lt⟩, hcut_c⟩⟩
    rw [tilingSplitToFun_of_nonempty hn hcuts]
    have hmax_eq : ((Finset.Ico 1 n).filter (HasCut T)).max' hcuts = n - l := by
      refine le_antisymm (Finset.max'_le _ _ _ fun m hm ↦ ?_)
        (Finset.le_max' _ (n - l) (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hc_pos, hc_lt⟩, hcut_c⟩))
      by_contra hlt; push Not at hlt
      rcases Finset.mem_filter.mp hm with ⟨hmIco, hcut_m⟩
      rcases Finset.mem_Ico.mp hmIco with ⟨_, hmn⟩
      have hMcut : HasCut M (m - (n - l)) := by
        refine hasCut_iff.mpr ⟨by omega, by omega, fun y hy ↦ ?_⟩
        have hyT : y + (n - l) ∈ T.combStarts := by
          simp only [T, combStarts_tilingJoin, Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨y, hy, rfl⟩
        rcases (hasCut_iff.mp hcut_m).2.2 _ hyT with hle | hge
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      exact (isMetatile_iff.mp hM).2 (m - (n - l)) (by omega) (by omega) hMcut
    have hsub_eq : n - ((Finset.Ico 1 n).filter (HasCut T)).max' hcuts = l := by
      rw [hmax_eq]; omega
    refine tilingSplit_eq_aux (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hl hsub_eq _ _ _ _
      (fun _ ↦ ?_) (fun _ ↦ ?_)
    · simp only [combStarts_tilingPrefix, hmax_eq]
      ext x
      simp only [T, combStarts_tilingJoin, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun hx₁ ↦ ⟨Or.inl hx₁, by
        have := (T₁.combStarts_subset x hx₁).2; have := C.length_pos; omega⟩⟩
      rintro ⟨hx₁ | ⟨y, hy, rfl⟩, hle⟩
      · exact hx₁
      · have := (M.combStarts_subset y hy).1; omega
    · simp only [combStarts_tilingSuffix, hmax_eq]
      ext y
      simp only [T, combStarts_tilingJoin, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
      refine ⟨?_, fun hyM ↦ ⟨y + (n - l), ⟨Or.inr ⟨y, hyM, rfl⟩, by
        have := (M.combStarts_subset y hyM).1; omega⟩, by omega⟩⟩
      rintro ⟨x, ⟨hx₁ | ⟨z, hz, rfl⟩, hge⟩, rfl⟩
      · have := (T₁.combStarts_subset x hx₁).2; have := C.length_pos; omega
      · rwa [show z + (n - l) - (n - l) = z by omega]

/-- Explicit last-metatile decomposition bijection (`L:rr`) on `RestrictedOverlapTiling C n` for
`1 ≤ n`, splitting a tiling at its rightmost cut into a prefix tiling of `{1, …, n - l}` and a
trailing metatile of length `l` (`1 ≤ l ≤ n`). -/
def tilingSplitLastCutEquiv (C : Comb) {n : ℕ} (hn : 1 ≤ n) :
    RestrictedOverlapTiling C n ≃
      Σ l : Finset.Icc 1 n,
        RestrictedOverlapTiling C (n - l.1) ×
          {M : RestrictedOverlapTiling C l.1 // IsMetatile M} where
  toFun := tilingSplitToFun C hn
  invFun p := tilingJoin (Finset.mem_Icc.mp p.1.2).1 (Finset.mem_Icc.mp p.1.2).2 p.2.1 p.2.2.1
  left_inv T := by
    dsimp only
    by_cases hcuts : ((Finset.Ico 1 n).filter (HasCut T)).Nonempty
    · rw [tilingSplitToFun_of_nonempty hn hcuts]
      dsimp only
      set c := ((Finset.Ico 1 n).filter (HasCut T)).max' hcuts
      have hc_mem : c ∈ (Finset.Ico 1 n).filter (HasCut T) := Finset.max'_mem _ hcuts
      have hc_lt : c < n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hc_mem).1).2
      have hnc : n - (n - c) = c := by omega
      apply RestrictedOverlapTiling.ext_combStarts
      ext x
      simp only [combStarts_tilingJoin, combStarts_tilingPrefix, combStarts_tilingSuffix,
        Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      rw [hnc]
      refine ⟨?_, fun hxT ↦ ?_⟩
      · rintro (⟨hxT, _⟩ | ⟨_, ⟨y, ⟨hyT, hcy⟩, rfl⟩, rfl⟩)
        · exact hxT
        · rwa [show y - c + c = y by omega]
      · by_cases hxc : x ≤ c
        · exact Or.inl ⟨hxT, hxc⟩
        · exact Or.inr ⟨x - c, ⟨x, ⟨hxT, by omega⟩, rfl⟩, by omega⟩
    · rw [tilingSplitToFun_of_empty hn hcuts]
      dsimp only
      apply RestrictedOverlapTiling.ext_combStarts
      simp only [combStarts_tilingJoin, RestrictedOverlapTiling.combStarts_allSquares,
        Finset.empty_union, Nat.sub_self, add_zero, Finset.image_id']
  right_inv p := by
    rcases p with ⟨⟨l, hl⟩, T₁, ⟨M, hM⟩⟩
    exact tilingSplit_right_inv_aux hn l hl T₁ M hM

/-- `tilingSplitLastCutEquiv` preserves the total number of combs (`T.numCombs`). -/
theorem tilingSplitLastCutEquiv_numCombs (C : Comb) {n : ℕ} (hn : 1 ≤ n)
    (T : RestrictedOverlapTiling C n) :
    T.numCombs =
      (tilingSplitLastCutEquiv C hn T).2.1.numCombs +
        (tilingSplitLastCutEquiv C hn T).2.2.1.numCombs := by
  dsimp only [tilingSplitLastCutEquiv, Equiv.coe_fn_mk]
  by_cases hcuts : ((Finset.Ico 1 n).filter (HasCut T)).Nonempty
  · rw [tilingSplitToFun_of_nonempty hn hcuts]
    dsimp only
    set c := ((Finset.Ico 1 n).filter (HasCut T)).max' hcuts
    simp only [RestrictedOverlapTiling.numCombs_def, combStarts_tilingPrefix,
      combStarts_tilingSuffix]
    rw [Finset.card_image_of_injOn (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
      have h₁ := (Finset.mem_filter.mp hx₁).2
      have h₂ := (Finset.mem_filter.mp hx₂).2
      omega)]
    have hdisj : Disjoint (T.combStarts.filter (· ≤ c)) (T.combStarts.filter (c + 1 ≤ ·)) := by
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      have := (Finset.mem_filter.mp hx₁).2
      have := (Finset.mem_filter.mp hx₂).2
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ if hxc : x ≤ c then Or.inl ⟨hx, hxc⟩ else Or.inr ⟨hx, by omega⟩,
      fun h ↦ h.elim And.left And.left⟩
  · rw [tilingSplitToFun_of_empty hn hcuts]
    dsimp only
    simp only [RestrictedOverlapTiling.numCombs_allSquares, zero_add]

/-- The inverse of `tilingSplitLastCutEquiv` preserves total comb count. -/
theorem tilingSplitLastCutEquiv_symm_numCombs (C : Comb) {n : ℕ} (hn : 1 ≤ n)
    (p : Σ l : Finset.Icc 1 n,
      RestrictedOverlapTiling C (n - l.1) × {M : RestrictedOverlapTiling C l.1 // IsMetatile M}) :
    ((tilingSplitLastCutEquiv C hn).symm p).numCombs = p.2.1.numCombs + p.2.2.1.numCombs := by
  have h := tilingSplitLastCutEquiv_numCombs C hn ((tilingSplitLastCutEquiv C hn).symm p)
  rwa [Equiv.apply_symm_apply] at h

/-- Bounded-length Lemma 4.1 (`L:rr`, `e:rrBn`), valid for all combs `C` (even when `Metatile C`
is infinite) and all integers `n : ℤ`. -/
theorem tilingCount_eq_ite_add_sum_metatiles (C : Comb) (n : ℤ) :
    tilingCount C n =
      (if n = 0 then 1 else 0) +
        ∑ l ∈ Finset.Icc 1 n.toNat, ∑ _M ∈ metatilesOfLength C l, tilingCount C (n - l) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have htoNat : n.toNat = 0 := Int.toNat_of_nonpos (le_of_lt hn)
    rw [tilingCount_of_neg hn, htoNat]
    simp [ne_of_lt hn]
  · simp
  · lift n to ℕ using le_of_lt hn
    have hn1 : 1 ≤ n := by omega
    rw [ite_eq_right_iff.mpr (by omega), zero_add, tilingCount_ofNat, card_tilingsOfBoard,
      Fintype.card_congr (tilingSplitLastCutEquiv C hn1), Fintype.card_sigma]
    simp only [Fintype.card_prod]
    rw [Finset.sum_coe_sort (Finset.Icc 1 n) fun l ↦
      Fintype.card (RestrictedOverlapTiling C (n - l)) *
        Fintype.card {M : RestrictedOverlapTiling C l // IsMetatile M}]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := (Finset.mem_Icc.mp hl).2
    have hcast : (n : ℤ) - (l : ℤ) = ((n - l : ℕ) : ℤ) := by omega
    have hcard_M : Fintype.card {M : RestrictedOverlapTiling C l // IsMetatile M} =
        #(metatilesOfLength C l) := by
      rw [metatilesOfLength_def, tilingsOfBoard_def, Fintype.card_subtype]
    rw [hcast, tilingCount_ofNat, card_tilingsOfBoard, hcard_M, Finset.sum_const, smul_eq_mul,
      mul_comm]

private lemma card_numCombs_sub_eq_tilingKCount (C : Comb) {m k a : ℕ} :
    Fintype.card {T : RestrictedOverlapTiling C m // a ≤ k ∧ T.numCombs = k - a} =
      tilingKCount C m ((k : ℤ) - a) := by
  by_cases hak : a ≤ k
  · have hcast : (k : ℤ) - (a : ℤ) = ((k - a : ℕ) : ℤ) := by omega
    rw [hcast, tilingKCount_ofNat, card_tilingsOfBoardWithCombs]
    exact Fintype.card_congr ⟨fun T ↦ ⟨T.1, T.2.2⟩, fun T ↦ ⟨T.1, hak, T.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have hneg : (k : ℤ) - (a : ℤ) < 0 := by omega
    rw [tilingKCount_of_neg_right hneg]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun T ↦ hak T.2.1⟩

private lemma tilingKCount_right_inv_aux {C : Comb} {n k : ℕ}
    (q : Σ l : Finset.Icc 1 n,
      RestrictedOverlapTiling C (n - l.1) × {M : RestrictedOverlapTiling C l.1 // IsMetatile M})
    (l : Finset.Icc 1 n) (M : {M : RestrictedOverlapTiling C l.1 // IsMetatile M})
    (T₁ : RestrictedOverlapTiling C (n - l.1))
    (h₁ : M.1.numCombs ≤ k ∧ T₁.numCombs = k - M.1.numCombs)
    (h₁' : q.2.2.1.numCombs ≤ k ∧ q.2.1.numCombs = k - q.2.2.1.numCombs)
    (hq : q = ⟨l, T₁, M⟩) :
    (⟨q.1, q.2.2, ⟨q.2.1, h₁'⟩⟩ :
        Σ l : Finset.Icc 1 n,
          Σ M : {M : RestrictedOverlapTiling C l.1 // IsMetatile M},
            {T₁ : RestrictedOverlapTiling C (n - l.1) //
              M.1.numCombs ≤ k ∧ T₁.numCombs = k - M.1.numCombs}) =
      ⟨l, M, ⟨T₁, h₁⟩⟩ := by
  rcases q with ⟨l', T₁', M'⟩
  simp only [Sigma.mk.inj_iff] at hq
  rcases hq with ⟨rfl, hp⟩
  cases eq_of_heq hp
  rfl

/-- Bounded-length Lemma 4.1 (`L:rr`, `e:rrBnk`), valid for all combs `C` and all integers
`n, k : ℤ`. -/
theorem tilingKCount_eq_ite_add_sum_metatiles (C : Comb) (n k : ℤ) :
    tilingKCount C n k =
      (if n = 0 ∧ k = 0 then 1 else 0) +
        ∑ l ∈ Finset.Icc 1 n.toNat, ∑ M ∈ metatilesOfLength C l,
          tilingKCount C (n - l) (k - M.numCombs) := by
  by_cases hn_neg : n < 0
  · have htoNat : n.toNat = 0 := Int.toNat_of_nonpos (le_of_lt hn_neg)
    rw [tilingKCount_of_neg_left hn_neg, htoNat]
    simp [ne_of_lt hn_neg]
  · by_cases hn0 : n = 0
    · subst hn0
      simp only [Int.toNat_zero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty,
        add_zero, true_and]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hk0 h).elim)]
        rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
        · exact tilingKCount_of_neg_right hk_neg
        · exact tilingKCount_of_lt hk_pos
    · have hn_pos : 0 < n := by omega
      lift n to ℕ using (by omega : 0 ≤ n)
      have hn1 : 1 ≤ n := by omega
      have hite0 : (if (n : ℤ) = 0 ∧ k = 0 then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr (by omega)
      rw [hite0, zero_add, Int.toNat_natCast]
      by_cases hk_neg : k < 0
      · have h0 :
            (∑ l ∈ Finset.Icc 1 n, ∑ M ∈ metatilesOfLength C l,
                tilingKCount C ((n : ℤ) - l) (k - M.numCombs)) = 0 :=
          Finset.sum_eq_zero fun l _ ↦
            Finset.sum_eq_zero fun M _ ↦ tilingKCount_of_neg_right (by omega)
        rw [tilingKCount_of_neg_right hk_neg, h0]
      · lift k to ℕ using (by omega : 0 ≤ k)
        rw [tilingKCount_ofNat, card_tilingsOfBoardWithCombs]
        let e :
            {T : RestrictedOverlapTiling C n // T.numCombs = k} ≃
              Σ l : Finset.Icc 1 n,
                Σ M : {M : RestrictedOverlapTiling C l.1 // IsMetatile M},
                  {T₁ : RestrictedOverlapTiling C (n - l.1) //
                    M.1.numCombs ≤ k ∧ T₁.numCombs = k - M.1.numCombs} :=
          { toFun := fun ⟨T, hT⟩ ↦
              let p := tilingSplitLastCutEquiv C hn1 T
              have hsum : T.numCombs = p.2.1.numCombs + p.2.2.1.numCombs :=
                tilingSplitLastCutEquiv_numCombs C hn1 T
              ⟨p.1, p.2.2, ⟨p.2.1, by omega, by omega⟩⟩
            invFun := fun ⟨l, M, T₁, _, _⟩ ↦
              ⟨(tilingSplitLastCutEquiv C hn1).symm ⟨l, T₁, M⟩, by
                rw [tilingSplitLastCutEquiv_symm_numCombs]; dsimp only; omega⟩
            left_inv := fun T ↦ Subtype.ext ((tilingSplitLastCutEquiv C hn1).left_inv T.1)
            right_inv := fun ⟨l, M, T₁, hM, hT₁⟩ ↦
              tilingKCount_right_inv_aux _ l M T₁ ⟨hM, hT₁⟩ _
                ((tilingSplitLastCutEquiv C hn1).right_inv ⟨l, T₁, M⟩) }
        rw [Fintype.card_congr e, Fintype.card_sigma]
        rw [Finset.sum_coe_sort (Finset.Icc 1 n) fun l ↦
          Fintype.card (Σ M : {M : RestrictedOverlapTiling C l // IsMetatile M},
            {T₁ : RestrictedOverlapTiling C (n - l) //
              M.1.numCombs ≤ k ∧ T₁.numCombs = k - M.1.numCombs})]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hln : l ≤ n := (Finset.mem_Icc.mp hl).2
        have hcast : (n : ℤ) - (l : ℤ) = ((n - l : ℕ) : ℤ) := by omega
        rw [Fintype.card_sigma]
        have hsum_eq :
            (∑ M : {M : RestrictedOverlapTiling C l // M ∈ metatilesOfLength C l},
                tilingKCount C ((n : ℤ) - l) ((k : ℤ) - M.1.numCombs)) =
              ∑ M ∈ metatilesOfLength C l,
                tilingKCount C ((n : ℤ) - l) ((k : ℤ) - M.numCombs) :=
          Finset.sum_attach (metatilesOfLength C l) fun M ↦
            tilingKCount C ((n : ℤ) - l) ((k : ℤ) - M.numCombs)
        rw [← hsum_eq]
        refine Fintype.sum_equiv
          ⟨fun M ↦ ⟨M.1, mem_metatilesOfLength.mpr M.2⟩,
           fun M ↦ ⟨M.1, mem_metatilesOfLength.mp M.2⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun M ↦ ?_
        dsimp only [Equiv.coe_fn_mk]
        rw [hcast, card_numCombs_sub_eq_tilingKCount]

/-- Equivalence identifying `{M : Metatile C // M.1 ≤ N}` with the bounded sigma type of
metatiles of length `1 ≤ l ≤ N`. -/
def metatileLeEquivSigma (C : Comb) (N : ℕ) :
    {M : Metatile C // M.1 ≤ N} ≃
      Σ l : Finset.Icc 1 N, {T : RestrictedOverlapTiling C l.1 // IsMetatile T} where
  toFun M := ⟨⟨M.1.1, Finset.mem_Icc.mpr ⟨one_le_length_metatile M.1, M.2⟩⟩, M.1.2⟩
  invFun p := ⟨⟨p.1.1, p.2⟩, (Finset.mem_Icc.mp p.1.2).2⟩
  left_inv M := by rcases M with ⟨⟨n, T, hT⟩, hn⟩; rfl
  right_inv p := by rcases p with ⟨⟨l, hl⟩, T, hT⟩; rfl

/-- `Fintype` instance on the bounded metatile subtype `{M : Metatile C // M.1 ≤ N}`. -/
instance instFintypeMetatileLe (C : Comb) (N : ℕ) : Fintype {M : Metatile C // M.1 ≤ N} :=
  Fintype.ofEquiv _ (metatileLeEquivSigma C N).symm

/-- `Metatile`-subtype form of Lemma 4.1 (`e:rrBn`), used for infinite-metatile recurrences. -/
theorem tilingCount_eq_ite_add_sum_metatileSubtype (C : Comb) (n : ℤ) :
    tilingCount C n =
      (if n = 0 then 1 else 0) +
        ∑ M : {M : Metatile C // M.1 ≤ n.toNat}, tilingCount C (n - M.1.1) := by
  rw [tilingCount_eq_ite_add_sum_metatiles]
  congr 1
  rw [Fintype.sum_equiv (metatileLeEquivSigma C n.toNat)
      (fun M : {M : Metatile C // M.1 ≤ n.toNat} ↦ tilingCount C (n - M.1.1))
      (fun p ↦ tilingCount C (n - p.1.1)) (fun _ ↦ rfl),
    Fintype.sum_sigma]
  dsimp only
  rw [Finset.sum_coe_sort (Finset.Icc 1 n.toNat) fun l ↦
    ∑ _T : {T : RestrictedOverlapTiling C l // IsMetatile T}, tilingCount C (n - l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_attach (metatilesOfLength C l)]
  refine Fintype.sum_equiv
    ⟨fun T ↦ ⟨T.1, mem_metatilesOfLength.mp T.2⟩,
     fun T ↦ ⟨T.1, mem_metatilesOfLength.mpr T.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ (fun _ ↦ rfl)

/-- `Metatile`-subtype form of Lemma 4.1 (`e:rrBnk`), used for infinite-metatile recurrences. -/
theorem tilingKCount_eq_ite_add_sum_metatileSubtype (C : Comb) (n k : ℤ) :
    tilingKCount C n k =
      (if n = 0 ∧ k = 0 then 1 else 0) +
        ∑ M : {M : Metatile C // M.1 ≤ n.toNat},
          tilingKCount C (n - M.1.1) (k - M.1.2.1.numCombs) := by
  rw [tilingKCount_eq_ite_add_sum_metatiles]
  congr 1
  rw [Fintype.sum_equiv (metatileLeEquivSigma C n.toNat)
      (fun M : {M : Metatile C // M.1 ≤ n.toNat} ↦
        tilingKCount C (n - M.1.1) (k - M.1.2.1.numCombs))
      (fun p ↦ tilingKCount C (n - p.1.1) (k - p.2.1.numCombs)) (fun _ ↦ rfl),
    Fintype.sum_sigma]
  dsimp only
  rw [Finset.sum_coe_sort (Finset.Icc 1 n.toNat) fun l ↦
    ∑ M : {T : RestrictedOverlapTiling C l // IsMetatile T},
      tilingKCount C (n - l) (k - M.1.numCombs)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_attach (metatilesOfLength C l)]
  refine Fintype.sum_equiv
    ⟨fun T ↦ ⟨T.1, mem_metatilesOfLength.mp T.2⟩,
     fun T ↦ ⟨T.1, mem_metatilesOfLength.mpr T.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ (fun _ ↦ rfl)

/-- Finite-metatile Lemma 4.1 (`L:rr`, `e:rrBn`): when `Metatile C` is finite,
$B_n = \delta_{n,0} + \sum_{i=1}^{N_{\mathrm{m}}} B_{n - l_i}$ for all `n : ℤ`. -/
theorem tilingCount_eq_ite_add_sum_finite_metatiles (C : Comb) [Fintype (Metatile C)] (n : ℤ) :
    tilingCount C n = (if n = 0 then 1 else 0) + ∑ M : Metatile C, tilingCount C (n - M.1) := by
  rw [tilingCount_eq_ite_add_sum_metatileSubtype]
  congr 1
  classical
  have hsub :
      (∑ M : {M : Metatile C // M.1 ≤ n.toNat}, tilingCount C (n - M.1.1)) =
        ∑ M ∈ (Finset.univ : Finset (Metatile C)).filter (fun M ↦ M.1 ≤ n.toNat),
          tilingCount C (n - M.1) := by
    rw [← Finset.sum_attach ((Finset.univ : Finset (Metatile C)).filter (fun M ↦ M.1 ≤ n.toNat))]
    exact Fintype.sum_equiv
      ⟨fun M ↦ ⟨M.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.2⟩⟩,
       fun M ↦ ⟨M.1, (Finset.mem_filter.mp M.2).2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ (fun _ ↦ rfl)
  rw [hsub]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun M _ hnot ↦ ?_
  have hgt : n.toNat < M.1 := by
    by_contra hle
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
  have h1 := one_le_length_metatile M
  exact tilingCount_of_neg (by omega)

/-- Finite-metatile Lemma 4.1 (`L:rr`, `e:rrBnk`): when `Metatile C` is finite,
$B_{n,k} = \delta_{n,0}\delta_{k,0} + \sum_{i=1}^{N_{\mathrm{m}}} B_{n - l_i, k - k_i}$ for
all `n, k : ℤ`. -/
theorem tilingKCount_eq_ite_add_sum_finite_metatiles (C : Comb) [Fintype (Metatile C)]
    (n k : ℤ) :
    tilingKCount C n k =
      (if n = 0 ∧ k = 0 then 1 else 0) +
        ∑ M : Metatile C, tilingKCount C (n - M.1) (k - M.2.1.numCombs) := by
  rw [tilingKCount_eq_ite_add_sum_metatileSubtype]
  congr 1
  classical
  have hsub :
      (∑ M : {M : Metatile C // M.1 ≤ n.toNat},
          tilingKCount C (n - M.1.1) (k - M.1.2.1.numCombs)) =
        ∑ M ∈ (Finset.univ : Finset (Metatile C)).filter (fun M ↦ M.1 ≤ n.toNat),
          tilingKCount C (n - M.1) (k - M.2.1.numCombs) := by
    rw [← Finset.sum_attach ((Finset.univ : Finset (Metatile C)).filter (fun M ↦ M.1 ≤ n.toNat))]
    exact Fintype.sum_equiv
      ⟨fun M ↦ ⟨M.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.2⟩⟩,
       fun M ↦ ⟨M.1, (Finset.mem_filter.mp M.2).2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ (fun _ ↦ rfl)
  rw [hsub]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun M _ hnot ↦ ?_
  have hgt : n.toNat < M.1 := by
    by_contra hle
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
  have h1 := one_le_length_metatile M
  exact tilingKCount_of_neg_left (by omega)

/-- Unconditional generating function product identity combining Lemma 2.3 (`L:gf`) and Lemma 4.1
(`L:rr`) for any nonempty positive `Q` (including infinite-metatile combs such as `Q = {1, 3}`). -/
theorem sepFreeCount_generatingFunction_mul_metatiles {R : Type*} [CommRing R]
    {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) :
    PowerSeries.mk (fun n : ℕ ↦ (sepFreeCount Q n : R)) *
        (1 - PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else
          (#(metatilesOfLength (combOfSet Q hQ hpos) m) : R))) =
      1 + PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else
        ∑ j ∈ Finset.Icc 1 (maxSep Q),
          (#(metatilesOfLength (combOfSet Q hQ hpos) (m + j)) : R)) := by
  have hgf := sepFreeCount_generatingFunction_mul (R := R) hQ hpos (fun _ ↦ 0)
    (fun m ↦ (#(metatilesOfLength (combOfSet Q hQ hpos) m) : R)) fun n ↦ by
    have hz := congrArg (Nat.cast (R := R)) (tilingCount_eq_ite_add_sum_metatiles
      (combOfSet Q hQ hpos) n)
    simpa [Nat.cast_sum] using hz
  simpa [zero_add] using hgf

/-- Unconditional quotient generating function formula combining Lemma 2.3 (`L:gf`) and
Lemma 4.1 (`L:rr`) over any field `K` (including infinite-metatile combs). -/
theorem sepFreeCount_generatingFunction_eq_mul_inv_metatiles {K : Type*} [Field K]
    {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) :
    PowerSeries.mk (fun n : ℕ ↦ (sepFreeCount Q n : K)) =
      (1 + PowerSeries.mk (fun m ↦ if m = 0 then (0 : K) else
        ∑ j ∈ Finset.Icc 1 (maxSep Q),
          (#(metatilesOfLength (combOfSet Q hQ hpos) (m + j)) : K))) *
        (1 - PowerSeries.mk (fun m ↦ if m = 0 then (0 : K) else
          (#(metatilesOfLength (combOfSet Q hQ hpos) m) : K)))⁻¹ := by
  have hgf := sepFreeCount_generatingFunction_eq_mul_inv (K := K) hQ hpos (fun _ ↦ 0)
    (fun m ↦ (#(metatilesOfLength (combOfSet Q hQ hpos) m) : K)) fun n ↦ by
    have hz := congrArg (Nat.cast (R := K)) (tilingCount_eq_ite_add_sum_metatiles
      (combOfSet Q hQ hpos) n)
    simpa [Nat.cast_sum] using hz
  simpa [zero_add] using hgf

end LastMetatileRecurrence

end Papers.arxiv_2210_08167
