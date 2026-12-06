module

/- Source paper attribution (adapted work):
Title: Saturation of multidimensional 0-1 matrices
Authors: Shen-Fu Tsai
Source: arXiv:2208.12682 (v1), https://arxiv.org/abs/2208.12682v1
Copyright: Copyright (c) 2022 Shen-Fu Tsai
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2208_12682.Defs
public import Papers.arxiv_2208_12682.Basics

import Mathlib.Tactic.Push

/-!
# Cross Sections, Slicing Helpers, and Extremal Inequalities

Extremal and structural lemmas (under standard Lean axioms) built on `Defs` and `Basics` for
Shen-Fu Tsai, *Saturation of multidimensional 0-1 matrices* (`arXiv:2208.12682v1`):

* Cross-section dimension, cardinality, hyperplane, `i`-row, and shared cross-section lemmas.
* Coordinate slicing embeddings (`sliceOrderEmb`) and cardinality bounds (`card_filter_fin_lt_le`,
  `card_filter_fin_rev_le`).
* Attainment theorems, fundamental inequalities `ssat ≤ sat ≤ ex`, and all-zero pattern boundary
  results including `not_ssat_le_sat_zeroMatrix`.
-/

namespace Papers.arxiv_2208_12682

public section

open scoped Finset

namespace CrossSection

section Basic

variable {d : ℕ} {n : Fin d → ℕ}

/-- Two cross sections are equal whenever they fix the same coordinate axes to the same values. -/
theorem eq_of_fixedDims_eq {L₁ L₂ : CrossSection n} (hdims : L₁.fixedDims = L₂.fixedDims)
    (hval : ∀ (i : Fin d) (hi₁ : i ∈ L₁.fixedDims) (hi₂ : i ∈ L₂.fixedDims),
      L₁.fixedVal ⟨i, hi₁⟩ = L₂.fixedVal ⟨i, hi₂⟩) :
    L₁ = L₂ := by
  cases L₁ with
  | mk fd₁ fv₁ =>
    cases L₂ with
    | mk fd₂ fv₂ =>
      simp only at hdims hval
      subst hdims
      congr
      funext ⟨i, hi⟩
      exact hval i hi hi

/-- For every cross section `L`, `L.dim + #L.fixedDims = d`. -/
theorem dim_add_card_fixedDims (L : CrossSection n) : L.dim + #L.fixedDims = d := by
  have hle : #L.fixedDims ≤ d := by
    simpa using L.fixedDims.card_le_univ
  rw [dim_def]
  omega

/-- The dimension of a cross section in `d` dimensions is at most `d`. -/
theorem dim_le (L : CrossSection n) : L.dim ≤ d := by
  rw [dim_def]
  exact Nat.sub_le d #L.fixedDims

/-- The number of grid coordinates in a cross section `L` equals the product of grid sizes along
all unfixed axes `L.fixedDimsᶜ`. -/
theorem card_toFinset (L : CrossSection n) :
    #L.toFinset = ∏ i ∈ L.fixedDimsᶜ, n i := by
  let C : Finset (Fin d) := L.fixedDimsᶜ
  let e : {x : ∀ i : Fin d, Fin (n i) // x ∈ L} ≃ ∀ j : C, Fin (n j.1) :=
    { toFun := fun x j ↦ x.1 j.1
      invFun := fun g ↦
        ⟨fun i ↦ if hi : i ∈ L.fixedDims then L.fixedVal ⟨i, hi⟩
          else g ⟨i, Finset.mem_compl.mpr hi⟩,
        fun ⟨i, hi⟩ ↦ by simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        by_cases hi : i ∈ L.fixedDims
        · have hxi : x i = L.fixedVal ⟨i, hi⟩ := hx ⟨i, hi⟩
          simp [hi, hxi]
        · simp [hi]
      right_inv := fun g ↦ by
        funext ⟨j, hj⟩
        have hnj : j ∉ L.fixedDims := Finset.mem_compl.mp hj
        simp [hnj] }
  calc
    #L.toFinset = Fintype.card {x : ∀ i : Fin d, Fin (n i) // x ∈ L} := by
      rw [toFinset_def, ← Fintype.card_subtype]
    _ = Fintype.card (∀ j : C, Fin (n j.1)) := Fintype.card_congr e
    _ = ∏ j : C, n j.1 := by simp
    _ = ∏ i ∈ C, n i := Finset.prod_coe_sort C n

/-- On a uniform `m × ⋯ × m` grid, a cross section `L` contains exactly `m ^ L.dim` grid
coordinates. -/
theorem card_toFinset_unif {d m : ℕ} (L : CrossSection (fun _ : Fin d ↦ m)) :
    #L.toFinset = m ^ L.dim := by
  rw [L.card_toFinset, Finset.prod_const, Finset.card_compl, Fintype.card_fin, L.dim_def]

/-- Every coordinate hyperplane `hyperplane j c` has dimension `d - 1`. -/
@[simp, grind =]
theorem dim_hyperplane (j : Fin d) (c : Fin (n j)) : (hyperplane j c).dim = d - 1 := by
  simp [dim_def, hyperplane_def]

/-- A coordinate hyperplane `hyperplane j c` is orthogonal to a cross section `L` if and only if
`j ∉ L.fixedDims`. -/
theorem isOrthogonal_hyperplane_iff {j : Fin d} {c : Fin (n j)} {L : CrossSection n} :
    (hyperplane j c).IsOrthogonal L ↔ j ∉ L.fixedDims := by
  simp [hyperplane_def]

/-- For `0 < d`, a cross section `H` has dimension `d - 1` if and only if `H = hyperplane j c`
for some axis `j` and coordinate value `c : Fin (n j)`. -/
theorem dim_eq_sub_one_iff_exists_hyperplane {H : CrossSection n} (hd : 0 < d) :
    H.dim = d - 1 ↔ ∃ j c, H = hyperplane j c := by
  constructor
  · intro hdim
    have hsum := H.dim_add_card_fixedDims
    have hcard : #H.fixedDims = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    have hj_mem : j ∈ H.fixedDims := hj ▸ Finset.mem_singleton_self j
    refine ⟨j, H.fixedVal ⟨j, hj_mem⟩, eq_of_fixedDims_eq ?_ ?_⟩
    · rw [hyperplane_def]
      exact hj
    · intro i hi₁ hi₂
      obtain rfl : i = j := Finset.mem_singleton.mp (hj ▸ hi₁)
      simp [hyperplane_def]
  · rintro ⟨j, c, rfl⟩
    exact dim_hyperplane j c

/-- Every `i`-row has dimension `1`. -/
@[simp, grind =]
theorem dim_iRow (i : Fin d) (x₀ : ∀ j : Fin d, Fin (n j)) : (iRow i x₀).dim = 1 := by
  have hd : 0 < d := i.pos
  simp only [dim_def, iRow_def, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  omega

/-- Two grid coordinates `x` and `y` belong to a common `d'`-dimensional cross section (for
`d' ≤ d`) if and only if they differ in at most `d'` coordinates. -/
theorem exists_crossSection_dim_eq_and_mem_iff {d' : ℕ} (hd' : d' ≤ d)
    {x y : ∀ i : Fin d, Fin (n i)} :
    (∃ L : CrossSection n, L.dim = d' ∧ x ∈ L ∧ y ∈ L) ↔
      #(Finset.univ.filter fun i : Fin d ↦ x i ≠ y i) ≤ d' := by
  constructor
  · rintro ⟨L, hdim, hxL, hyL⟩
    have hsum := L.dim_add_card_fixedDims
    have hsub :
        (Finset.univ.filter fun i : Fin d ↦ x i ≠ y i) ⊆ L.fixedDimsᶜ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_compl]
      intro himem
      have hx := CrossSection.mem_iff.mp hxL ⟨i, himem⟩
      have hy := CrossSection.mem_iff.mp hyL ⟨i, himem⟩
      exact hi (hx.trans hy.symm)
    have hcard : #(Finset.univ.filter fun i : Fin d ↦ x i ≠ y i) ≤ #L.fixedDimsᶜ :=
      Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin] at hcard
    omega
  · intro hle
    have hpart :
        #(Finset.univ.filter fun i : Fin d ↦ x i = y i) +
          #(Finset.univ.filter fun i : Fin d ↦ x i ≠ y i) = d := by
      simpa using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin d ↦ x i = y i)
    have hge : d - d' ≤ #(Finset.univ.filter fun i : Fin d ↦ x i = y i) := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
    refine ⟨⟨S, fun i ↦ x i.1⟩, ?_, CrossSection.mem_iff.mpr fun _ ↦ rfl,
      CrossSection.mem_iff.mpr fun i ↦ ?_⟩
    · rw [CrossSection.dim_def, hScard]; omega
    · exact ((Finset.mem_filter.mp (hSsub i.2)).2).symm

end Basic

end CrossSection

namespace ZeroOneMatrix

section Slicing

private def sliceFun {l n : ℕ} (o : Fin l) (z : Fin n) (hlo : (o : ℕ) ≤ (z : ℕ))
    (y : Fin l) : Fin n :=
  if hy : y < o then
    ⟨(y : ℕ), Nat.lt_of_lt_of_le hy (hlo.trans z.isLt.le)⟩
  else if y = o then
    z
  else
    ⟨n - (l - (y : ℕ)), by
      have hylt : (y : ℕ) < l := y.isLt
      have hzlt : (z : ℕ) < n := z.isLt
      omega⟩

/-- Strictly increasing `1`-dimensional coordinate slice `Fin l ↪o Fin n` sending `o` to `z`,
indices below `o` to `0, …, o - 1`, and indices above `o` to `n - (l - y)`. -/
def sliceOrderEmb {l n : ℕ} (o : Fin l) (z : Fin n)
    (hlo : (o : ℕ) ≤ (z : ℕ)) (hhi : (z : ℕ) + (l - (o : ℕ)) ≤ n) : Fin l ↪o Fin n :=
  OrderEmbedding.ofStrictMono (sliceFun o z hlo)
    (by
      intro y₁ y₂ hy
      have hy' : (y₁ : ℕ) < (y₂ : ℕ) := hy
      have hy₁lt : (y₁ : ℕ) < l := y₁.isLt
      have hy₂lt : (y₂ : ℕ) < l := y₂.isLt
      have holt : (o : ℕ) < l := o.isLt
      have hzlt : (z : ℕ) < n := z.isLt
      rw [Fin.lt_def]
      simp only [sliceFun]
      split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega)

/-- Evaluating `sliceOrderEmb o z hlo hhi` at `o` yields `z`. -/
theorem sliceOrderEmb_apply_self {l n : ℕ} (o : Fin l) (z : Fin n)
    (hlo : (o : ℕ) ≤ (z : ℕ)) (hhi : (z : ℕ) + (l - (o : ℕ)) ≤ n) :
    sliceOrderEmb o z hlo hhi o = z := by
  change sliceFun o z hlo o = z
  simp [sliceFun]

/-- Evaluating `sliceOrderEmb o z hlo hhi` below `o` preserves the coordinate index. -/
theorem sliceOrderEmb_apply_lt {l n : ℕ} (o : Fin l) (z : Fin n)
    (hlo : (o : ℕ) ≤ (z : ℕ)) (hhi : (z : ℕ) + (l - (o : ℕ)) ≤ n)
    {y : Fin l} (hy : (y : ℕ) < (o : ℕ)) :
    (sliceOrderEmb o z hlo hhi y : ℕ) = (y : ℕ) := by
  have hy' : y < o := hy
  change (sliceFun o z hlo y : ℕ) = (y : ℕ)
  simp [sliceFun, hy']

/-- Evaluating `sliceOrderEmb o z hlo hhi` above `o` shifts `y` to `n - (l - y)`. -/
theorem sliceOrderEmb_apply_gt {l n : ℕ} (o : Fin l) (z : Fin n)
    (hlo : (o : ℕ) ≤ (z : ℕ)) (hhi : (z : ℕ) + (l - (o : ℕ)) ≤ n)
    {y : Fin l} (hy : (o : ℕ) < (y : ℕ)) :
    (sliceOrderEmb o z hlo hhi y : ℕ) = n - (l - (y : ℕ)) := by
  have hnotlt : ¬ y < o := not_lt_of_gt hy
  have hne : y ≠ o := ne_of_gt hy
  change (sliceFun o z hlo y : ℕ) = n - (l - (y : ℕ))
  simp [sliceFun, hnotlt, hne]

/-- Any subset of `Fin n` whose elements satisfy `(t : ℕ) < b` has cardinality at most `b`. -/
theorem card_filter_fin_lt_le {n b : ℕ} {p : Fin n → Prop} [DecidablePred p]
    (hp : ∀ t : Fin n, p t → (t : ℕ) < b) :
    #(Finset.univ.filter p) ≤ b :=
  (Finset.card_le_card_of_injOn (fun t : Fin n ↦ (t : ℕ))
    (fun t ht ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
      (hp t (Finset.mem_filter.mp ht).2)))
    (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range b)

/-- Any subset of `Fin n` whose elements satisfy `n - 1 - (t : ℕ) < b` has cardinality at most
`b`. -/
theorem card_filter_fin_rev_le {n b : ℕ} {p : Fin n → Prop} [DecidablePred p]
    (hp : ∀ t : Fin n, p t → n - 1 - (t : ℕ) < b) :
    #(Finset.univ.filter p) ≤ b :=
  (Finset.card_le_card_of_injOn (fun t : Fin n ↦ n - 1 - (t : ℕ))
    (fun t ht ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
      (hp t (Finset.mem_filter.mp ht).2)))
    (fun t₁ _ t₂ _ h ↦ by
      dsimp only at h
      have := t₁.isLt
      have := t₂.isLt
      exact Fin.ext (by omega))).trans_eq (Finset.card_range b)

end Slicing

section Extremal

variable {d : ℕ} {l n : Fin d → ℕ}

private lemma bddAbove_image_weight (S : Set (ZeroOneMatrix n)) :
    BddAbove (weight '' S) :=
  ⟨∏ i, n i, by
    rintro _ ⟨M, -, rfl⟩
    exact weight_le_prod M⟩

/-- For every matrix `M` saturating for `P`, `sat n P ≤ weight M`. -/
theorem sat_le_weight_of_isSaturating {M : ZeroOneMatrix n} {P : ZeroOneMatrix l}
    (hM : IsSaturating M P) :
    sat n P ≤ weight M := by
  rw [sat_def]
  exact Nat.sInf_le ⟨M, hM, rfl⟩

/-- For every matrix `M` avoiding `P`, `weight M ≤ ex n P`. -/
theorem weight_le_ex_of_avoids {M : ZeroOneMatrix n} {P : ZeroOneMatrix l} (hM : Avoids M P) :
    weight M ≤ ex n P := by
  rw [ex_def]
  exact le_csSup (bddAbove_image_weight _) ⟨M, hM, rfl⟩

/-- For every matrix `M` saturating for `P`, `weight M ≤ ex n P`. -/
theorem weight_le_ex_of_isSaturating {M : ZeroOneMatrix n} {P : ZeroOneMatrix l}
    (hM : IsSaturating M P) :
    weight M ≤ ex n P :=
  weight_le_ex_of_avoids ((isSaturating_def _ _).mp hM).1

/-- The extremal function `ex n P` defined over avoiding matrices coincides with the supremum of
weights over all `n₁ × ⋯ × n_d` matrices saturating for `P`. -/
theorem ex_eq_sSup_isSaturating (n : Fin d → ℕ) (P : ZeroOneMatrix l) :
    ex n P = sSup (weight '' {M : ZeroOneMatrix n | IsSaturating M P}) := by
  by_cases hne : ∃ M : ZeroOneMatrix n, Avoids M P
  · obtain ⟨M₀, hM₀⟩ := hne
    obtain ⟨N₀, hN₀, -, -⟩ := exists_isSaturating_le_weight_of_avoids hM₀
    apply le_antisymm
    · rw [ex_def]
      refine csSup_le ⟨weight M₀, M₀, hM₀, rfl⟩ fun _ ⟨M, hM, hw⟩ ↦ ?_
      obtain ⟨N, hNsat, -, hMN⟩ := exists_isSaturating_le_weight_of_avoids hM
      exact hw ▸ hMN.trans (le_csSup (bddAbove_image_weight _) ⟨N, hNsat, rfl⟩)
    · refine csSup_le ⟨weight N₀, N₀, hN₀, rfl⟩ fun _ ⟨M, hM, hw⟩ ↦ ?_
      exact hw ▸ weight_le_ex_of_isSaturating hM
  · have hsat_empty : {M : ZeroOneMatrix n | IsSaturating M P} = ∅ := by
      ext M
      exact ⟨fun h ↦ hne ⟨M, ((isSaturating_def _ _).mp h).1⟩, False.elim⟩
    have hav_empty : {M : ZeroOneMatrix n | Avoids M P} = ∅ := by
      ext M
      exact ⟨fun h ↦ hne ⟨M, h⟩, False.elim⟩
    rw [ex_def, hav_empty, hsat_empty]

/-- For every matrix `M` semisaturating for `P`, `ssat n P ≤ weight M`. -/
theorem ssat_le_weight_of_isSemisaturating {M : ZeroOneMatrix n} {P : ZeroOneMatrix l}
    (hM : IsSemisaturating M P) :
    ssat n P ≤ weight M := by
  rw [ssat_def]
  exact Nat.sInf_le ⟨M, hM, rfl⟩

/-- There always exists an `n₁ × ⋯ × n_d` 0-1 matrix semisaturating for `P` of weight equal to
`ssat n P`. -/
theorem exists_isSemisaturating_weight_eq_ssat (n : Fin d → ℕ) (P : ZeroOneMatrix l) :
    ∃ M : ZeroOneMatrix n, IsSemisaturating M P ∧ weight M = ssat n P := by
  have hne : (weight '' {M : ZeroOneMatrix n | IsSemisaturating M P}).Nonempty :=
    ⟨weight (onesMatrix n), onesMatrix n, isSemisaturating_onesMatrix, rfl⟩
  rw [ssat_def]
  obtain ⟨M, hM, hw⟩ := Nat.sInf_mem hne
  exact ⟨M, hM, hw⟩

/-- Lower bound criterion for `ssat n P`: if every matrix semisaturating for `P` has weight at
least `b`, then `b ≤ ssat n P`. -/
theorem le_ssat_of_forall_isSemisaturating {P : ZeroOneMatrix l} {b : ℕ}
    (hb : ∀ M : ZeroOneMatrix n, IsSemisaturating M P → b ≤ weight M) :
    b ≤ ssat n P := by
  obtain ⟨M, hM, hw⟩ := exists_isSemisaturating_weight_eq_ssat n P
  exact hw ▸ hb M hM

/-- Whenever some `n₁ × ⋯ × n_d` matrix avoids `P`, there exists a matrix saturating for `P` of
weight equal to `sat n P`. -/
theorem exists_isSaturating_weight_eq_sat {P : ZeroOneMatrix l}
    (h : ∃ M : ZeroOneMatrix n, Avoids M P) :
    ∃ M : ZeroOneMatrix n, IsSaturating M P ∧ weight M = sat n P := by
  obtain ⟨M₀, hM₀⟩ := h
  obtain ⟨N₀, hN₀, -, -⟩ := exists_isSaturating_le_weight_of_avoids hM₀
  rw [sat_def]
  obtain ⟨M, hM, hw⟩ :=
    Nat.sInf_mem (s := weight '' {M : ZeroOneMatrix n | IsSaturating M P}) ⟨weight N₀, N₀, hN₀, rfl⟩
  exact ⟨M, hM, hw⟩

/-- For every nonzero pattern `P`, there exists an `n₁ × ⋯ × n_d` matrix saturating for `P` of
weight equal to `sat n P`. -/
theorem exists_isSaturating_weight_eq_sat_of_isNonzero {P : ZeroOneMatrix l} (hP : IsNonzero P) :
    ∃ M : ZeroOneMatrix n, IsSaturating M P ∧ weight M = sat n P :=
  exists_isSaturating_weight_eq_sat ⟨zeroMatrix n, avoids_zeroMatrix_of_isNonzero hP⟩

/-- Whenever some `n₁ × ⋯ × n_d` matrix avoids `P`, there exists a matrix saturating for `P` of
weight equal to `ex n P`. -/
theorem exists_isSaturating_weight_eq_ex {P : ZeroOneMatrix l}
    (h : ∃ M : ZeroOneMatrix n, Avoids M P) :
    ∃ M : ZeroOneMatrix n, IsSaturating M P ∧ weight M = ex n P := by
  obtain ⟨M₀, hM₀⟩ := h
  obtain ⟨N₀, hN₀, -, -⟩ := exists_isSaturating_le_weight_of_avoids hM₀
  rw [ex_eq_sSup_isSaturating]
  obtain ⟨M, hM, hw⟩ :=
    Nat.sSup_mem (s := weight '' {M : ZeroOneMatrix n | IsSaturating M P})
      ⟨weight N₀, N₀, hN₀, rfl⟩ (bddAbove_image_weight _)
  exact ⟨M, hM, hw⟩

/-- For every nonzero pattern `P`, there exists an `n₁ × ⋯ × n_d` matrix saturating for `P` of
weight equal to `ex n P`. -/
theorem exists_isSaturating_weight_eq_ex_of_isNonzero {P : ZeroOneMatrix l} (hP : IsNonzero P) :
    ∃ M : ZeroOneMatrix n, IsSaturating M P ∧ weight M = ex n P :=
  exists_isSaturating_weight_eq_ex ⟨zeroMatrix n, avoids_zeroMatrix_of_isNonzero hP⟩

/-- Lower bound criterion for `sat n P`: when an avoiding matrix exists and every saturating matrix
has weight at least `b`, `b ≤ sat n P`. -/
theorem le_sat_of_forall_isSaturating {P : ZeroOneMatrix l}
    (hne : ∃ M : ZeroOneMatrix n, Avoids M P) {b : ℕ}
    (hb : ∀ M : ZeroOneMatrix n, IsSaturating M P → b ≤ weight M) :
    b ≤ sat n P := by
  obtain ⟨M, hM, hw⟩ := exists_isSaturating_weight_eq_sat hne
  exact hw ▸ hb M hM

/-- Upper bound criterion for `ex n P`: if every saturating matrix has weight at most `b`, then
`ex n P ≤ b`. -/
theorem ex_le_of_forall_isSaturating {P : ZeroOneMatrix l} {b : ℕ}
    (hb : ∀ M : ZeroOneMatrix n, IsSaturating M P → weight M ≤ b) :
    ex n P ≤ b := by
  by_cases hne : ∃ M : ZeroOneMatrix n, Avoids M P
  · obtain ⟨M, hM, hw⟩ := exists_isSaturating_weight_eq_ex hne
    exact hw ▸ hb M hM
  · have hav_empty : {M : ZeroOneMatrix n | Avoids M P} = ∅ := by
      ext M
      exact ⟨fun h ↦ hne ⟨M, h⟩, False.elim⟩
    rw [ex_def, hav_empty]
    simp

/-- Whenever an `n₁ × ⋯ × n_d` matrix avoiding `P` exists, `ssat n P ≤ sat n P`. -/
theorem ssat_le_sat {P : ZeroOneMatrix l} (h : ∃ M : ZeroOneMatrix n, Avoids M P) :
    ssat n P ≤ sat n P := by
  obtain ⟨M, hM, hw⟩ := exists_isSaturating_weight_eq_sat h
  exact hw ▸ ssat_le_weight_of_isSemisaturating hM.isSemisaturating

/-- For every nonzero pattern `P`, `ssat n P ≤ sat n P`. -/
theorem ssat_le_sat_of_isNonzero {P : ZeroOneMatrix l} (hP : IsNonzero P) :
    ssat n P ≤ sat n P :=
  ssat_le_sat ⟨zeroMatrix n, avoids_zeroMatrix_of_isNonzero hP⟩

/-- For every grid shape `n` and pattern `P`, `sat n P ≤ ex n P`. -/
theorem sat_le_ex {P : ZeroOneMatrix l} :
    sat n P ≤ ex n P := by
  by_cases h : ∃ M : ZeroOneMatrix n, Avoids M P
  · obtain ⟨M, hM, -⟩ := exists_isSaturating_weight_eq_sat h
    exact (sat_le_weight_of_isSaturating hM).trans (weight_le_ex_of_isSaturating hM)
  · have hsat_empty : {M : ZeroOneMatrix n | IsSaturating M P} = ∅ := by
      ext M
      exact ⟨fun hM ↦ h ⟨M, ((isSaturating_def _ _).mp hM).1⟩, False.elim⟩
    rw [sat_def, hsat_empty, Set.image_empty, Nat.sInf_empty]
    exact Nat.zero_le _

/-- For every nonzero pattern `P`, `sat n P ≤ ex n P`. -/
theorem sat_le_ex_of_isNonzero {P : ZeroOneMatrix l} (hP : IsNonzero P) :
    sat n P ≤ ex n P := by
  obtain ⟨M, hM, -⟩ :=
    exists_isSaturating_weight_eq_sat ⟨zeroMatrix n, avoids_zeroMatrix_of_isNonzero hP⟩
  exact (sat_le_weight_of_isSaturating hM).trans (weight_le_ex_of_isSaturating hM)

/-- When `l i ≤ n i` for every axis `i`, no `n₁ × ⋯ × n_d` 0-1 matrix is saturating for the
all-zero pattern `zeroMatrix l`, because every `n₁ × ⋯ × n_d` matrix already contains
`zeroMatrix l`. -/
theorem not_exists_isSaturating_zeroMatrix (h : ∀ i, l i ≤ n i) :
    ¬ ∃ M : ZeroOneMatrix n, IsSaturating M (zeroMatrix l) := by
  rintro ⟨M, hM⟩
  exact ((isSaturating_def _ _).mp hM).1 (contains_zeroMatrix_of_le h)

/-- A 0-1 matrix `M` is semisaturating for the all-zero pattern `zeroMatrix l` if and only if
`M = onesMatrix n`, since `zeroMatrix l` is trivially copied at every grid embedding before any
flip and hence no `0`-entry can introduce a new copy. -/
theorem isSemisaturating_zeroMatrix_iff {M : ZeroOneMatrix n} :
    IsSemisaturating M (zeroMatrix l) ↔ M = onesMatrix n := by
  constructor
  · intro hM
    rw [isSemisaturating_def] at hM
    funext z
    cases hMz : M z
    · obtain ⟨φ, hnew⟩ := hM z hMz
      exact False.elim
        (((introducesNewCopy_def _ _ _ _).mp hnew).2 (isCopy_iff.mpr fun y hy ↦ by simp at hy))
    · simp
  · rintro rfl
    exact isSemisaturating_onesMatrix

/-- The semisaturation number of the all-zero pattern `zeroMatrix l` in grid `n` equals the full
grid volume `∏ i, n i`. -/
theorem ssat_zeroMatrix_eq_prod (n : Fin d → ℕ) (l : Fin d → ℕ) :
    ssat n (zeroMatrix l) = ∏ i, n i := by
  obtain ⟨M, hM, hw⟩ := exists_isSemisaturating_weight_eq_ssat n (zeroMatrix l)
  rw [← hw, isSemisaturating_zeroMatrix_iff.mp hM, weight_onesMatrix]

/-- When `l i ≤ n i` for every axis `i`, the saturation number of the all-zero pattern
`zeroMatrix l` is `0` (as the `Nat.sInf` of the empty set). -/
theorem sat_zeroMatrix_eq_zero (h : ∀ i, l i ≤ n i) :
    sat n (zeroMatrix l) = 0 := by
  have hsat_empty : {M : ZeroOneMatrix n | IsSaturating M (zeroMatrix l)} = ∅ := by
    ext M
    refine ⟨fun hM ↦ not_exists_isSaturating_zeroMatrix h ⟨M, hM⟩, False.elim⟩
  rw [sat_def, hsat_empty, Set.image_empty, Nat.sInf_empty]

/-- When `l i ≤ n i` for every axis `i`, the extremal number of the all-zero pattern
`zeroMatrix l` is `0` (as the `Nat.sSup` of the empty set). -/
theorem ex_zeroMatrix_eq_zero (h : ∀ i, l i ≤ n i) :
    ex n (zeroMatrix l) = 0 := by
  have hav_empty : {M : ZeroOneMatrix n | Avoids M (zeroMatrix l)} = ∅ := by
    ext M
    refine ⟨fun hM ↦ hM (contains_zeroMatrix_of_le h), False.elim⟩
  rw [ex_def, hav_empty, Set.image_empty]
  simp

/-- Counterexample to the Section 1 inequality `ssat(n₁, …, n_d; P) ≤ sat(n₁, …, n_d; P)` for
the all-zero pattern `P = zeroMatrix l`: whenever `0 < ∏ i, n i` and `∀ i, l i ≤ n i`,
`ssat n (zeroMatrix l) = ∏ i, n i > 0 = sat n (zeroMatrix l)`. -/
theorem not_ssat_le_sat_zeroMatrix (hpos : 0 < ∏ i, n i) (h : ∀ i, l i ≤ n i) :
    ¬ (ssat n (zeroMatrix l) ≤ sat n (zeroMatrix l)) := by
  rw [ssat_zeroMatrix_eq_prod, sat_zeroMatrix_eq_zero h]
  omega

end Extremal

end ZeroOneMatrix

end

end Papers.arxiv_2208_12682
