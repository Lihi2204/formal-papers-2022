module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Tamás Király, Tamás Schwarcz, Yutaro Yamaguchi, and Yu Yokoi,
"Hypergraph characterization of split matroids", arXiv:2202.04371,
https://arxiv.org/abs/2202.04371 (DOI: 10.1016/j.jcta.2022.105697).
Original paper copyright (c) 2022–2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04371.ElementarySplit
public import Papers.arxiv_2202_04371.MinorsAndWheels

import PaperLib.Combinatorics.Matroid.Simplification
import PaperLib.Combinatorics.StructuralDecomposition.GraphicSum
import Mathlib.Tactic.FinCases

/-!
# Parallel Extensions and Rank/Corank-2 Binary Split Matroids

This module formalizes Families (a) and (b) from the classification of connected binary split
matroids on at least two elements in Section 5.2 of Bérczi, Király, Schwarcz, Yamaguchi, and Yokoi,
*"Hypergraph characterization of split matroids"* (`arXiv:2202.04371`):

1. **Parallel extensions of $U_{r-1, r}$ (`parallelExtUnif`)**: for `r ≥ 2` and `k : ℕ`, the
   rank-`(r - 1)` matroid `((unif 1 (k + 1)).sum (unif (r - 1) (r - 1))).truncation (r - 1)` on
   `r + k` elements obtained by adding `k` parallel copies to one element of $U_{r-1, r}$ (realized
   on the nose as `(unif (r - 1) r).comap` and containing $U_{1, n}$ and $U_{n-1, n}$ as special
   cases).
2. **Parallel classes and rank/corank-`2` connected binary matroids (`parallelClasses`)**:
   rank-`1` flats of `M`, equivalence between connected binary rank-`2` matroids and loopless
   rank-`2` matroids with exactly three parallel classes, their truncated three-sum uniform
   structure, and dual corank-`2` characterization.

## Main declarations

- **Family (a)**: `parallelExtUnif`, `parallelExtUnif_def`,
  `parallelExtUnif_ground`, `instFiniteParallelExtUnif`, `parallelExtUnif_ncard_ground`,
  `parallelExtUnif_indep_iff`, `parallelExtUnif_rank`, `parallelExtUnif_dual_rank`,
  `parallelExtUnif_eq_comap_unif`, `parallelExtUnif_restrict_isIso_unif`,
  `isElementarySplit_parallelExtUnif`, `isBinary_parallelExtUnif`, `connected_parallelExtUnif`,
  `unif_one_isIso_parallelExtUnif`, `unif_sub_one_isIso_parallelExtUnif`.
- **Family (b)**: `parallelClasses`, `parallelClasses_def`,
  `mem_parallelClasses_iff`, `iso_parallelClasses_ncard_eq`, `isIso_parallelClasses_ncard_eq`,
  `isPaving_of_loopless_rank_le_two`,
  `connected_of_loopless_rank_eq_two_parallelClasses_three`,
  `isBinary_of_loopless_rank_eq_two_parallelClasses_three`,
  `exists_truncation_sum_iso_of_loopless_rank_eq_two_parallelClasses_three`,
  `connected_isBinary_rank_eq_two_iff`, `connected_isBinary_dual_rank_eq_two_iff`.

## Source correspondence

In `split.tex`:  (`parallelClasses`),
 (`parallelExtUnif` and its properties), and
(`connected_isBinary_rank_eq_two_iff`, `connected_isBinary_dual_rank_eq_two_iff`,
`exists_truncation_sum_iso_of_loopless_rank_eq_two_parallelClasses_three`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04371

open Set Function Submodule Matroid

/-! ### 1. Parallel Extensions of $U_{r-1, r}$ (`parallelExtUnif`) -/

section ParallelExtUnif

/-- The matroid `(U_{1, k + 1} ⊕ U_{r - 1, r - 1})_{r - 1}` on `Fin (k + 1) ⊕ Fin (r - 1)`,
representing the matroid obtained by adding `k` parallel copies to one element of $U_{r-1, r}$
for `r ≥ 2`. -/
def parallelExtUnif (r k : ℕ) : Matroid (Fin (k + 1) ⊕ Fin (r - 1)) :=
  ((unif 1 (k + 1)).sum (unif (r - 1) (r - 1))).truncation (r - 1)

/-- Unfolded definition of `parallelExtUnif`. -/
lemma parallelExtUnif_def (r k : ℕ) :
    parallelExtUnif r k =
      ((unif 1 (k + 1)).sum (unif (r - 1) (r - 1))).truncation (r - 1) := rfl

/-- The ground set of `parallelExtUnif r k` is `Set.univ`. -/
@[simp, grind =]
lemma parallelExtUnif_ground (r k : ℕ) : (parallelExtUnif r k).E = univ := by
  ext x; cases x <;> simp [parallelExtUnif_def]

/-- Every `parallelExtUnif r k` is a finite matroid. -/
instance instFiniteParallelExtUnif (r k : ℕ) : (parallelExtUnif r k).Finite :=
  ⟨Set.toFinite _⟩

/-- For `2 ≤ r`, the ground set of `parallelExtUnif r k` has cardinality `r + k`. -/
theorem parallelExtUnif_ncard_ground {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (parallelExtUnif r k).E.ncard = r + k := by
  rw [parallelExtUnif_ground, ncard_univ, Nat.card_sum, Nat.card_fin, Nat.card_fin]
  omega

/-- Independence characterization of `parallelExtUnif r k`: a subset `I` is independent if and only
if `I.encard ≤ r - 1` and `(Sum.inl ⁻¹' I).encard ≤ 1`. -/
theorem parallelExtUnif_indep_iff (r k : ℕ) {I : Set (Fin (k + 1) ⊕ Fin (r - 1))} :
    (parallelExtUnif r k).Indep I ↔
      I.encard ≤ (r - 1 : ℕ) ∧ (Sum.inl ⁻¹' I).encard ≤ 1 := by
  rw [parallelExtUnif_def, truncation_indep_iff, sum_indep_iff, unif_indep_iff, unif_indep_iff,
    Nat.cast_one]
  have hr_right : (Sum.inr ⁻¹' I).encard ≤ ((r - 1 : ℕ) : ℕ∞) := by
    refine (encard_mono (subset_univ _)).trans ?_
    simp
  tauto

/-- Finite-cardinality independence characterization of `parallelExtUnif r k`. -/
private lemma parallelExtUnif_indep_ncard_iff (r k : ℕ) {I : Set (Fin (k + 1) ⊕ Fin (r - 1))} :
    (parallelExtUnif r k).Indep I ↔ I.ncard ≤ r - 1 ∧ (Sum.inl ⁻¹' I).ncard ≤ 1 := by
  rw [parallelExtUnif_indep_iff, ← (Set.toFinite I).cast_ncard_eq,
    ← (Set.toFinite (Sum.inl ⁻¹' I)).cast_ncard_eq]
  norm_cast

/-- The rank of `parallelExtUnif r k` equals `r - 1`. -/
theorem parallelExtUnif_rank (r k : ℕ) :
    (parallelExtUnif r k).rank = r - 1 := by
  have hind : (parallelExtUnif r k).Indep (range Sum.inr) := by
    rw [parallelExtUnif_indep_ncard_iff,
      show Sum.inl ⁻¹' (range (Sum.inr : Fin (r - 1) → Fin (k + 1) ⊕ Fin (r - 1))) = ∅ by
        ext x; simp,
      ncard_empty, ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
    exact ⟨le_rfl, Nat.zero_le 1⟩
  refine le_antisymm ?_ ?_
  · rw [parallelExtUnif_def, truncation_rank_eq]
    exact min_le_right _ _
  · have hle := (parallelExtUnif r k).rk_le_rank (range Sum.inr)
    rwa [hind.rk_eq_ncard, ncard_range_of_injective Sum.inr_injective, Nat.card_fin] at hle

/-- For `2 ≤ r`, the corank `(parallelExtUnif r k)✶.rank` equals `k + 1`. -/
theorem parallelExtUnif_dual_rank {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (parallelExtUnif r k)✶.rank = k + 1 := by
  have hsum := (parallelExtUnif r k).rank_add_dual_rank
  rw [parallelExtUnif_rank r k, parallelExtUnif_ncard_ground hr k] at hsum
  omega

/-- For `2 ≤ r`, `parallelExtUnif r k` is equal on the nose to `(unif (r - 1) r).comap π`, where
`π` maps all `k + 1` elements of `Fin (k + 1)` to `0 : Fin r` and `Fin (r - 1)` bijectively onto
`Fin r \ {0}`. -/
theorem parallelExtUnif_eq_comap_unif {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    parallelExtUnif r k =
      (unif (r - 1) r).comap
        (Sum.elim (fun _ ↦ ⟨0, by omega⟩) (fun j ↦ ⟨j.1 + 1, by omega⟩)) := by
  set π : Fin (k + 1) ⊕ Fin (r - 1) → Fin r :=
    Sum.elim (fun _ ↦ ⟨0, by omega⟩) (fun j ↦ ⟨j.1 + 1, by omega⟩)
  refine ext_indep (by simp) fun I _ ↦ ?_
  rw [parallelExtUnif_indep_iff, comap_indep_iff, unif_indep_iff]
  have hinj_iff : InjOn π I ↔ (Sum.inl ⁻¹' I).encard ≤ 1 := by
    rw [encard_le_one_iff_subsingleton]
    refine ⟨fun hinj a ha b hb ↦ ?_, fun hsub x hx y hy hxy ↦ ?_⟩
    · have hEq : Sum.inl a = (Sum.inl b : Fin (k + 1) ⊕ Fin (r - 1)) := hinj ha hb rfl
      exact Sum.inl.inj hEq
    · rcases x with a | j <;> rcases y with b | j'
      · exact congrArg Sum.inl (hsub hx hy)
      · exfalso; simp [π] at hxy
      · exfalso; simp [π] at hxy
      · simp only [π, Sum.elim_inr, Fin.mk.injEq] at hxy
        exact congrArg Sum.inr (Fin.ext (by omega))
  refine ⟨fun ⟨hcard, hl⟩ ↦ ?_, fun ⟨hcard, hinj⟩ ↦ ?_⟩
  · have hinj : InjOn π I := hinj_iff.mpr hl
    exact ⟨(hinj.encard_image).trans_le hcard, hinj⟩
  · exact ⟨hinj.encard_image.symm.trans_le hcard, hinj_iff.mp hinj⟩

/-- Restricting `parallelExtUnif r k` (`2 ≤ r`) to `{Sum.inl 0} ∪ range Sum.inr` yields a matroid
isomorphic to `unif (r - 1) r`, while every `Sum.inl i` is a nonloop parallel to `Sum.inl 0`. -/
theorem parallelExtUnif_restrict_isIso_unif {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (((parallelExtUnif r k) ↾ insert (Sum.inl 0) (range Sum.inr)).IsIso (unif (r - 1) r)) ∧
      ∀ i : Fin (k + 1),
        (parallelExtUnif r k).IsNonloop (Sum.inl i) ∧
        (parallelExtUnif r k).rk {Sum.inl 0, Sum.inl i} = 1 := by
  set S₀ : Set (Fin (k + 1) ⊕ Fin (r - 1)) := insert (Sum.inl 0) (range Sum.inr)
  have h0_not : (Sum.inl 0 : Fin (k + 1) ⊕ Fin (r - 1)) ∉ range Sum.inr := by simp
  have hS₀_card : S₀.ncard = r := by
    rw [ncard_insert_of_notMem h0_not (Set.toFinite _),
      ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
    omega
  have hrest_eq : (parallelExtUnif r k) ↾ S₀ = unifOn S₀ (r - 1) := by
    refine ext_indep rfl fun I hIS₀ ↦ ?_
    rw [restrict_ground_eq] at hIS₀
    rw [restrict_indep_iff, parallelExtUnif_indep_iff, unifOn_indep_iff,
      and_iff_left hIS₀, and_iff_right hIS₀]
    refine and_iff_left ?_
    rw [encard_le_one_iff_subsingleton]
    intro a ha b hb
    rcases hIS₀ ha with h0 | ⟨j, hj⟩
    · rcases hIS₀ hb with h0' | ⟨j', hj'⟩
      · exact (Sum.inl.inj h0).trans (Sum.inl.inj h0').symm
      · cases hj'
    · cases hj
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [hrest_eq]
    have hIso : (unifOn S₀ (r - 1)).IsIso
        (unif (unifOn S₀ (r - 1)).rank (unifOn S₀ (r - 1)).E.ncard) :=
      (isUniform_unifOn S₀ (r - 1)).isIso_unif
    rw [unifOn_ground, hS₀_card, show (unifOn S₀ (r - 1)).rank = r - 1 by
      rw [← rk_ground, unifOn_ground, ← ENat.natCast_inj,
        cast_rk_eq ((unifOn S₀ (r - 1)).isRkFinite_set S₀), unifOn_eRk_eq, inter_self,
        ← (Set.toFinite S₀).cast_ncard_eq, hS₀_card]
      exact min_eq_right (Nat.cast_le.mpr (by omega))] at hIso
    exact hIso
  · have hnl : ∀ j : Fin (k + 1), (parallelExtUnif r k).IsNonloop (Sum.inl j) := fun j ↦ by
      rw [← indep_singleton, parallelExtUnif_indep_ncard_iff, ncard_singleton]
      refine ⟨by omega, ?_⟩
      have hpre : Sum.inl ⁻¹' ({Sum.inl j} : Set (Fin (k + 1) ⊕ Fin (r - 1))) = {j} := by
        ext x; simp
      rw [hpre, ncard_singleton]
    refine ⟨hnl i, le_antisymm ?_ ?_⟩
    · obtain ⟨I, hI⟩ := (parallelExtUnif r k).exists_isBasis {Sum.inl 0, Sum.inl i}
      rw [hI.rk_eq_ncard]
      have hsub : I ⊆ {Sum.inl 0, Sum.inl i} := hI.subset
      have hl := ((parallelExtUnif_indep_ncard_iff r k).mp hI.indep).2
      have hIeq : I = Sum.inl '' (Sum.inl ⁻¹' I) := by
        ext x; refine ⟨fun hx ↦ ?_, fun ⟨a, ha, hax⟩ ↦ hax ▸ ha⟩
        rcases hsub hx with rfl | rfl <;> exact ⟨_, hx, rfl⟩
      rw [hIeq, ncard_image_of_injective _ Sum.inl_injective]
      exact hl
    · calc
        1 = (parallelExtUnif r k).rk {Sum.inl 0} := by
          rw [(hnl 0).indep.rk_eq_ncard, ncard_singleton]
        _ ≤ (parallelExtUnif r k).rk {Sum.inl 0, Sum.inl i} :=
          (parallelExtUnif r k).rk_mono
            (singleton_subset_iff.mpr (mem_insert (Sum.inl 0) {Sum.inl i}))

/-- Every `parallelExtUnif r k` is an elementary split matroid. -/
theorem isElementarySplit_parallelExtUnif (r k : ℕ) :
    IsElementarySplit (parallelExtUnif r k) := by
  have hS : (parallelExtUnif r k).E.Finite := Set.toFinite _
  let H : Fin 1 → Set (Fin (k + 1) ⊕ Fin (r - 1)) := fun _ ↦ range Sum.inl
  let rH : Fin 1 → ℕ := fun _ ↦ 1
  have h1 : HypergraphSplitH1 (parallelExtUnif r k).E H (r - 1) rH := by
    refine ⟨fun _ ↦ by rw [parallelExtUnif_ground]; exact subset_univ _, ?_,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    rw [parallelExtUnif_ground, ncard_univ, Nat.card_sum, Nat.card_fin, Nat.card_fin]
    omega
  refine ⟨⟨hS⟩, 1, H, r - 1, rH, h1, ext_indep rfl fun I _ ↦ ?_⟩
  rw [parallelExtUnif_indep_ncard_iff, elementarySplitOfHypergraph_indep_iff,
    parallelExtUnif_ground, and_iff_right (subset_univ I)]
  have hinter : I ∩ range Sum.inl = Sum.inl '' (Sum.inl ⁻¹' I) := by
    ext x; cases x <;> simp
  exact and_congr_right fun _ ↦ ⟨fun h _ ↦ by
      dsimp only [H, rH]; rwa [hinter, ncard_image_of_injective _ Sum.inl_injective],
    fun h ↦ by
      have h0 := h 0; dsimp only [H, rH] at h0
      rwa [hinter, ncard_image_of_injective _ Sum.inl_injective] at h0⟩

/-- For `2 ≤ n`, the rank-`1` uniform matroid `unif 1 n` is isomorphic to
`parallelExtUnif 2 (n - 2)`. -/
theorem unif_one_isIso_parallelExtUnif {n : ℕ} (hn : 2 ≤ n) :
    (unif 1 n).IsIso (parallelExtUnif 2 (n - 2)) := by
  classical
  let e0 : Fin n ≃ Fin (n - 2 + 1) ⊕ Fin (2 - 1) :=
    Fintype.equivOfCardEq (by simp; omega)
  let f : (unif 1 n).E ≃ (parallelExtUnif 2 (n - 2)).E :=
    (((Equiv.Set.univ (Fin n)).trans e0).trans
      (Equiv.Set.univ (Fin (n - 2 + 1) ⊕ Fin (2 - 1))).symm).trans
      (Equiv.subtypeEquivRight fun _ ↦ by simp)
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  have hcard_eq : (Subtype.val '' (f '' I)).encard = (Subtype.val '' I).encard := by
    rw [Subtype.val_injective.encard_image, f.injective.encard_image,
      Subtype.val_injective.encard_image]
  rw [unif_indep_iff, parallelExtUnif_indep_iff, hcard_eq]
  refine ⟨fun h ↦ ⟨by simpa using h, (Sum.inl_injective.encard_image _).symm.trans_le
    ((encard_mono (image_preimage_subset _ _)).trans (hcard_eq.trans_le h))⟩,
    fun h ↦ by simpa using h.1⟩

/-- For `2 ≤ n`, the corank-`1` uniform matroid `unif (n - 1) n` is isomorphic to
`parallelExtUnif n 0`. -/
theorem unif_sub_one_isIso_parallelExtUnif {n : ℕ} (hn : 2 ≤ n) :
    (unif (n - 1) n).IsIso (parallelExtUnif n 0) := by
  obtain ⟨hIso, _⟩ := parallelExtUnif_restrict_isIso_unif hn 0
  have hS₀ : insert (Sum.inl (0 : Fin 1)) (range (Sum.inr : Fin (n - 1) → Fin 1 ⊕ Fin (n - 1))) =
      univ := by
    ext x; rcases x with a | j
    · fin_cases a; simp
    · exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_insert_of_mem _ ⟨j, rfl⟩⟩
  rw [hS₀, ← parallelExtUnif_ground (r := n) (k := 0), restrict_ground_eq_self] at hIso
  exact hIso.symm

/-- For `2 ≤ r`, `parallelExtUnif r k` is binary (linearly representable over `ZMod 2`). -/
theorem isBinary_parallelExtUnif {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (parallelExtUnif r k).IsBinary := by
  have hcomap : ∀ {α β : Type} {N : Matroid β} (f : α → β),
      N.IsBinary → (N.comap f).IsBinary := by
    intro α β N f hN
    rw [isBinary_iff] at hN ⊢
    obtain ⟨v, hNv⟩ := hN
    refine IsRepresentableOver.of_vectorMatroid (v := v ∘ f) (ext_indep rfl fun I hIsub ↦ ?_)
    rw [comap_ground_eq] at hIsub
    rw [comap_indep_iff]
    have hN_ind : N.Indep (f '' I) ↔ (vectorMatroid (ZMod 2) v N.E).Indep (f '' I) := by
      conv_lhs => rw [hNv]
    rw [hN_ind, vectorMatroid_indep_iff, vectorMatroid_indep_iff, image_subset_iff,
      and_iff_right hIsub, comap_ground_eq, and_iff_right hIsub]
    refine ⟨fun ⟨hli, hfI⟩ ↦
      (linearIndependent_equiv (f := fun y : ↑(f '' I) ↦ v y.1) hfI.bijOn_image.equiv).mpr hli,
      fun hli ↦ ?_⟩
    have hfI : InjOn f I := fun x hx y hy hxy ↦
      Subtype.ext_iff.mp (hli.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (by dsimp; rw [hxy]))
    exact ⟨(linearIndependent_equiv
      (f := fun y : ↑(f '' I) ↦ v y.1) hfI.bijOn_image.equiv).mp hli, hfI⟩
  rw [parallelExtUnif_eq_comap_unif hr k]
  refine hcomap _ ?_
  rw [(unif_sub_one_isIso_parallelExtUnif hr).isBinary_iff]
  classical
  let w : Fin 1 ⊕ Fin (r - 1) → (Fin (r - 1) → ZMod 2) :=
    Sum.elim (fun _ _ ↦ 1) (fun j ↦ Pi.single j 1)
  rw [isBinary_iff]
  refine IsRepresentableOver.of_vectorMatroid (v := w) (ext_indep (by simp) fun I _ ↦ ?_)
  rw [parallelExtUnif_indep_ncard_iff, vectorMatroid_indep_iff, parallelExtUnif_ground,
    and_iff_right (subset_univ I)]
  have hle1 : (Sum.inl ⁻¹' I).ncard ≤ 1 := by
    have := ncard_le_ncard (subset_univ (Sum.inl ⁻¹' I)) (Set.toFinite _)
    rwa [ncard_univ, Nat.card_fin] at this
  rw [and_iff_left hle1]
  refine ⟨fun hcard ↦ Fintype.linearIndependent_iff.mpr fun c hsum x ↦ ?_, fun hli ↦ ?_⟩
  · by_cases h0 : Sum.inl (0 : Fin 1) ∈ I
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (r - 1), Sum.inr j₀ ∉ I := by
        by_contra hall; push Not at hall
        have huniv : I = univ := by
          ext z; rcases z with a | j
          · obtain rfl : a = 0 := Fin.ext (by omega); exact ⟨fun _ ↦ mem_univ _, fun _ ↦ h0⟩
          · exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hall j⟩
        rw [huniv, ncard_univ, Nat.card_sum, Nat.card_fin, Nat.card_fin] at hcard; omega
      have hc0 : c ⟨Sum.inl 0, h0⟩ = 0 := by
        have hval := congr_fun hsum j₀
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
        rw [Finset.sum_eq_single ⟨Sum.inl 0, h0⟩] at hval
        · simpa [w] using hval
        · intro y _ hy
          rcases hy' : y.1 with a | j
          · obtain rfl : a = 0 := Fin.ext (by omega); exact (hy (Subtype.ext hy')).elim
          · have hjj : j ≠ j₀ := fun hEq ↦ hj₀ (hEq ▸ hy' ▸ y.2)
            simp [w, hjj.symm]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      rcases hx : x.1 with a | j
      · obtain rfl : a = 0 := Fin.ext (by omega)
        have hx_eq : x = ⟨Sum.inl 0, h0⟩ := Subtype.ext hx
        rw [hx_eq, hc0]
      · have hval := congr_fun hsum j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
        rw [Finset.sum_eq_single x] at hval
        · simpa [hx, w] using hval
        · intro y _ hyx
          rcases hy' : y.1 with a | j'
          · obtain rfl : a = 0 := Fin.ext (by omega)
            have hy_eq : y = ⟨Sum.inl 0, h0⟩ := Subtype.ext hy'
            simp [hy_eq, hc0]
          · have hjj : j' ≠ j := fun hEq ↦ hyx (Subtype.ext (by rw [hy', hx, hEq]))
            simp [w, hjj.symm]
        · exact fun h ↦ (h (Finset.mem_univ x)).elim
    · rcases hx : x.1 with a | j
      · obtain rfl : a = 0 := Fin.ext (by omega); exact (h0 (hx ▸ x.2)).elim
      · have hval := congr_fun hsum j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
        rw [Finset.sum_eq_single x] at hval
        · simpa [hx, w] using hval
        · intro y _ hyx
          rcases hy' : y.1 with a | j'
          · fin_cases a; exact (h0 (hy' ▸ y.2)).elim
          · have hjj : j' ≠ j := fun hEq ↦ hyx (Subtype.ext (by rw [hy', hx, hEq]))
            simp [w, hjj.symm]
        · exact fun h ↦ (h (Finset.mem_univ x)).elim
  · let _ : Fintype I := Fintype.ofFinite I
    have hle := hli.fintype_card_le_finrank
    rwa [Set.fintypeCard_eq_ncard, Module.finrank_fin_fun] at hle

/-- For `2 ≤ r`, `parallelExtUnif r k` is connected. -/
theorem connected_parallelExtUnif {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (parallelExtUnif r k).Connected := by
  have hrel0 : ∀ x : Fin (k + 1) ⊕ Fin (r - 1),
      (parallelExtUnif r k).CircuitRel (Sum.inl 0) x := by
    intro x
    rcases x with a | j
    · by_cases ha0 : a = 0
      · subst ha0; exact circuitRel_refl (by simp)
      · have hC : (parallelExtUnif r k).IsCircuit {Sum.inl 0, Sum.inl a} := by
          rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, parallelExtUnif_ground,
            and_iff_left (subset_univ _), parallelExtUnif_indep_ncard_iff]
          refine ⟨fun ⟨_, hl⟩ ↦ ?_, fun y hy ↦ ?_⟩
          · rw [show Sum.inl ⁻¹' ({Sum.inl 0, Sum.inl a} :
                Set (Fin (k + 1) ⊕ Fin (r - 1))) = {0, a} by ext; simp,
              ncard_pair (Ne.symm ha0)] at hl; omega
          · rw [parallelExtUnif_indep_ncard_iff]
            have hdiff1 : (({Sum.inl 0, Sum.inl a} :
                Set (Fin (k + 1) ⊕ Fin (r - 1))) \ {y}).ncard = 1 := by
              have := ncard_sdiff_singleton_add_one hy (Set.toFinite _)
              rw [ncard_pair (fun h ↦ ha0 (Sum.inl.inj h).symm)] at this; omega
            have hle := ncard_le_ncard (image_preimage_subset Sum.inl _)
              (Set.toFinite (({Sum.inl 0, Sum.inl a} : Set (Fin (k + 1) ⊕ Fin (r - 1))) \ {y}))
            rw [ncard_image_of_injective _ Sum.inl_injective] at hle; omega
        exact hC.circuitRel (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _))
    · set C : Set (Fin (k + 1) ⊕ Fin (r - 1)) := insert (Sum.inl 0) (range Sum.inr)
      have hCcard : C.ncard = r := by
        rw [ncard_insert_of_notMem (by simp) (Set.toFinite _),
          ncard_range_of_injective Sum.inr_injective, Nat.card_fin]; omega
      have hC : (parallelExtUnif r k).IsCircuit C := by
        rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, parallelExtUnif_ground,
          and_iff_left (subset_univ _), parallelExtUnif_indep_ncard_iff]
        refine ⟨fun ⟨hc, _⟩ ↦ by omega, fun y hy ↦ ?_⟩
        rw [parallelExtUnif_indep_ncard_iff]
        have hdiff : (C \ {y}).ncard = r - 1 := by
          have := ncard_sdiff_singleton_add_one hy (Set.toFinite _); omega
        have hpre_sub : Sum.inl ⁻¹' (C \ {y}) ⊆ {0} := by
          rintro a ⟨hEq | ⟨_, hEq⟩, _⟩
          · exact mem_singleton_iff.mpr (Sum.inl.inj hEq)
          · cases hEq
        exact ⟨hdiff.le,
          (ncard_le_ncard hpre_sub (finite_singleton 0)).trans_eq (ncard_singleton 0)⟩
      exact hC.circuitRel (mem_insert _ _) (mem_insert_of_mem _ ⟨j, rfl⟩)
  exact connected_of_forall_circuitRel fun x _ y _ ↦ (hrel0 x).symm.trans (hrel0 y)

end ParallelExtUnif

/-! ### 2. Parallel Classes and Connected Binary Matroids of Rank or Corank 2 -/

section ParallelClasses

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- The *parallel classes* of a matroid `M` are its flats of rank `1`. -/
def parallelClasses (M : Matroid α) : Set (Set α) :=
  {F | M.IsFlat F ∧ M.rk F = 1}

/-- Unfolded definition of `parallelClasses`. -/
lemma parallelClasses_def (M : Matroid α) :
    parallelClasses M = {F | M.IsFlat F ∧ M.rk F = 1} := rfl

/-- Membership characterization of `parallelClasses`. -/
@[simp, grind =]
lemma mem_parallelClasses_iff {F : Set α} :
    F ∈ parallelClasses M ↔ M.IsFlat F ∧ M.rk F = 1 := Iff.rfl

/-- The number of parallel classes of `M` equals the first Whitney number of the second kind
`M.whitneySecond 1`. -/
private lemma parallelClasses_ncard_eq_whitneySecond_one (M : Matroid α) :
    (parallelClasses M).ncard = M.whitneySecond 1 := by
  rw [whitneySecond_def, parallelClasses_def]
  symm
  exact BijOn.ncard_eq (f := fun F : M.Flat ↦ (F : Set α))
    ⟨fun F hF ↦ ⟨F.isFlat, hF⟩, SetLike.coe_injective.injOn,
      fun F ⟨hF, hrk⟩ ↦ ⟨⟨F, hF⟩, hrk, rfl⟩⟩

/-- Bundled matroid isomorphisms preserve the number of parallel classes. -/
theorem iso_parallelClasses_ncard_eq (e : M.Iso N) :
    (parallelClasses M).ncard = (parallelClasses N).ncard := by
  rw [parallelClasses_ncard_eq_whitneySecond_one, parallelClasses_ncard_eq_whitneySecond_one]
  exact e.whitneySecond_eq 1

/-- Isomorphic matroids have the same number of parallel classes. -/
theorem isIso_parallelClasses_ncard_eq (h : M.IsIso N) :
    (parallelClasses M).ncard = (parallelClasses N).ncard :=
  let ⟨e⟩ := h; iso_parallelClasses_ncard_eq e

private lemma connected_not_isLoop_of_two_le_ncard [M.Connected]
    (hcard : 2 ≤ M.E.ncard) {e : α} : ¬ M.IsLoop e := fun h ↦ by
  rw [h.eq_singleton_of_connected, ncard_singleton] at hcard; omega

/-- Every finite-rank loopless matroid of rank at most `2` is paving. -/
theorem isPaving_of_loopless_rank_le_two [RankFinite M] [M.Loopless] (hr : M.rank ≤ 2) :
    M.IsPaving := by
  rw [isPaving_iff_forall_indep]
  intro I hIE hlt
  rw [← M.cast_rank_eq] at hlt
  have hle1 : I.encard ≤ 1 := Order.le_of_lt_add_one
    (hlt.trans_le (by exact_mod_cast hr : (M.rank : ℕ∞) ≤ 1 + 1))
  exact subsingleton_indep (encard_le_one_iff_subsingleton.mp hle1) hIE

/-- Structural decomposition of a finite loopless rank-`2` matroid with three parallel classes:
its ground set is partitioned into three nonempty parallel classes `P 0, P 1, P 2`, and a subset
`I ⊆ M.E` is independent iff `I.encard ≤ 2` and `(I ∩ P i).encard ≤ 1` for each `i`. -/
private lemma exists_parallelClasses_finThree [M.Finite] [M.Loopless]
    (hr : M.rank = 2) (hp : (parallelClasses M).ncard = 3) :
    ∃ P : Fin 3 → Set α, Injective P ∧
      (∀ i, M.IsFlat (P i) ∧ M.rk (P i) = 1 ∧ (P i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (⋃ i : Fin 3, P i) = M.E ∧
      (∀ I, M.Indep I ↔ I ⊆ M.E ∧ I.encard ≤ 2 ∧ ∀ i : Fin 3, (I ∩ P i).encard ≤ 1) := by
  classical
  have hPC_fin : (parallelClasses M).Finite :=
    M.ground_finite.powerset.subset fun F hF ↦ hF.1.subset_ground
  have : Finite (parallelClasses M) := hPC_fin.to_subtype
  let eP : Fin 3 ≃ parallelClasses M :=
    (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hp])).symm
  let P : Fin 3 → Set α := fun i ↦ (eP i).1
  have hP_inj : Injective P := fun i j h ↦ eP.injective (Subtype.ext h)
  have hP_ne : ∀ i, (P i).Nonempty := fun i ↦ by_contra fun hemp ↦ by
    rw [not_nonempty_iff_eq_empty] at hemp; dsimp only [P] at hemp
    have h1 := (eP i).2.2; rw [hemp, rk_empty] at h1; omega
  have hP_cl : ∀ {i : Fin 3} {x : α}, x ∈ P i → M.closure {x} = P i := by
    intro i x hx
    have hxE : x ∈ M.E := (eP i).2.1.subset_ground hx
    have hnl : M.IsNonloop x := loopless_iff_forall_isNonloop.mp inferInstance x hxE
    have hcl_sub : M.closure {x} ⊆ P i := by
      calc M.closure {x} ⊆ M.closure (P i) := M.closure_mono (singleton_subset_iff.mpr hx)
        _ = P i := (eP i).2.1.closure
    refine Subset.antisymm hcl_sub fun y hy ↦ by_contra fun hycl ↦ ?_
    have hlt := M.eRk_insert_eq_add_one (X := {x}) ⟨(eP i).2.1.subset_ground hy, hycl⟩
    have hle : M.eRk (insert y {x}) ≤ M.eRk (P i) :=
      M.eRk_mono (insert_subset hy (singleton_subset_iff.mpr hx))
    rw [hlt, hnl.eRk_eq, ← cast_rk_eq (M.isRkFinite_set (P i)), (eP i).2.2] at hle
    exact (by decide : ¬ ((1 : ℕ∞) + 1 ≤ 1)) hle
  have hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j) := fun i j hij ↦
    disjoint_left.mpr fun x hxi hxj ↦ hij (hP_inj ((hP_cl hxi).symm.trans (hP_cl hxj)))
  have hP_union : (⋃ i : Fin 3, P i) = M.E := by
    refine Subset.antisymm (iUnion_subset fun i ↦ (eP i).2.1.subset_ground) fun x hxE ↦ ?_
    have hnl : M.IsNonloop x := loopless_iff_forall_isNonloop.mp inferInstance x hxE
    have hcl_mem : M.closure {x} ∈ parallelClasses M :=
      ⟨M.isFlat_closure {x}, by rw [rk_closure_eq, hnl.indep.rk_eq_ncard, ncard_singleton]⟩
    let i := eP.symm ⟨M.closure {x}, hcl_mem⟩
    exact mem_iUnion.mpr ⟨i, by
      simp only [P, i, Equiv.apply_symm_apply]; exact M.mem_closure_self x hxE⟩
  refine ⟨P, hP_inj, fun i ↦ ⟨(eP i).2.1, (eP i).2.2, hP_ne i⟩, hP_disj, hP_union, fun I ↦ ?_⟩
  refine ⟨fun hI ↦ ⟨hI.subset_ground, ?_, fun i ↦ ?_⟩, ?_⟩
  · rw [← hI.finite.cast_ncard_eq, ← hI.rk_eq_ncard]
    exact_mod_cast (hr ▸ M.rk_le_rank I)
  · rw [← (hI.subset inter_subset_left).finite.cast_ncard_eq,
      ← (hI.subset inter_subset_left).rk_eq_ncard]
    exact_mod_cast ((M.rk_mono inter_subset_right).trans_eq (eP i).2.2)
  · rintro ⟨hIE, hI2, hIPi⟩
    have hIfin := M.set_finite I hIE
    rw [← hIfin.cast_ncard_eq] at hI2
    have hInc : I.ncard ≤ 2 := by exact_mod_cast hI2
    rcases (by omega : I.ncard = 0 ∨ I.ncard = 1 ∨ I.ncard = 2) with h0 | h1 | h2
    · rw [(ncard_eq_zero hIfin).mp h0]; exact M.empty_indep
    · obtain ⟨x, rfl⟩ := ncard_eq_one.mp h1
      exact (loopless_iff_forall_isNonloop.mp inferInstance x (hIE (mem_singleton x))).indep
    · obtain ⟨x, y, hxy, rfl⟩ := ncard_eq_two.mp h2
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hP_union.symm ▸ hIE (mem_insert x {y}))
      obtain ⟨j, hyj⟩ := mem_iUnion.mp (hP_union.symm ▸ hIE (mem_insert_of_mem x (mem_singleton y)))
      have hij : i ≠ j := by
        rintro rfl
        have hsub : ({x, y} : Set α) ⊆ {x, y} ∩ P i :=
          pair_subset ⟨mem_insert x {y}, hxi⟩ ⟨mem_insert_of_mem x (mem_singleton y), hyj⟩
        have h1' := hIPi i; rw [← (hIfin.inter_of_left (P i)).cast_ncard_eq] at h1'
        have : ({x, y} ∩ P i).ncard ≤ 1 := by exact_mod_cast h1'
        have := ncard_le_ncard hsub (hIfin.inter_of_left (P i)); rw [ncard_pair hxy] at this; omega
      have hxnl : M.IsNonloop x :=
        loopless_iff_forall_isNonloop.mp inferInstance x (hIE (mem_insert x {y}))
      rw [pair_comm]
      exact (hxnl.indep.insert_indep_iff_of_notMem (mem_singleton_iff.not.mpr hxy.symm)).mpr
        ⟨hIE (mem_insert_of_mem x (mem_singleton y)), fun hycl ↦
          disjoint_left.mp (hP_disj i j hij) (hP_cl hxi ▸ hycl) hyj⟩

/-- Every finite loopless rank-`2` matroid with three parallel classes is connected. -/
theorem connected_of_loopless_rank_eq_two_parallelClasses_three [M.Finite] [M.Loopless]
    (hr : M.rank = 2) (hp : (parallelClasses M).ncard = 3) : M.Connected := by
  obtain ⟨P, _, hP_prop, hP_disj, hP_union, hM_indep⟩ := exists_parallelClasses_finThree hr hp
  choose x hxP using fun i ↦ (hP_prop i).2.2
  have hxE : ∀ i, x i ∈ M.E := fun i ↦ (hP_prop i).1.subset_ground (hxP i)
  have hx_inj : Injective x := fun i j hEq ↦ by_contra fun hij ↦
    disjoint_left.mp (hP_disj i j hij) (hxP i) (hEq ▸ hxP j)
  have h3 : ({x 0, x 1, x 2} : Set α).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hx_inj.ne]), ncard_pair (hx_inj.ne (by decide))]
  have hC012 : M.IsCircuit {x 0, x 1, x 2} := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, hM_indep,
      and_iff_left (insert_subset (hxE 0) (pair_subset (hxE 1) (hxE 2)))]
    refine ⟨fun ⟨_, hcard, _⟩ ↦ ?_, fun y hy ↦ ?_⟩
    · rw [← (Set.toFinite _).cast_ncard_eq, h3] at hcard
      exact (by decide : ¬ ((3 : ℕ∞) ≤ 2)) hcard
    · rw [hM_indep]
      have h2 : (({x 0, x 1, x 2} : Set α) \ {y}).ncard = 2 := by
        have := ncard_sdiff_singleton_add_one hy (Set.toFinite _); omega
      refine ⟨sdiff_subset.trans (insert_subset (hxE 0) (pair_subset (hxE 1) (hxE 2))),
        by rw [← (Set.toFinite _).cast_ncard_eq, h2]; norm_num, fun i ↦ ?_⟩
      have hsub1 : (({x 0, x 1, x 2} : Set α) \ {y}) ∩ P i ⊆ {x i} := by
        rintro z ⟨⟨hz, _⟩, hzi⟩
        rcases hz with rfl | rfl | rfl <;>
          exact mem_singleton_iff.mpr (congrArg x (by_contra fun hne ↦
            disjoint_left.mp (hP_disj _ i hne) (hxP _) hzi))
      exact (encard_mono hsub1).trans (by simp)
  have hrel0 : ∀ z ∈ M.E, M.CircuitRel (x 0) z := by
    intro z hzE
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hP_union.symm ▸ hzE)
    have h0i : M.CircuitRel (x 0) (x i) := by
      fin_cases i
      · exact circuitRel_refl (hxE 0)
      · exact hC012.circuitRel (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _))
      · exact hC012.circuitRel (mem_insert _ _)
          (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
    by_cases hzx : z = x i
    · rwa [hzx]
    · have hC2 : M.IsCircuit {x i, z} := by
        rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, hM_indep,
          and_iff_left (pair_subset (hxE i) hzE)]
        refine ⟨fun ⟨_, _, hPi⟩ ↦ ?_, fun w hw ↦ ?_⟩
        · have hsub : ({x i, z} : Set α) ⊆ {x i, z} ∩ P i :=
            pair_subset ⟨mem_insert _ _, hxP i⟩ ⟨mem_insert_of_mem _ (mem_singleton _), hzi⟩
          have h1 := hPi i; rw [← (Set.toFinite _).cast_ncard_eq] at h1
          have : ({x i, z} ∩ P i).ncard ≤ 1 := by exact_mod_cast h1
          have := ncard_le_ncard hsub (Set.toFinite _); rw [ncard_pair (Ne.symm hzx)] at this; omega
        · rw [hM_indep]
          have hcard1 : (({x i, z} : Set α) \ {w}).ncard = 1 := by
            have := ncard_sdiff_singleton_add_one hw (Set.toFinite _)
            rw [ncard_pair (Ne.symm hzx)] at this; omega
          refine ⟨sdiff_subset.trans (pair_subset (hxE i) hzE),
            by rw [← (Set.toFinite _).cast_ncard_eq, hcard1]; norm_num, fun j ↦ ?_⟩
          have hle := ncard_le_ncard (inter_subset_left : _ ∩ P j ⊆ _)
            (Set.toFinite (({x i, z} : Set α) \ {w}))
          rw [← (Set.toFinite (({x i, z} : Set α) \ {w} ∩ P j)).cast_ncard_eq]
          exact_mod_cast (hle.trans hcard1.le)
      exact h0i.trans (hC2.circuitRel (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _)))
  exact connected_of_forall_circuitRel fun a ha b hb ↦ (hrel0 a ha).symm.trans (hrel0 b hb)

/-- Every finite loopless rank-`2` matroid with three parallel classes is binary. -/
theorem isBinary_of_loopless_rank_eq_two_parallelClasses_three [M.Finite] [M.Loopless]
    (hr : M.rank = 2) (hp : (parallelClasses M).ncard = 3) : M.IsBinary := by
  classical
  obtain ⟨P, _, hP_prop, hP_disj, hP_union, hM_indep⟩ := exists_parallelClasses_finThree hr hp
  let v3 : Fin 3 → (Fin 2 → ZMod 2) := ![![1, 0], ![0, 1], ![1, 1]]
  let w : α → (Fin 2 → ZMod 2) := fun x ↦
    if hx : x ∈ M.E then v3 (Classical.choose (mem_iUnion.mp (hP_union.symm ▸ hx))) else 0
  have hw_eq : ∀ {i : Fin 3} {x : α}, x ∈ P i → w x = v3 i := by
    intro i x hxi
    have hxE : x ∈ M.E := (hP_prop i).1.subset_ground hxi
    simp only [w, hxE, ↓reduceDIte]
    have hj := Classical.choose_spec (mem_iUnion.mp (hP_union.symm ▸ hxE))
    have hij : Classical.choose (mem_iUnion.mp (hP_union.symm ▸ hxE)) = i := by_contra fun hne ↦
      disjoint_left.mp (hP_disj _ i hne) hj hxi
    rw [hij]
  rw [isBinary_iff]
  refine IsRepresentableOver.of_vectorMatroid (v := w) (ext_indep rfl fun I hIE ↦ ?_)
  rw [hM_indep, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
  have hIfin := M.set_finite I hIE
  constructor
  · rintro ⟨hI2, hIPi⟩
    rw [← hIfin.cast_ncard_eq] at hI2
    have hInc : I.ncard ≤ 2 := by exact_mod_cast hI2
    rcases (by omega : I.ncard = 0 ∨ I.ncard = 1 ∨ I.ncard = 2) with h0 | h1 | h2
    · obtain rfl := (ncard_eq_zero hIfin).mp h0; exact linearIndependent_empty_type
    · obtain ⟨x, rfl⟩ := ncard_eq_one.mp h1
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hP_union.symm ▸ hIE (mem_singleton x))
      refine LinearIndepOn.singleton ?_; rw [hw_eq hxi]; fin_cases i <;> decide
    · obtain ⟨x, y, hxy, rfl⟩ := ncard_eq_two.mp h2
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hP_union.symm ▸ hIE (mem_insert x {y}))
      obtain ⟨j, hyj⟩ := mem_iUnion.mp (hP_union.symm ▸ hIE (mem_insert_of_mem x (mem_singleton y)))
      have hij : i ≠ j := by
        rintro rfl
        have hsub : ({x, y} : Set α) ⊆ {x, y} ∩ P i :=
          pair_subset ⟨mem_insert x {y}, hxi⟩ ⟨mem_insert_of_mem x (mem_singleton y), hyj⟩
        have h1' := hIPi i; rw [← (hIfin.inter_of_left (P i)).cast_ncard_eq] at h1'
        have : ({x, y} ∩ P i).ncard ≤ 1 := by exact_mod_cast h1'
        have := ncard_le_ncard hsub (hIfin.inter_of_left (P i)); rw [ncard_pair hxy] at this; omega
      change LinearIndepOn (ZMod 2) w {x, y}
      rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hxy)]
      refine ⟨LinearIndepOn.singleton (by rw [hw_eq hyj]; fin_cases j <;> decide), fun hmem ↦ ?_⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (image_singleton ▸ hmem)
      rw [hw_eq hxi, hw_eq hyj] at hc
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;>
        fin_cases i <;> fin_cases j <;> dsimp only [v3] at hc <;>
        first | exact absurd rfl hij | exact absurd hc (by decide)
  · intro hli
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [← hIfin.cast_ncard_eq]; let _ : Fintype I := hIfin.fintype
      have hle := hli.fintype_card_le_finrank
      rw [Set.fintypeCard_eq_ncard, Module.finrank_fin_fun] at hle
      exact_mod_cast hle
    · rw [← (hIfin.inter_of_left (P i)).cast_ncard_eq]
      suffices (I ∩ P i).ncard ≤ 1 by exact_mod_cast this
      by_contra hgt
      obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (hIfin.inter_of_left (P i))).mp (by omega)
      exact hab (congrArg Subtype.val
        (hli.injective (a₁ := ⟨a, ha.1⟩) (a₂ := ⟨b, hb.1⟩) ((hw_eq ha.2).trans (hw_eq hb.2).symm)))

/-- Every finite loopless rank-`2` matroid with three parallel classes is isomorphic to the
rank-`2` truncation `((unif 1 a).sum ((unif 1 b).sum (unif 1 c))).truncation 2` for positive
integers `a, b, c ≥ 1`. -/
theorem exists_truncation_sum_iso_of_loopless_rank_eq_two_parallelClasses_three
    [M.Finite] [M.Loopless] (hr : M.rank = 2) (hp : (parallelClasses M).ncard = 3) :
    ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      M.IsIso (((unif 1 a).sum ((unif 1 b).sum (unif 1 c))).truncation 2) := by
  classical
  obtain ⟨P, _, hP_prop, hP_disj, hP_union, hM_indep⟩ := exists_parallelClasses_finThree hr hp
  have hPfin : ∀ i, (P i).Finite := fun i ↦ M.ground_finite.subset (hP_prop i).1.subset_ground
  let _ : ∀ i, Fintype (P i) := fun i ↦ (hPfin i).fintype
  refine ⟨(P 0).ncard, (P 1).ncard, (P 2).ncard,
    (ncard_pos (hPfin 0)).mpr (hP_prop 0).2.2,
    (ncard_pos (hPfin 1)).mpr (hP_prop 1).2.2,
    (ncard_pos (hPfin 2)).mpr (hP_prop 2).2.2, ?_⟩
  let e : ∀ i, P i ≃ Fin (P i).ncard :=
    fun i ↦ Finite.equivFinOfCardEq (Nat.card_coe_set_eq (P i))
  let T := ((unif 1 (P 0).ncard).sum ((unif 1 (P 1).ncard).sum (unif 1 (P 2).ncard))).truncation 2
  have hTE : T.E = univ := by ext x; rcases x with x0 | (x1 | x2) <;> simp [T]
  let idx : Fin 3 → Fin (P 0).ncard ⊕ (Fin (P 1).ncard ⊕ Fin (P 2).ncard) → Prop
    | 0 => fun z ↦ ∃ i0, z = Sum.inl i0
    | 1 => fun z ↦ ∃ i1, z = Sum.inr (Sum.inl i1)
    | 2 => fun z ↦ ∃ i2, z = Sum.inr (Sum.inr i2)
  let f : M.E ≃ T.E :=
    { toFun := fun x ↦ ⟨if h0 : x.1 ∈ P 0 then Sum.inl (e 0 ⟨x.1, h0⟩)
        else if h1 : x.1 ∈ P 1 then Sum.inr (Sum.inl (e 1 ⟨x.1, h1⟩))
        else Sum.inr (Sum.inr (e 2 ⟨x.1, by
          have hxU : x.1 ∈ ⋃ i : Fin 3, P i := by rw [hP_union]; exact x.2
          obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
          fin_cases i <;> simp_all⟩)),
        hTE.symm.subset (mem_univ _)⟩
      invFun := fun
        | ⟨Sum.inl i0, _⟩ => ⟨((e 0).symm i0).1, (hP_prop 0).1.subset_ground ((e 0).symm i0).2⟩
        | ⟨Sum.inr (Sum.inl i1), _⟩ =>
            ⟨((e 1).symm i1).1, (hP_prop 1).1.subset_ground ((e 1).symm i1).2⟩
        | ⟨Sum.inr (Sum.inr i2), _⟩ =>
            ⟨((e 2).symm i2).1, (hP_prop 2).1.subset_ground ((e 2).symm i2).2⟩
      left_inv := fun x ↦ by
        by_cases h0 : x.1 ∈ P 0; · simp [h0]
        · by_cases h1 : x.1 ∈ P 1 <;> simp [h0, h1]
      right_inv := fun
        | ⟨Sum.inl i0, _⟩ => by simp [((e 0).symm i0).2]
        | ⟨Sum.inr (Sum.inl i1), _⟩ => by
          have h0 : ((e 1).symm i1).1 ∉ P 0 :=
            disjoint_left.mp (hP_disj 1 0 (by decide)) ((e 1).symm i1).2
          simp [h0, ((e 1).symm i1).2]
        | ⟨Sum.inr (Sum.inr i2), _⟩ => by
          have h0 : ((e 2).symm i2).1 ∉ P 0 :=
            disjoint_left.mp (hP_disj 2 0 (by decide)) ((e 2).symm i2).2
          have h1 : ((e 2).symm i2).1 ∉ P 1 :=
            disjoint_left.mp (hP_disj 2 1 (by decide)) ((e 2).symm i2).2
          simp [h0, h1] }
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  set S : Set α := Subtype.val '' I
  set J : Set (Fin (P 0).ncard ⊕ (Fin (P 1).ncard ⊕ Fin (P 2).ncard)) :=
    Subtype.val '' (f '' I)
  have hSE : S ⊆ M.E := by rintro a ⟨x, _, rfl⟩; exact x.2
  have hcard_eq : J.encard = S.encard := by
    rw [Subtype.val_injective.encard_image, f.injective.encard_image,
      Subtype.val_injective.encard_image]
  have h_part : ∀ i : Fin 3, ({z ∈ J | idx i z}).encard = (S ∩ P i).encard := by
    intro i
    have hidx_iff : ∀ x : M.E, idx i (f x).1 ↔ x.1 ∈ P i := by
      intro x; fin_cases i
      · by_cases h0 : x.1 ∈ P 0 <;> simp [f, idx, h0]
        by_cases h1 : x.1 ∈ P 1 <;> simp [h1]
      · by_cases h0 : x.1 ∈ P 0
        · simp [f, idx, h0, disjoint_left.mp (hP_disj 0 1 (by decide)) h0]
        · by_cases h1 : x.1 ∈ P 1 <;> simp [f, idx, h0, h1]
      · have hxU : x.1 ∈ ⋃ j : Fin 3, P j := by rw [hP_union]; exact x.2
        by_cases h0 : x.1 ∈ P 0
        · simp [f, idx, h0, disjoint_left.mp (hP_disj 0 2 (by decide)) h0]
        · by_cases h1 : x.1 ∈ P 1
          · simp [f, idx, h0, h1, disjoint_left.mp (hP_disj 1 2 (by decide)) h1]
          · simp only [f, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte, idx, Sum.inr.injEq]
            refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨_, rfl⟩⟩
            obtain ⟨j, hj⟩ := mem_iUnion.mp hxU
            fin_cases j <;> simp_all
    have hJeq : {z ∈ J | idx i z} = Subtype.val '' (f '' {x ∈ I | x.1 ∈ P i}) := by
      ext z; constructor
      · rintro ⟨⟨y, ⟨x, hxI, rfl⟩, rfl⟩, hidx⟩
        exact ⟨f x, ⟨x, ⟨hxI, (hidx_iff x).mp hidx⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, ⟨hxI, hxP⟩, rfl⟩, rfl⟩
        exact ⟨⟨f x, ⟨x, hxI, rfl⟩, rfl⟩, (hidx_iff x).mpr hxP⟩
    have hSeq : S ∩ P i = Subtype.val '' {x ∈ I | x.1 ∈ P i} := by
      ext a; constructor
      · rintro ⟨⟨x, hxI, rfl⟩, hxP⟩; exact ⟨x, ⟨hxI, hxP⟩, rfl⟩
      · rintro ⟨x, ⟨hxI, hxP⟩, rfl⟩; exact ⟨⟨x, hxI, rfl⟩, hxP⟩
    rw [hJeq, hSeq, Subtype.val_injective.encard_image, f.injective.encard_image,
      Subtype.val_injective.encard_image]
  have h0_eq : (Sum.inl ⁻¹' J).encard = (S ∩ P 0).encard := by
    have hset : (Sum.inl : Fin (P 0).ncard → _) ''
        ((Sum.inl : Fin (P 0).ncard → _) ⁻¹' J) = {z ∈ J | idx 0 z} := by
      ext z; rcases z with z0 | (z1 | z2) <;> simp [idx]
    rw [← (Sum.inl_injective (α := Fin (P 0).ncard)).encard_image, hset, h_part 0]
  have h1_eq :
      ((Sum.inl : Fin (P 1).ncard → _) ⁻¹'
        ((Sum.inr : Fin (P 1).ncard ⊕ Fin (P 2).ncard → _) ⁻¹' J)).encard =
        (S ∩ P 1).encard := by
    let g1 : Fin (P 1).ncard → Fin (P 0).ncard ⊕ (Fin (P 1).ncard ⊕ Fin (P 2).ncard) :=
      fun z ↦ Sum.inr (Sum.inl z)
    have hg1 : Injective g1 := Sum.inr_injective.comp Sum.inl_injective
    have hset : g1 '' (g1 ⁻¹' J) = {z ∈ J | idx 1 z} := by
      ext z; rcases z with z0 | (z1 | z2) <;> simp [g1, idx]
    rw [← hg1.encard_image]
    change (g1 '' (g1 ⁻¹' J)).encard = (S ∩ P 1).encard
    rw [hset, h_part 1]
  have h2_eq :
      ((Sum.inr : Fin (P 2).ncard → _) ⁻¹'
        ((Sum.inr : Fin (P 1).ncard ⊕ Fin (P 2).ncard → _) ⁻¹' J)).encard =
        (S ∩ P 2).encard := by
    let g2 : Fin (P 2).ncard → Fin (P 0).ncard ⊕ (Fin (P 1).ncard ⊕ Fin (P 2).ncard) :=
      fun z ↦ Sum.inr (Sum.inr z)
    have hg2 : Injective g2 := Sum.inr_injective.comp Sum.inr_injective
    have hset : g2 '' (g2 ⁻¹' J) = {z ∈ J | idx 2 z} := by
      ext z; rcases z with z0 | (z1 | z2) <;> simp [g2, idx]
    rw [← hg2.encard_image]
    change (g2 '' (g2 ⁻¹' J)).encard = (S ∩ P 2).encard
    rw [hset, h_part 2]
  rw [hM_indep, and_iff_right hSE]
  simp only [truncation_indep_iff, sum_indep_iff, unif_indep_iff, Nat.cast_one, hcard_eq,
    h0_eq, h1_eq, h2_eq, and_assoc]
  refine ⟨fun ⟨h2, hP⟩ ↦ ⟨hP 0, hP 1, hP 2, h2⟩, fun ⟨h0, h1, h2, hcard⟩ ↦ ⟨hcard, fun i ↦ ?_⟩⟩
  fin_cases i <;> assumption

/-- Characterization of connected binary matroids of rank `2`: a finite matroid `M` is connected
and binary of rank `2` if and only if `M` is loopless of rank `2` with exactly three parallel
classes. -/
theorem connected_isBinary_rank_eq_two_iff [M.Finite] :
    M.Connected ∧ M.IsBinary ∧ M.rank = 2 ↔
      M.Loopless ∧ M.rank = 2 ∧ (parallelClasses M).ncard = 3 := by
  refine ⟨?_, fun ⟨_, hr, hp⟩ ↦ ⟨connected_of_loopless_rank_eq_two_parallelClasses_three hr hp,
    isBinary_of_loopless_rank_eq_two_parallelClasses_three hr hp, hr⟩⟩
  rintro ⟨hconn, hbin, hr⟩
  have hE2 : 2 ≤ M.E.ncard := by have := M.rank_add_dual_rank; omega
  have hll : M.Loopless :=
    loopless_iff_forall_not_isLoop.mpr fun e _ ↦ connected_not_isLoop_of_two_le_ncard hE2
  refine ⟨hll, hr, ?_⟩
  have hsimp_rk : M.simplification.rank = 2 := by rw [simplification_rank_eq, hr]
  have hsimp_card : M.simplification.E.ncard = (parallelClasses M).ncard := by
    rw [← Simple.whitneySecond_one_eq_ncard (M := M.simplification),
      simplification_whitneySecond_eq, parallelClasses_ncard_eq_whitneySecond_one]
  have hge2 : 2 ≤ (parallelClasses M).ncard := by
    rw [← hsimp_card, ← hsimp_rk, ← Simple.whitneySecond_one_eq_ncard (M := M.simplification)]
    exact Simple.rank_le_whitneySecond_one (M := M.simplification)
  have hne2 : (parallelClasses M).ncard ≠ 2 := by
    intro h2
    obtain ⟨a, b, hab, hSE_eq⟩ := ncard_eq_two.mp (hsimp_card.trans h2)
    rw [simplification_ground_eq] at hSE_eq
    have ha_sub : a ∈ M.simplificationGround := by rw [hSE_eq]; exact mem_insert a {b}
    have hb_sub : b ∈ M.simplificationGround := by
      rw [hSE_eq]; exact mem_insert_of_mem a (mem_singleton b)
    have haE : a ∈ M.E := M.simplificationGround_subset ha_sub
    have hbE : b ∈ M.E := M.simplificationGround_subset hb_sub
    have hanl : M.IsNonloop a := isNonloop_of_mem_simplificationGround ha_sub
    have hbnl : M.IsNonloop b := isNonloop_of_mem_simplificationGround hb_sub
    have hcl_ab : a ∉ M.closure {b} := by
      intro hmem
      have hind : M.simplification.Indep {a, b} := M.simplification.indep_of_encard_le_two
        (pair_subset ha_sub hb_sub) (by rw [encard_pair hab])
      rw [simplification_def, restrict_indep_iff] at hind
      have hb_ind : M.Indep {b} :=
        hind.1.subset (singleton_subset_iff.mpr (mem_insert_of_mem a (mem_singleton b)))
      exact ((hb_ind.insert_indep_iff_of_notMem (mem_singleton_iff.not.mpr hab)).mp hind.1).2 hmem
    have hUnion : M.closure {a} ∪ M.closure {b} = M.E := by
      refine Subset.antisymm (union_subset (M.closure_subset_ground _) (M.closure_subset_ground _))
        fun x hxE ↦ by_contra fun hnot ↦ ?_
      rw [mem_union, not_or] at hnot
      have hxnl : M.IsNonloop x := loopless_iff_forall_isNonloop.mp hll x hxE
      have hPC_fin : (parallelClasses M).Finite :=
        M.ground_finite.powerset.subset fun F hF ↦ hF.1.subset_ground
      have hmk : ∀ z, M.IsNonloop z → M.closure {z} ∈ parallelClasses M := fun z hz ↦
        ⟨M.isFlat_closure {z}, by rw [rk_closure_eq, hz.indep.rk_eq_ncard, ncard_singleton]⟩
      have hsub3 : ({M.closure {a}, M.closure {b}, M.closure {x}} : Set (Set α)) ⊆
          parallelClasses M :=
        insert_subset (hmk a hanl) (pair_subset (hmk b hbnl) (hmk x hxnl))
      have hne_ab : M.closure {a} ≠ M.closure {b} := fun h ↦ hcl_ab (h ▸ M.mem_closure_self a haE)
      have hne_ax : M.closure {a} ≠ M.closure {x} := fun h ↦ hnot.1 (h ▸ M.mem_closure_self x hxE)
      have hne_bx : M.closure {b} ≠ M.closure {x} := fun h ↦ hnot.2 (h ▸ M.mem_closure_self x hxE)
      have h3 : ({M.closure {a}, M.closure {b}, M.closure {x}} : Set (Set α)).ncard = 3 := by
        rw [ncard_insert_of_notMem (by simp [hne_ab, hne_ax]), ncard_pair hne_bx]
      have := ncard_le_ncard hsub3 hPC_fin; omega
    have hDisj : Disjoint (M.closure {a}) (M.closure {b}) :=
      disjoint_left.mpr fun x hxa hxb ↦ hcl_ab <| by
        have hxnl : M.IsNonloop x :=
          loopless_iff_forall_isNonloop.mp hll x (M.closure_subset_ground _ hxa)
        rw [← (hxnl.closure_eq_of_mem_closure hxb), hxnl.closure_eq_of_mem_closure hxa]
        exact M.mem_closure_self a haE
    have hCompl : M.E \ M.closure {a} = M.closure {b} := by
      rw [← hUnion, union_sdiff_cancel_left hDisj.inter_eq.subset]
    have hSep : M.IsSeparator (M.closure {a}) := by
      rw [isSeparator_iff_rk_add_rk_compl_eq_rank]
      refine ⟨M.closure_subset_ground {a}, ?_⟩
      rw [hCompl, rk_closure_eq, rk_closure_eq, hanl.indep.rk_eq_ncard, hbnl.indep.rk_eq_ncard,
        ncard_singleton, ncard_singleton, hr]
    rcases hSep.eq_empty_or_eq_ground with hemp | hgr
    · exact notMem_empty a (hemp ▸ M.mem_closure_self a haE)
    · have hb_mem : b ∈ M.closure {b} := M.mem_closure_self b hbE
      rw [← hCompl, hgr, Set.sdiff_self] at hb_mem
      exact notMem_empty b hb_mem
  have hlt4 : (parallelClasses M).ncard < 4 := by
    by_contra hge4
    have h4_enc : (4 : ℕ∞) ≤ M.simplification.E.encard := by
      rw [← M.simplification.ground_finite.cast_ncard_eq]
      exact_mod_cast (by omega : 4 ≤ M.simplification.E.ncard)
    obtain ⟨S₄, hS₄_sub, hS₄_card⟩ := exists_subset_encard_eq h4_enc
    have hS₄_fin : S₄.Finite := M.simplification.ground_finite.subset hS₄_sub
    have hS₄_nc : S₄.ncard = 4 := by
      rw [← hS₄_fin.cast_ncard_eq] at hS₄_card; exact_mod_cast hS₄_card
    have hrest4 : M.simplification ↾ S₄ = unifOn S₄ 2 := by
      refine ext_indep rfl fun I hIS₄ ↦ ?_
      rw [restrict_ground_eq] at hIS₄
      rw [restrict_indep_iff, unifOn_indep_iff, and_iff_left hIS₄, and_iff_right hIS₄]
      refine ⟨fun hI ↦ ?_, fun hI2 ↦
        M.simplification.indep_of_encard_le_two (hIS₄.trans hS₄_sub) hI2⟩
      have hle : I.ncard ≤ 2 := by
        rw [← hI.rk_eq_ncard, ← hsimp_rk]; exact M.simplification.rk_le_rank I
      rw [← (hS₄_fin.subset hIS₄).cast_ncard_eq]; exact_mod_cast hle
    have hIso4 : (M ↾ S₄).IsIso (unif 2 4) := by
      have hrest_eq : M ↾ S₄ = M.simplification ↾ S₄ := by
        rw [simplification_def, restrict_restrict_eq (M := M) (by rwa [← simplification_ground_eq])]
      rw [hrest_eq, hrest4]
      have _ : (unifOn S₄ 2).Finite := ⟨by rw [unifOn_ground]; exact hS₄_fin⟩
      have hU := (isUniform_unifOn S₄ 2).isIso_unif
      rw [unifOn_ground, hS₄_nc, show (unifOn S₄ 2).rank = 2 by
        rw [← rk_ground, unifOn_ground, ← ENat.natCast_inj,
          cast_rk_eq ((unifOn S₄ 2).isRkFinite_set S₄), unifOn_eRk_eq, inter_self,
          ← hS₄_fin.cast_ncard_eq, hS₄_nc]
        exact min_eq_right (Nat.cast_le.mpr (by omega))] at hU
      exact hU
    have hminor4 : M ↾ S₄ ≤m M := by
      have hdel : M ／ (∅ : Set α) ＼ (M.E \ S₄) = M ↾ S₄ := by
        rw [contract_empty, delete_eq_restrict,
          Set.sdiff_sdiff_cancel_left (hS₄_sub.trans M.simplificationGround_subset)]
      rw [← hdel]
      exact contract_delete_isMinor M ∅ (M.E \ S₄)
    exact hbin.not_hasIsoMinor_unif_two_four (hminor4.hasIsoMinor.trans hIso4.hasIsoMinor)
  omega

/-- Dual characterization of connected binary matroids of corank `2`: a finite matroid `M` is
connected and binary with `M✶.rank = 2` if and only if `M✶` is loopless of rank `2` with
exactly three parallel classes. -/
theorem connected_isBinary_dual_rank_eq_two_iff [M.Finite] :
    M.Connected ∧ M.IsBinary ∧ M✶.rank = 2 ↔
      M✶.Loopless ∧ M✶.rank = 2 ∧ (parallelClasses M✶).ncard = 3 := by
  rw [← isBinary_dual_iff,
    show M.Connected ↔ M✶.Connected from ⟨fun h ↦ h.dual, fun h ↦ by simpa using h.dual⟩]
  exact connected_isBinary_rank_eq_two_iff (M := M✶)

end ParallelClasses

/-! ### 3. Sparse Paving Matroids, $F_7$, $F_7^*$, and $M(K_4)$ -/

section SparsePavingFanoK4

open scoped Graph

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- A matroid `M` is *sparse paving* if both `M` and its dual `M✶` are paving. -/
def IsSparsePaving (M : Matroid α) : Prop :=
  M.IsPaving ∧ M✶.IsPaving

/-- Unfolded definition of `IsSparsePaving`. -/
lemma isSparsePaving_def (M : Matroid α) :
    IsSparsePaving M ↔ M.IsPaving ∧ M✶.IsPaving := Iff.rfl

/-- Duality preserves `IsSparsePaving`. -/
lemma IsSparsePaving.dual (h : IsSparsePaving M) : IsSparsePaving M✶ :=
  ⟨h.2, by rw [dual_dual]; exact h.1⟩

/-- Bundled matroid isomorphisms preserve `IsSparsePaving`. -/
lemma IsSparsePaving.iso (h : IsSparsePaving M) (e : M.Iso N) : IsSparsePaving N :=
  ⟨h.1.iso e, h.2.iso e.dual⟩

/-- Isomorphic matroids are simultaneously sparse paving or non-sparse-paving. -/
theorem isIso_isSparsePaving_iff (h : M.IsIso N) :
    IsSparsePaving M ↔ IsSparsePaving N :=
  let ⟨e⟩ := h; ⟨fun hM ↦ hM.iso e, fun hN ↦ hN.iso e.symm⟩

/-- Two distinct vectors are linearly independent iff only the zero combination vanishes. -/
lemma linearIndependent_pair_iff {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {v : α → V} {a b : α} (hab : a ≠ b) :
    LinearIndependent K (fun x : ({a, b} : Set α) ↦ v x.1) ↔
      ∀ u w : K, u • v a + w • v b = 0 → u = 0 ∧ w = 0 := by
  classical
  let xa : ({a, b} : Set α) := ⟨a, by simp⟩
  let xb : ({a, b} : Set α) := ⟨b, by simp⟩
  have hu : (Finset.univ : Finset ↑({a, b} : Set α)) = {xa, xb} := by
    ext ⟨z, hz⟩; simp only [mem_insert_iff, mem_singleton_iff] at hz; simp [xa, xb, hz]
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h u w h0 ↦ ?_, fun h c hc x ↦ ?_⟩
  · let c : ↑({a, b} : Set α) → K := fun z ↦ if z = xa then u else w
    have hs : ∑ z : ↑({a, b} : Set α), c z • v z.1 = 0 := by
      rw [hu, Finset.sum_insert (by simp [xa, xb, hab]), Finset.sum_singleton]
      simp [c, xa, xb, hab.symm, h0]
    exact ⟨by simpa [c, xa] using h c hs xa, by simpa [c, xa, xb, hab.symm] using h c hs xb⟩
  · rw [hu, Finset.sum_insert (by simp [xa, xb, hab]), Finset.sum_singleton] at hc
    obtain ⟨h1, h2⟩ := h _ _ hc
    rcases x with ⟨z, hz⟩; simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption

/-- Three pairwise distinct vectors are linearly independent iff only the zero combination
vanishes. -/
lemma linearIndependent_triple_iff {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {v : α → V} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    LinearIndependent K (fun x : ({a, b, c} : Set α) ↦ v x.1) ↔
      ∀ u w t : K, u • v a + w • v b + t • v c = 0 → u = 0 ∧ w = 0 ∧ t = 0 := by
  classical
  let xa : ({a, b, c} : Set α) := ⟨a, by simp⟩
  let xb : ({a, b, c} : Set α) := ⟨b, by simp⟩
  let xc : ({a, b, c} : Set α) := ⟨c, by simp⟩
  have hu : (Finset.univ : Finset ↑({a, b, c} : Set α)) = {xa, xb, xc} := by
    ext ⟨z, hz⟩; simp only [mem_insert_iff, mem_singleton_iff] at hz; simp [xa, xb, xc, hz]
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h u w t h0 ↦ ?_, fun h g hg x ↦ ?_⟩
  · let g : ↑({a, b, c} : Set α) → K := fun z ↦ if z = xa then u else if z = xb then w else t
    have hs : ∑ z : ↑({a, b, c} : Set α), g z • v z.1 = 0 := by
      rw [hu, Finset.sum_insert (by simp [xa, xb, xc, hab, hac]),
        Finset.sum_insert (by simp [xb, xc, hbc]), Finset.sum_singleton, ← add_assoc]
      simp [g, xa, xb, xc, hab.symm, hac.symm, hbc.symm, h0]
    exact ⟨by simpa [g, xa] using h g hs xa,
      by simpa [g, xa, xb, hab.symm] using h g hs xb,
      by simpa [g, xa, xb, xc, hac.symm, hbc.symm] using h g hs xc⟩
  · rw [hu, Finset.sum_insert (by simp [xa, xb, xc, hab, hac]),
      Finset.sum_insert (by simp [xb, xc, hbc]), Finset.sum_singleton, ← add_assoc] at hg
    obtain ⟨h1, h2, h3⟩ := h _ _ _ hg
    rcases x with ⟨z, hz⟩; simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> assumption

/-- Four pairwise distinct vectors are linearly independent iff only the zero combination
vanishes. -/
lemma linearIndependent_quad_iff {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {v : α → V} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    LinearIndependent K (fun x : ({a, b, c, d} : Set α) ↦ v x.1) ↔
      ∀ u₀ u₁ u₂ u₃ : K, u₀ • v a + u₁ • v b + u₂ • v c + u₃ • v d = 0 →
        u₀ = 0 ∧ u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 := by
  classical
  let xa : ({a, b, c, d} : Set α) := ⟨a, by simp⟩
  let xb : ({a, b, c, d} : Set α) := ⟨b, by simp⟩
  let xc : ({a, b, c, d} : Set α) := ⟨c, by simp⟩
  let xd : ({a, b, c, d} : Set α) := ⟨d, by simp⟩
  have hu : (Finset.univ : Finset ↑({a, b, c, d} : Set α)) = {xa, xb, xc, xd} := by
    ext ⟨z, hz⟩; simp only [mem_insert_iff, mem_singleton_iff] at hz; simp [xa, xb, xc, xd, hz]
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h u₀ u₁ u₂ u₃ h0 ↦ ?_, fun h g hg x ↦ ?_⟩
  · let g : ↑({a, b, c, d} : Set α) → K :=
      fun z ↦ if z = xa then u₀ else if z = xb then u₁ else if z = xc then u₂ else u₃
    have hs : ∑ z : ↑({a, b, c, d} : Set α), g z • v z.1 = 0 := by
      rw [hu, Finset.sum_insert (by simp [xa, xb, xc, xd, hab, hac, had]),
        Finset.sum_insert (by simp [xb, xc, xd, hbc, hbd]),
        Finset.sum_insert (by simp [xc, xd, hcd]), Finset.sum_singleton, ← add_assoc, ← add_assoc]
      simp [g, xa, xb, xc, xd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, h0]
    exact ⟨by simpa [g, xa] using h g hs xa,
      by simpa [g, xa, xb, hab.symm] using h g hs xb,
      by simpa [g, xa, xb, xc, hac.symm, hbc.symm] using h g hs xc,
      by simpa [g, xa, xb, xc, xd, had.symm, hbd.symm, hcd.symm] using h g hs xd⟩
  · rw [hu, Finset.sum_insert (by simp [xa, xb, xc, xd, hab, hac, had]),
      Finset.sum_insert (by simp [xb, xc, xd, hbc, hbd]),
      Finset.sum_insert (by simp [xc, xd, hcd]),
      Finset.sum_singleton, ← add_assoc, ← add_assoc] at hg
    obtain ⟨h0, h1, h2, h3⟩ := h _ _ _ _ hg
    rcases x with ⟨z, hz⟩; simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption

/-- The cycle matroid $M(K_4)$ of the complete graph $K_4$ on `Fin 4`. -/
noncomputable def matroidK4 : Matroid (Sym2 (Fin 4)) :=
  (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid

/-- The ground set of `matroidK4` consists of the `6` non-diagonal unordered pairs on `Fin 4`. -/
lemma matroidK4_ground : matroidK4.E = {e : Sym2 (Fin 4) | ¬ e.IsDiag} := by
  ext e; simp [matroidK4, Graph.cycleMatroid_ground]

/-- Independence in `fanoMatroid` is linear independence over `ZMod 2` of the selected `fanoVec`
columns. -/
lemma fanoMatroid_indep_iff {I : Set (Fin 7)} :
    fanoMatroid.Indep I ↔ LinearIndependent (ZMod 2) (fun x : I ↦ fanoVec x.1) :=
  vectorMatroid_indep_iff.trans (and_iff_right (subset_univ I))

/-- Every `fanoMatroid` subset of size at most `2` is independent. -/
lemma fanoMatroid_indep_of_ncard_le_two {I : Set (Fin 7)} (hI : I.ncard ≤ 2) :
    fanoMatroid.Indep I := by
  have h1 : ∀ a : Fin 7, fanoVec a ≠ 0 := by decide
  have h2 : ∀ (a b : Fin 7), a ≠ b → ∀ (u v : ZMod 2),
      u • fanoVec a + v • fanoVec b = 0 → u = 0 ∧ v = 0 := by decide
  rw [fanoMatroid_indep_iff]
  rcases (by omega : I.ncard = 0 ∨ I.ncard = 1 ∨ I.ncard = 2) with h0 | h1c | h2c
  · rw [(ncard_eq_zero (Set.toFinite I)).mp h0]; exact linearIndependent_empty_type
  · obtain ⟨a, rfl⟩ := ncard_eq_one.mp h1c; exact LinearIndepOn.singleton (h1 a)
  · obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.mp h2c
    exact (linearIndependent_pair_iff hab).mpr (h2 a b hab)

/-- Every `4`-element subset of `Fin 7` spans `Fin 3 → ZMod 2` under `fanoVec` (rank `3`). -/
lemma fanoMatroid_three_le_rk_of_four_le_ncard {S : Set (Fin 7)} (hS : 4 ≤ S.ncard) :
    3 ≤ fanoMatroid.rk S := by
  classical
  have hne : ∀ i : Fin 7, fanoVec i ≠ 0 := by decide
  have hinj : Injective fanoVec := by decide
  by_contra hlt
  let W := Submodule.span (ZMod 2) (fanoVec '' S)
  have hrk : Module.finrank (ZMod 2) ↥W ≤ 2 := by
    have h1 := vectorMatroid_rk_eq_finrank (ZMod 2) fanoVec Set.univ S
    rw [inter_univ] at h1; change fanoMatroid.rk S = Module.finrank (ZMod 2) ↥W at h1; omega
  have hcardW : Fintype.card W ≤ 4 := by
    rw [Fintype.card_congr (Module.finBasis (ZMod 2) W).equivFun.toEquiv, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by omega) hrk).trans (by norm_num)
  let _ : Fintype S := (Set.toFinite S).fintype
  have hle := Fintype.card_le_of_injective (fun x : S ↦ (⟨⟨fanoVec x.1,
      Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩,
      fun h ↦ hne x.1 (congr_arg Subtype.val h)⟩ : {w : W // w ≠ 0}))
    fun _ _ hxy ↦ Subtype.ext (hinj (congr_arg (fun z : {w : W // w ≠ 0} ↦ z.1.1) hxy))
  rw [Set.fintypeCard_eq_ncard, Fintype.card_subtype_compl,
    (Fintype.card_unique : Fintype.card {w : W // w = 0} = 1)] at hle; omega

/-- The Fano matroid $F_7$ is paving. -/
theorem isPaving_fanoMatroid : fanoMatroid.IsPaving := by
  rw [isPaving_iff_forall_indep]; intro I _ hlt
  rw [← fanoMatroid.cast_rank_eq, fanoMatroid_rank, ← (Set.toFinite I).cast_ncard_eq] at hlt
  exact fanoMatroid_indep_of_ncard_le_two (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt))

/-- The Fano matroid $F_7$ has `7` elements. -/
theorem fanoMatroid_ncard_ground : fanoMatroid.E.ncard = 7 := by
  rw [fanoMatroid_ground, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The dual Fano matroid $F_7^*$ has rank `4`. -/
theorem fanoMatroid_dual_rank : fanoMatroid✶.rank = 4 := by
  have hsum := fanoMatroid.rank_add_dual_rank
  rw [fanoMatroid_rank, fanoMatroid_ncard_ground] at hsum; omega

/-- The dual Fano matroid $F_7^*$ is paving. -/
theorem isPaving_fanoMatroid_dual : fanoMatroid✶.IsPaving := by
  rw [isPaving_iff_forall_indep]; intro I _ hlt
  rw [← fanoMatroid✶.cast_rank_eq, fanoMatroid_dual_rank,
    ← (Set.toFinite I).cast_ncard_eq] at hlt
  have hle3 : I.ncard ≤ 3 := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
  have hcompl4 : 4 ≤ (univ \ I).ncard := by
    have hsum :=
      ncard_union_eq disjoint_sdiff_right (Set.toFinite I) (Set.toFinite (univ \ I))
    rw [union_sdiff_cancel (subset_univ I), ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hsum; omega
  have hrk3 : fanoMatroid.rk (univ \ I) = 3 := le_antisymm
    (fanoMatroid_rank ▸ fanoMatroid.rk_le_rank _)
    (fanoMatroid_three_le_rk_of_four_le_ncard hcompl4)
  obtain ⟨B, hB⟩ := fanoMatroid.exists_isBasis (univ \ I)
  have hBbase : fanoMatroid.IsBase B := hB.indep.isBase_of_eRk_ge (Set.toFinite B)
    (by rw [hB.eRk_eq_eRk, ← cast_rk_eq (fanoMatroid.isRkFinite_set _), hrk3,
      ← fanoMatroid.cast_rank_eq, fanoMatroid_rank])
  change fanoMatroid.Coindep I
  rw [coindep_iff_exists]; exact ⟨B, hBbase, hB.subset⟩

/-- $F_7$ is sparse paving. -/
theorem isSparsePaving_fanoMatroid : IsSparsePaving fanoMatroid :=
  ⟨isPaving_fanoMatroid, isPaving_fanoMatroid_dual⟩

/-- $F_7^*$ is sparse paving. -/
theorem isSparsePaving_fanoMatroid_dual : IsSparsePaving fanoMatroid✶ :=
  isSparsePaving_fanoMatroid.dual

/-- $F_7$ is elementary split. -/
theorem isElementarySplit_fanoMatroid : IsElementarySplit fanoMatroid :=
  isPaving_isElementarySplit isPaving_fanoMatroid

/-- $F_7^*$ is elementary split. -/
theorem isElementarySplit_fanoMatroid_dual : IsElementarySplit fanoMatroid✶ :=
  isPaving_isElementarySplit isPaving_fanoMatroid_dual

/-- Explicit numbering of the `6` edges of $K_4$ matching `0..5` in `fanoMatroid ＼ {6}`. -/
private def k4Edge : Fin 6 → Sym2 (Fin 4)
  | 0 => s(0, 3) | 1 => s(1, 3) | 2 => s(2, 3)
  | 3 => s(0, 1) | 4 => s(1, 2) | 5 => s(0, 2)

/-- Ordered endpoints of `k4Edge i`. -/
private def k4Ends : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 3) | 1 => (1, 3) | 2 => (2, 3)
  | 3 => (0, 1) | 4 => (1, 2) | 5 => (0, 2)

/-- $M(K_4)$ is isomorphic to $F_7 \setminus \{6\}$. -/
theorem matroidK4_isIso_fanoMatroid_delete_six :
    matroidK4.IsIso (fanoMatroid ＼ {(6 : Fin 7)}) := by
  classical
  have hk4_inj : Injective k4Edge := by decide
  have hk4_range : range k4Edge = matroidK4.E := by
    rw [matroidK4_ground]; ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_range, mem_ofPred_eq, Sym2.mk_isDiag_iff]
      revert a b; decide
  have hf6_range : range (Fin.castSucc : Fin 6 → Fin 7) = (fanoMatroid ＼ {(6 : Fin 7)}).E := by
    ext x; fin_cases x <;> simp [fanoMatroid_ground]
  let g₁ : Fin 6 ≃ {e : Sym2 (Fin 4) // e ∈ matroidK4.E} :=
    Equiv.ofBijective (β := {e : Sym2 (Fin 4) // e ∈ matroidK4.E})
      (fun i ↦ ⟨k4Edge i, hk4_range.subset ⟨i, rfl⟩⟩)
      ⟨fun i j h ↦ hk4_inj (Subtype.ext_iff.mp h),
       fun ⟨e, he⟩ ↦ let ⟨i, hi⟩ := hk4_range.symm.subset he; ⟨i, Subtype.ext hi⟩⟩
  let g₂ : Fin 6 ≃ {x : Fin 7 // x ∈ (fanoMatroid ＼ {(6 : Fin 7)}).E} :=
    Equiv.ofBijective (β := {x : Fin 7 // x ∈ (fanoMatroid ＼ {(6 : Fin 7)}).E})
      (fun i ↦ ⟨i.castSucc, hf6_range.subset ⟨i, rfl⟩⟩)
      ⟨fun i j h ↦ Fin.castSucc_injective 6 (Subtype.ext_iff.mp h),
       fun ⟨x, hx⟩ ↦ let ⟨i, hi⟩ := hf6_range.symm.subset hx; ⟨i, Subtype.ext hi⟩⟩
  let f : {e : Sym2 (Fin 4) // e ∈ matroidK4.E} ≃
      {x : Fin 7 // x ∈ (fanoMatroid ＼ {(6 : Fin 7)}).E} := g₁.symm.trans g₂
  have hf_apply : ∀ i : Fin 6,
      (f ⟨k4Edge i, hk4_range.subset ⟨i, rfl⟩⟩).1 = i.castSucc := fun i ↦ by
    change (g₂ (g₁.symm (g₁ i))).1 = i.castSucc; rw [g₁.symm_apply_apply]; rfl
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  let J : Set (Fin 6) := {i : Fin 6 | k4Edge i ∈ ((↑) '' I : Set (Sym2 (Fin 4)))}
  have hS_img : ((↑) '' I : Set (Sym2 (Fin 4))) = k4Edge '' J := by
    ext e; simp only [J, mem_ofPred_eq, mem_image]
    refine ⟨fun ⟨x, hxI, hx⟩ ↦ ?_, fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi⟩
    obtain ⟨i, hi⟩ := hk4_range.symm.subset (hx ▸ x.2)
    exact ⟨i, ⟨x, hxI, hx.trans hi.symm⟩, hi⟩
  have hf_img : ((↑) '' (f '' I) : Set (Fin 7)) = Fin.castSucc '' J := by
    ext x; simp only [J, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨_, ⟨⟨e, heE⟩, hxI, rfl⟩, rfl⟩
      obtain ⟨i, rfl⟩ := hk4_range.symm.subset heE
      exact ⟨i, ⟨⟨k4Edge i, heE⟩, hxI, rfl⟩, (hf_apply i).symm⟩
    · rintro ⟨i, ⟨y, hyI, hy⟩, rfl⟩
      have hy_eq : y = Subtype.mk (k4Edge i) (hk4_range.subset ⟨i, rfl⟩) := Subtype.ext hy
      exact ⟨f y, ⟨y, hyI, rfl⟩, by rw [hy_eq, hf_apply]⟩
  have hdisj6 : Disjoint (Fin.castSucc '' J) {(6 : Fin 7)} :=
    disjoint_singleton_right.mpr fun ⟨i, _, hEq⟩ ↦ Fin.castSucc_ne_last i hEq
  rw [hS_img, hf_img, delete_indep_iff, and_iff_left hdisj6]
  let G4 := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))
  let wK4 : Fin 6 → (Fin 4 → ZMod 2) :=
    ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1],
      ![1, 1, 0, 0], ![0, 1, 1, 0], ![1, 0, 1, 0]]
  have hwK4_eq : ∀ i : Fin 6, Matroid.graphIncVec G4 (k4Edge i) = wK4 i := by
    intro i; ext v
    have hlink : G4.IsLink (k4Edge i) (k4Ends i).1 (k4Ends i).2 := by
      fin_cases i <;> simp [G4, k4Edge, k4Ends]
    rw [Matroid.graphIncVec_of_isLink hlink]
    fin_cases i <;> fin_cases v <;> simp [k4Ends, wK4]
  have hrel_iff : ∀ c : Fin 6 → ZMod 2,
      (∑ i : Fin 6, c i • wK4 i = 0) ↔ (∑ i : Fin 6, c i • fanoVec i.castSucc = 0) := by decide
  have hsubG : k4Edge '' J ⊆ E(G4) := by
    rw [← Graph.cycleMatroid_ground]; exact (image_subset_range _ _).trans hk4_range.subset
  have hk4_indep :
      matroidK4.Indep (k4Edge '' J) ↔ LinearIndependent (ZMod 2) (fun i : J ↦ wK4 i.1) := by
    change G4.cycleMatroid.Indep (k4Edge '' J) ↔ _
    rw [Matroid.cycleMatroid_eq_vectorMatroid_zmod_two G4, vectorMatroid_indep_iff,
      and_iff_right hsubG]
    let eJ : J ≃ (k4Edge '' J) := hk4_inj.injOn.bijOn_image.equiv
    have hfun : (fun i : J ↦ wK4 i.1) =
        (fun x : ↑(k4Edge '' J) ↦ Matroid.graphIncVec G4 x.1) ∘ eJ :=
      funext fun ⟨i, _⟩ ↦ (hwK4_eq i).symm
    rw [hfun, linearIndependent_equiv eJ]
  have hfano_indep :
      fanoMatroid.Indep (Fin.castSucc '' J) ↔
        LinearIndependent (ZMod 2) (fun i : J ↦ fanoVec i.1.castSucc) := by
    rw [fanoMatroid_indep_iff]
    let eJ : J ≃ (Fin.castSucc '' J) := (Fin.castSucc_injective 6).injOn.bijOn_image.equiv
    exact (linearIndependent_equiv
      (f := fun x : ↑(Fin.castSucc '' J) ↦ fanoVec x.1) eJ).symm
  rw [hk4_indep, hfano_indep, linearIndependent_iff', linearIndependent_iff']
  have hext_sum : ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
      (u : Fin 6 → V) (s : Finset J) (g : J → ZMod 2),
      (∑ i : Fin 6, (if h : i ∈ J then (if (⟨i, h⟩ : J) ∈ s then g ⟨i, h⟩ else 0) else 0) • u i) =
        ∑ i ∈ s, g i • u i.1 := by
    intro V _ _ u s g
    let s' : Finset (Fin 6) := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have h1 :
        (∑ i ∈ s', (if h : i ∈ J then (if (⟨i, h⟩ : J) ∈ s then g ⟨i, h⟩ else 0) else 0) • u i) =
          ∑ i ∈ s, g i • u i.1 := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i hi ↦ ?_; simp [i.2, hi]
    rw [← h1]; refine (Finset.sum_subset (Finset.subset_univ s') fun i _ hi ↦ ?_).symm
    have hnot : ∀ h : i ∈ J, (⟨i, h⟩ : J) ∉ s := fun h hmem ↦
      hi (Finset.mem_map.mpr ⟨⟨i, h⟩, hmem, rfl⟩)
    by_cases h : i ∈ J <;> simp [h, hnot]
  refine ⟨fun h s g hg x hx ↦ h s g
      ((hext_sum wK4 s g).symm.trans
        ((hrel_iff _).mpr ((hext_sum (fun i ↦ fanoVec i.castSucc) s g).trans hg))) x hx,
    fun h s g hg x hx ↦ h s g
      ((hext_sum (fun i ↦ fanoVec i.castSucc) s g).symm.trans
        ((hrel_iff _).mp ((hext_sum wK4 s g).trans hg))) x hx⟩

/-- The cycle matroid $M(K_4)$ has `6` elements. -/
theorem matroidK4_ncard_ground : matroidK4.E.ncard = 6 := by
  obtain ⟨e⟩ := matroidK4_isIso_fanoMatroid_delete_six
  have hcard_eq : matroidK4.E.ncard = (fanoMatroid ＼ {(6 : Fin 7)}).E.ncard :=
    congrArg ENat.toNat (encard_congr e.toEquiv)
  rw [hcard_eq, delete_ground, fanoMatroid_ground]
  have hsum := ncard_union_eq disjoint_sdiff_right (finite_singleton (6 : Fin 7))
    (Set.toFinite (univ \ {(6 : Fin 7)}))
  rw [union_sdiff_cancel (subset_univ _), ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
    ncard_singleton] at hsum; omega

/-- The cycle matroid $M(K_4)$ has rank `3`. -/
theorem matroidK4_rank : matroidK4.rank = 3 := by
  obtain ⟨e⟩ := matroidK4_isIso_fanoMatroid_delete_six
  rw [e.rank_eq, ← rk_ground, delete_ground, delete_rk_eq,
    fanoMatroid_ground, show (univ \ {(6 : Fin 7)}) \ {(6 : Fin 7)} = univ \ {6} by tauto_set]
  have hcard : (univ \ {(6 : Fin 7)}).ncard = 6 := by
    have h1 := matroidK4_ncard_ground
    have h2 : matroidK4.E.ncard = (fanoMatroid ＼ {(6 : Fin 7)}).E.ncard :=
      congrArg ENat.toNat (encard_congr e.toEquiv)
    rwa [h2, delete_ground, fanoMatroid_ground] at h1
  exact le_antisymm (fanoMatroid_rank ▸ fanoMatroid.rk_le_rank _)
    (fanoMatroid_three_le_rk_of_four_le_ncard (by omega))

/-- The dual matroid $M(K_4)^*$ has rank `3`. -/
theorem matroidK4_dual_rank : matroidK4✶.rank = 3 := by
  have hsum := matroidK4.rank_add_dual_rank
  rw [matroidK4_rank, matroidK4_ncard_ground] at hsum; omega

/-- $M(K_4)$ is binary. -/
theorem isBinary_matroidK4 : matroidK4.IsBinary :=
  matroidK4_isIso_fanoMatroid_delete_six.isBinary_iff.mpr (isBinary_fanoMatroid.delete _)

/-- $M(K_4)$ is connected. -/
theorem matroidK4_connected : matroidK4.Connected := by
  rw [matroidK4_isIso_fanoMatroid_delete_six.connected_iff]
  have hcirc : ∀ (a b c : Fin 7), a ≠ b → a ≠ c → b ≠ c → a ≠ 6 → b ≠ 6 → c ≠ 6 →
      fanoVec a + fanoVec b + fanoVec c = 0 →
      (fanoMatroid ＼ {(6 : Fin 7)}).IsCircuit {a, b, c} := by
    intro a b c hab hac hbc ha6 hb6 hc6 hsum0
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, delete_ground,
      fanoMatroid_ground, delete_indep_iff]
    have hsub6 : ({a, b, c} : Set (Fin 7)) ⊆ univ \ {6} := by
      rintro x (rfl | rfl | rfl) <;> simp [ha6, hb6, hc6]
    refine ⟨⟨fun ⟨hI, _⟩ ↦ ?_, hsub6⟩, fun y hy ↦ ?_⟩
    · rw [fanoMatroid_indep_iff] at hI
      obtain ⟨h1, _, _⟩ := (linearIndependent_triple_iff hab hac hbc).mp hI 1 1 1
        (by simpa [one_smul] using hsum0)
      exact one_ne_zero h1
    · rw [delete_indep_iff]
      have hdiff2 : (({a, b, c} : Set (Fin 7)) \ {y}).ncard ≤ 2 := by
        have h3 : ({a, b, c} : Set (Fin 7)).ncard = 3 := by
          rw [ncard_insert_of_notMem (by simp [hab, hac]), ncard_pair hbc]
        have := ncard_sdiff_singleton_add_one hy (Set.toFinite _); omega
      exact ⟨fanoMatroid_indep_of_ncard_le_two hdiff2,
        disjoint_sdiff_left.mono_left (sdiff_subset.trans hsub6)⟩
  have hc013 := hcirc 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hc124 := hcirc 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hc025 := hcirc 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hrel0 : ∀ x ∈ (fanoMatroid ＼ {(6 : Fin 7)}).E,
      (fanoMatroid ＼ {(6 : Fin 7)}).CircuitRel 0 x := by
    intro x hx; rw [delete_ground, fanoMatroid_ground, mem_sdiff, mem_singleton_iff] at hx
    fin_cases x
    · exact circuitRel_refl (by simp [fanoMatroid_ground])
    · exact hc013.circuitRel (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _))
    · exact (hc013.circuitRel (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _))).trans
        (hc124.circuitRel (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _)))
    · exact hc013.circuitRel (mem_insert _ _)
        (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
    · exact (hc013.circuitRel (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _))).trans
        (hc124.circuitRel (mem_insert _ _)
          (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))))
    · exact hc025.circuitRel (mem_insert _ _)
        (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
    · exact (hx.2 rfl).elim
  exact connected_of_forall_circuitRel fun a ha b hb ↦ (hrel0 a ha).symm.trans (hrel0 b hb)

/-- $M(K_4)$ is paving. -/
theorem isPaving_matroidK4 : matroidK4.IsPaving := by
  obtain ⟨e⟩ := matroidK4_isIso_fanoMatroid_delete_six
  rw [isPaving_iff_forall_indep]; intro I hIE hlt
  rw [← matroidK4.cast_rank_eq, matroidK4_rank, ← (matroidK4.set_finite I hIE).cast_ncard_eq] at hlt
  have hle2 : I.ncard ≤ 2 := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
  rw [← e.indep_image_iff hIE, delete_indep_iff]
  exact ⟨fanoMatroid_indep_of_ncard_le_two (by rwa [e.ncard_image hIE]),
    disjoint_sdiff_left.mono_left (e.image_subset_ground I)⟩

/-- $M(K_4)$ is sparse paving (self-dual paving of rank and corank `3`). -/
theorem isSparsePaving_matroidK4 : IsSparsePaving matroidK4 := by
  refine ⟨isPaving_matroidK4, ?_⟩
  obtain ⟨e⟩ := matroidK4_isIso_fanoMatroid_delete_six
  rw [isPaving_iff_forall_indep]; intro I hIE hlt
  rw [← matroidK4✶.cast_rank_eq, matroidK4_dual_rank,
    ← (matroidK4✶.set_finite I hIE).cast_ncard_eq] at hlt
  have hle2 : I.ncard ≤ 2 := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
  rw [dual_ground] at hIE
  have hcompl4 : 4 ≤ (matroidK4.E \ I).ncard := by
    have hsum := ncard_sdiff_add_ncard_of_subset hIE matroidK4.ground_finite
    rw [matroidK4_ncard_ground] at hsum; omega
  have hrk3 : matroidK4.rk (matroidK4.E \ I) = 3 := by
    rw [← e.rk_image sdiff_subset, delete_rk_eq]
    have hsub : e.image (matroidK4.E \ I) \ {(6 : Fin 7)} = e.image (matroidK4.E \ I) :=
      sdiff_eq_left.mpr (disjoint_sdiff_left.mono_left (e.image_subset_ground _))
    rw [hsub]
    refine le_antisymm (fanoMatroid_rank ▸ fanoMatroid.rk_le_rank _)
      (fanoMatroid_three_le_rk_of_four_le_ncard ?_)
    rwa [e.ncard_image sdiff_subset]
  obtain ⟨B, hB⟩ := matroidK4.exists_isBasis (matroidK4.E \ I)
  have hBbase : matroidK4.IsBase B := hB.indep.isBase_of_eRk_ge (Set.toFinite B)
    (by rw [hB.eRk_eq_eRk, ← cast_rk_eq (matroidK4.isRkFinite_set _), hrk3,
      ← matroidK4.cast_rank_eq, matroidK4_rank])
  change matroidK4.Coindep I
  rw [coindep_iff_exists]; exact ⟨B, hBbase, hB.subset⟩

/-- $M(K_4)$ is elementary split. -/
theorem isElementarySplit_matroidK4 : IsElementarySplit matroidK4 :=
  isPaving_isElementarySplit isPaving_matroidK4

end SparsePavingFanoK4

end Papers.arxiv_2202_04371
