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

public import PaperLib.Combinatorics.Matroid.Paving
public import PaperLib.Combinatorics.StructuralDecomposition.TutteExcludedMinor

/-!
# Uniform Matroids, Connected Deletion-Contraction, Nearly-Closed Classes, and the Rank-2 Wheel

This module formalizes the structural minor preliminaries from Section 2 of Bérczi, Király,
Schwarcz, Yamaguchi, and Yokoi ("Hypergraph characterization of split matroids",
`arXiv:2202.04371`): the uniformity predicate `IsUniform` and uniform minor criterion, Oxley's
connected deletion-contraction theorem, minor-closedness of nearly-$\mathcal{M}$ matroid classes,
direct-sum isomorphism and minor-composition helpers, and the rank-2 wheel $M(\mathcal{W}_2)$
together with the Gershkoff–Oxley theorem that every finite connected non-uniform matroid contains
$M(\mathcal{W}_2)$ as an isomorphic minor.

## Main declarations

- Uniform matroids: `IsUniform`, `isUniform_def`, `isUniform_iff_exists_unifOn`,
  `isUniform_unifOn`, `isUniform_unif`, `isUniform_of_rank_eq_zero`,
  `isUniform_of_rank_eq_ncard`, `IsUniform.dual`, `IsUniform.iso`, `iso_isUniform_iff`,
  `isIso_isUniform_iff`, `IsUniform.restrict`, `IsUniform.delete`, `IsUniform.contract`,
  `IsUniform.isMinor`, `isUniform_of_connected_ncard_le_three`, `IsUniform.isIso_unif`.
- Uniform minor characterization: `unif_hasIsoMinor_unif_iff`, `unif_hasIsoMinor_unif_two_four_iff`.
- Connected deletion-contraction: `connected_contractElem_or_deleteElem_connected`.
- Minor-closed and nearly-closed classes: `IsMinorClosedOn`, `isMinorClosedOn_def`, `IsNearlyOn`,
  `isNearlyOn_def`, `IsMinorClosedOn.isNearlyOn`, `IsIsoMinorClosed`, `isIsoMinorClosed_def`,
  `IsNearly`, `isNearly_def`, `IsIsoMinorClosed.isNearly`.
- Direct-sum and minor composition helpers: `sum_dual`, `disjointSumIsoSum`, `iso_sum`,
  `sumCommIso`, `sumAssocIso`, `hasIsoMinor_sum`, `isSeparator_hasIsoMinor_sum`,
  `hasIsoMinor_unif_one_two_of_loopless_coloopless`, `hasIsoMinor_unif_zero_one_of_isLoop`,
  `hasIsoMinor_unif_one_one_of_isColoop`.
- Rank-2 wheel $M(\mathcal{W}_2)$: `wheelTwo`, `wheelTwo_ground`, `wheelTwo_indep_iff`,
  `wheelTwo_rank`, `wheelTwo_connected`, `wheelTwo_not_isUniform`, `wheelTwo_isIso_dual`,
  `wheelTwo_contract_zero_isIso`, `wheelTwo_delete_two_isIso`, `wheelTwo_hasIsoMinor_u12_u11`,
  `wheelTwo_hasIsoMinor_u01_u12`, `isIso_wheelTwo_of_rank_two_four_elem`,
  `connected_hasIsoMinor_wheelTwo_of_not_isUniform`.

## Source correspondence

In `split.tex`:

- Section 2 uniform minor characterization: `IsUniform`, `unif_hasIsoMinor_unif_iff`,
  `unif_hasIsoMinor_unif_two_four_iff`.
- : `connected_contractElem_or_deleteElem_connected`.
- : `IsMinorClosedOn`, `IsNearlyOn`, `IsMinorClosedOn.isNearlyOn`,
  `IsIsoMinorClosed`, `IsNearly`, `IsIsoMinorClosed.isNearly`.
- : `wheelTwo`, `isIso_wheelTwo_of_rank_two_four_elem`,
  `connected_hasIsoMinor_wheelTwo_of_not_isUniform`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04371

open Set Function Matroid

/-! ### 1. Uniformity Predicate (`IsUniform`) -/

section Uniformity

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- A matroid `M` is *uniform* if it equals `unifOn M.E M.rank`. -/
def IsUniform (M : Matroid α) : Prop := M = unifOn M.E M.rank

/-- Unfolded definition of `IsUniform`. -/
lemma isUniform_def (M : Matroid α) : IsUniform M ↔ M = unifOn M.E M.rank := Iff.rfl

/-- Every uniform matroid `unifOn E k` satisfies `IsUniform`. -/
theorem isUniform_unifOn (E : Set α) (k : ℕ) : IsUniform (unifOn E k) := by
  rw [isUniform_def, unifOn_ground]; refine ext_indep rfl fun I (hIE : I ⊆ E) ↦ ?_
  rw [unifOn_indep_iff, unifOn_indep_iff, and_iff_right hIE, and_iff_right hIE, cast_rank_eq,
    unifOn_eRank_eq, le_min_iff, and_iff_right (encard_mono hIE)]

/-- Every canonical uniform matroid `unif k n` satisfies `IsUniform`. -/
theorem isUniform_unif (k n : ℕ) : IsUniform (unif k n) := isUniform_unifOn univ k

/-- A matroid `M` is uniform if and only if `M = unifOn M.E k` for some `k : ℕ`. -/
theorem isUniform_iff_exists_unifOn : IsUniform M ↔ ∃ k, M = unifOn M.E k :=
  ⟨fun h ↦ ⟨M.rank, h⟩, fun ⟨k, hk⟩ ↦ hk ▸ isUniform_unifOn M.E k⟩

/-- Every finite matroid of rank `0` is uniform. -/
theorem isUniform_of_rank_eq_zero [M.Finite] (h : M.rank = 0) : IsUniform M := by
  rw [isUniform_def, h]; refine ext_indep rfl fun I hIE ↦ ?_
  rw [unifOn_indep_iff, and_iff_right hIE, Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero]
  refine ⟨fun hI ↦ (ncard_eq_zero (M.set_finite I hIE)).mp ?_, fun h0 ↦ h0 ▸ M.empty_indep⟩
  have hle := M.rk_le_rank I; rw [hI.rk_eq_ncard, h] at hle; omega

/-- Every finite matroid whose rank equals the cardinality of its ground set is uniform. -/
theorem isUniform_of_rank_eq_ncard [M.Finite] (h : M.rank = M.E.ncard) : IsUniform M := by
  rw [isUniform_def]
  have hEind : M.Indep M.E := by
    rw [← nullity_eq_zero_iff_indep Subset.rfl M.ground_finite, nullity_def, inter_self, rk_ground,
      h, Nat.sub_self]
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [unifOn_indep_iff, and_iff_right hIE]
  exact ⟨fun _ ↦ h.symm ▸ M.ground_finite.cast_ncard_eq ▸ encard_mono hIE, fun _ ↦ hEind.subset hIE⟩

/-- Duality preserves uniformity on finite matroids. -/
theorem IsUniform.dual [M.Finite] (h : IsUniform M) : IsUniform M✶ := by
  have hsum : M.rank + M✶.rank = M.E.ncard := M.rank_add_dual_rank
  rw [isUniform_def, dual_ground]; conv_lhs => rw [(isUniform_def M).mp h]
  rw [unifOn_dual_eq M.ground_finite (by omega)]; congr 1; omega

/-- Bundled matroid isomorphisms preserve uniformity. -/
theorem IsUniform.iso (h : IsUniform M) (e : M.Iso N) : IsUniform N := by
  rw [isUniform_def]; refine ext_indep rfl fun I hIE ↦ ?_
  have h1 : ∀ J ⊆ M.E, M.Indep J ↔ J.encard ≤ M.rank := fun J hJE ↦ by
    conv_lhs => rw [(isUniform_def M).mp h]
    rw [unifOn_indep_iff, and_iff_right hJE]
  rw [unifOn_indep_iff, and_iff_right hIE, ← e.symm.indep_image_iff hIE,
    h1 _ (e.symm.image_subset_ground I), e.symm.encard_image hIE, e.rank_eq]

/-- Bundled matroid isomorphisms reflect and preserve uniformity. -/
theorem iso_isUniform_iff (e : M.Iso N) : IsUniform M ↔ IsUniform N :=
  ⟨fun h ↦ h.iso e, fun h ↦ h.iso e.symm⟩

/-- Isomorphic matroids are simultaneously uniform or non-uniform. -/
theorem isIso_isUniform_iff (h : M.IsIso N) : IsUniform M ↔ IsUniform N :=
  let ⟨e⟩ := h; iso_isUniform_iff e

/-- Restricting a uniform matroid to a subset of its ground set yields a uniform matroid. -/
theorem IsUniform.restrict (h : IsUniform M) {S : Set α} (hS : S ⊆ M.E) : IsUniform (M ↾ S) := by
  have hEq : M ↾ S = unifOn S M.rank := by
    refine ext_indep rfl fun I (hIS : I ⊆ S) ↦ ?_
    rw [restrict_indep_iff, unifOn_indep_iff, and_iff_left hIS, and_iff_right hIS]
    conv_lhs => rw [(isUniform_def M).mp h]
    rw [unifOn_indep_iff, and_iff_right (hIS.trans hS)]
  rw [hEq]; exact isUniform_unifOn S M.rank

/-- Deleting any subset from a uniform matroid yields a uniform matroid. -/
theorem IsUniform.delete (h : IsUniform M) (D : Set α) : IsUniform (M ＼ D) :=
  delete_eq_restrict M D ▸ h.restrict sdiff_subset

/-- Contracting any subset from a finite uniform matroid yields a uniform matroid. -/
theorem IsUniform.contract [M.Finite] (h : IsUniform M) (C : Set α) : IsUniform (M ／ C) := by
  rw [← dual_delete_dual]; exact (h.dual.delete C).dual

/-- Every minor of a finite uniform matroid is uniform. -/
theorem IsUniform.isMinor [M.Finite] {N : Matroid α} (h : IsUniform M) (hNM : N ≤m M) :
    IsUniform N := by
  obtain ⟨C, D, -, -, -, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  exact (h.contract C).delete D

private lemma connected_not_isLoop_of_two_le_ncard [M.Connected]
    (hcard : 2 ≤ M.E.ncard) {e : α} : ¬ M.IsLoop e := fun h ↦ by
  rw [h.eq_singleton_of_connected, ncard_singleton] at hcard; omega

private lemma connected_not_isColoop_of_two_le_ncard [M.Connected]
    (hcard : 2 ≤ M.E.ncard) {e : α} : ¬ M.IsColoop e := fun h ↦ by
  rw [h.eq_singleton_of_connected, ncard_singleton] at hcard; omega

/-- Every finite connected matroid on at most `3` elements is uniform. -/
theorem isUniform_of_connected_ncard_le_three [M.Finite] [M.Connected]
    (h : M.E.ncard ≤ 3) : IsUniform M := by
  have hle : M.rank ≤ M.E.ncard := by have := M.rank_add_dual_rank; omega
  by_cases hr0 : M.rank = 0; · exact isUniform_of_rank_eq_zero hr0
  by_cases hre : M.rank = M.E.ncard; · exact isUniform_of_rank_eq_ncard hre
  have h2 : 2 ≤ M.E.ncard := by omega
  by_cases hr1 : M.rank = 1
  · rw [isUniform_def, hr1]
    exact eq_unifOn_of_loopless_rank_eq_one (fun _ _ ↦ connected_not_isLoop_of_two_le_ncard h2) hr1
  · rw [isUniform_def]
    exact eq_unifOn_of_coloopless_rank_eq_sub_one
      (fun _ _ ↦ connected_not_isColoop_of_two_le_ncard h2) (by omega)

private lemma unifOn_isIso_unif {E : Set α} (hE : E.Finite) (k : ℕ) :
    (unifOn E k).IsIso (unif k E.ncard) := by
  classical
  have : Fintype E := hE.fintype
  let g : E ≃ Fin E.ncard := Fintype.equivFinOfCardEq
    (by rw [ncard_eq_toFinset_card E hE, Set.Finite.card_toFinset])
  let f : (unifOn E k).E ≃ (unif k E.ncard).E := g.trans (Equiv.Set.univ (Fin E.ncard)).symm
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  have hsub : ((↑) '' I : Set α) ⊆ E := by rintro a ⟨⟨a, ha⟩, _, rfl⟩; exact ha
  rw [unifOn_indep_iff, unif_indep_iff, and_iff_right hsub, Subtype.val_injective.encard_image,
    Subtype.val_injective.encard_image, f.injective.encard_image]

/-- Every finite uniform matroid `M` is isomorphic to `unif M.rank M.E.ncard`. -/
theorem IsUniform.isIso_unif [M.Finite] (h : IsUniform M) : M.IsIso (unif M.rank M.E.ncard) := by
  conv_lhs => rw [(isUniform_def M).mp h]
  exact unifOn_isIso_unif M.ground_finite M.rank

end Uniformity

/-! ### 2. Uniform Minor Characterization -/

section UniformMinors

private lemma isMinor_rank_le {α : Type*} {M N : Matroid α} [M.Finite] (h : N ≤m M) :
    N.rank ≤ M.rank := by
  obtain ⟨C, D, -, -, -, rfl⟩ := h.exists_eq_contract_delete_disjoint
  have h1 : (M ／ C ＼ D).rank ≤ (M ／ C).rank := by
    rw [← rk_ground, delete_rk_eq]; exact (M ／ C).rk_le_rank _
  have h2 := M.contract_rk_add_rk_eq C (M ／ C).E; rw [rk_ground] at h2
  have h3 := M.rk_le_rank ((M ／ C).E ∪ C); omega

private lemma isMinor_dual {α : Type*} {M N : Matroid α} (h : N ≤m M) : N✶ ≤m M✶ := by
  obtain ⟨C, D, -, -, hCD, rfl⟩ := h.exists_eq_contract_delete_disjoint
  rw [dual_contract_delete, ← contract_delete_comm _ hCD.symm]; exact contract_delete_isMinor _ _ _

private lemma unif_hasIsoMinor_add_right (k l d : ℕ) : (unif k (l + d)).HasIsoMinor (unif k l) := by
  induction d with
  | zero => exact hasIsoMinor_refl _
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact HasIsoMinor.trans
      ⟨(unif k (l + d + 1)) ＼ {0}, ⟨∅, {0}, by simp⟩, unif_deleteElem_isIso k (l + d) 0⟩ ih

private lemma unif_hasIsoMinor_add_both (k l c : ℕ) :
    (unif (k + c) (l + c)).HasIsoMinor (unif k l) := by
  induction c with
  | zero => exact hasIsoMinor_refl _
  | succ c ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact HasIsoMinor.trans
      ⟨(unif (k + c + 1) (l + c + 1)) ／ {0}, ⟨{0}, ∅, by simp⟩,
        unif_contractElem_isIso (k + c) (l + c) 0⟩ ih

/-- Characterization of uniform minors of uniform matroids: for `k' ≤ l'` and `k ≤ l`,
`unif k l` has `unif k' l'` as an isomorphic minor if and only if `k' ≤ k` and `k + l' ≤ l + k'`
(the subtraction-free form of `k - k' ≤ l - l'` with `l' ≤ l`). -/
theorem unif_hasIsoMinor_unif_iff {k' l' k l : ℕ} (h' : k' ≤ l') (h : k ≤ l) :
    (unif k l).HasIsoMinor (unif k' l') ↔ k' ≤ k ∧ k + l' ≤ l + k' := by
  refine ⟨fun ⟨M', hM', ⟨e⟩⟩ ↦ ?_, fun ⟨hk, hkl⟩ ↦ ?_⟩
  · have : M'.Finite := ⟨(unif k l).set_finite M'.E hM'.subset⟩
    have hrk : M'.rank ≤ (unif k l).rank := isMinor_rank_le hM'
    have hdrk : M'✶.rank ≤ (unif k l)✶.rank := isMinor_rank_le (isMinor_dual hM')
    rw [e.rank_eq, unif_rank_eq, unif_rank_eq, min_eq_right h', min_eq_right h] at hrk
    rw [e.dual.rank_eq, unif_dual_eq h', unif_dual_eq h, unif_rank_eq, unif_rank_eq,
      min_eq_right (Nat.sub_le l' k'), min_eq_right (Nat.sub_le l k)] at hdrk
    omega
  · set c := k - k'; set d := (l + k') - (k + l')
    rw [show k = k' + c by omega, show l = (l' + d) + c by omega]
    exact (unif_hasIsoMinor_add_both k' (l' + d) c).trans (unif_hasIsoMinor_add_right k' l' d)

/-- Specialization of `unif_hasIsoMinor_unif_iff` to $U_{2,4}$: for `k ≤ l`, `unif k l` has a
`unif 2 4`-minor if and only if `2 ≤ k` and `k + 2 ≤ l`. -/
theorem unif_hasIsoMinor_unif_two_four_iff {k l : ℕ} (h : k ≤ l) :
    (unif k l).HasIsoMinor (unif 2 4) ↔ 2 ≤ k ∧ k + 2 ≤ l := by
  rw [unif_hasIsoMinor_unif_iff (by omega : 2 ≤ 4) h]; omega

end UniformMinors

/-! ### 3. Connected Deletion-Contraction (Oxley Theorem 4.3.1) -/

section ConnectedDeletionContraction
variable {α : Type*} {M : Matroid α}

private lemma union_insert_eq_sdiff_inter {E A B C D : Set α} {e : α} (he : e ∈ E)
    (hAE : A ⊆ E \ {e}) (hCE : C ⊆ E \ {e}) (hAB_u : A ∪ B = E \ {e}) (hAB_d : Disjoint A B)
    (hCD_u : C ∪ D = E \ {e}) (hCD_d : Disjoint C D) : A ∪ insert e C = E \ (B ∩ D) := by
  have heB : e ∉ B := fun h ↦ (hAB_u ▸ Or.inr h : e ∈ E \ {e}).2 rfl
  ext x; simp only [mem_union, mem_insert_iff, mem_sdiff, mem_inter_iff]
  refine ⟨fun h ↦ h.elim (fun hxA ↦ ⟨(hAE hxA).1, fun h ↦ hAB_d.notMem_of_mem_left hxA h.1⟩)
      (fun h ↦ h.elim (fun hxe ↦ ⟨hxe ▸ he, fun h ↦ heB (hxe ▸ h.1)⟩)
        (fun hxC ↦ ⟨(hCE hxC).1, fun h ↦ hCD_d.notMem_of_mem_left hxC h.2⟩)),
    fun ⟨hxE, hxBD⟩ ↦ ?_⟩
  by_cases hxe : x = e; · exact Or.inr (Or.inl hxe)
  exact (hAB_u.symm ▸ ⟨hxE, hxe⟩ : x ∈ A ∪ B).elim Or.inl fun hxB ↦
    (hCD_u.symm ▸ ⟨hxE, hxe⟩ : x ∈ C ∪ D).elim (fun hxC ↦ Or.inr (Or.inr hxC))
      (fun hxD ↦ False.elim (hxBD ⟨hxB, hxD⟩))

private lemma rk_submod_contradiction [M.Finite] [M.Connected] {e : α} (he : e ∈ M.E)
    {A B C D : Set α}
    (hAE : A ⊆ M.E \ {e}) (hBE : B ⊆ M.E \ {e}) (hCE : C ⊆ M.E \ {e}) (hDE : D ⊆ M.E \ {e})
    (hAB_u : A ∪ B = M.E \ {e}) (hAB_d : Disjoint A B)
    (hCD_u : C ∪ D = M.E \ {e}) (hCD_d : Disjoint C D)
    (hrkAB : M.rk A + M.rk B = M.rank)
    (hrkCD : M.rk (insert e C) + M.rk (insert e D) = M.rank + 1)
    (hAC : (A ∩ C).Nonempty) (hBD : (B ∩ D).Nonempty) : False := by
  have heA : e ∉ A := fun h ↦ (hAE h).2 rfl; have heB : e ∉ B := fun h ↦ (hBE h).2 rfl
  have hsub1 := M.rk_submod A (insert e C); have hsub2 := M.rk_submod B (insert e D)
  rw [inter_insert_of_notMem heA,
    union_insert_eq_sdiff_inter he hAE hCE hAB_u hAB_d hCD_u hCD_d] at hsub1
  rw [inter_insert_of_notMem heB, union_insert_eq_sdiff_inter he hBE hDE (union_comm B A ▸ hAB_u)
    hAB_d.symm (union_comm D C ▸ hCD_u) hCD_d.symm] at hsub2
  have hconn := connected_iff_forall_tutteConn_pos.mp (inferInstance : M.Connected)
  have hpos1 := hconn (inter_subset_left.trans (hAE.trans sdiff_subset)) hAC ⟨e, he, (heA ·.1)⟩
  have hpos2 := hconn (inter_subset_left.trans (hBE.trans sdiff_subset)) hBD ⟨e, he, (heB ·.1)⟩
  have ht1 := M.tutteConn_add_rank (A ∩ C); have ht2 := M.tutteConn_add_rank (B ∩ D); omega

/-- For any `e ∈ M.E` in a finite connected matroid `M`, `M ／ {e}` or `M ＼ {e}` is connected. -/
theorem connected_contractElem_or_deleteElem_connected [M.Finite] [M.Connected]
    {e : α} (he : e ∈ M.E) : (M ／ {e}).Connected ∨ (M ＼ {e}).Connected := by
  by_cases hcard : M.E.ncard ≤ 1
  · right
    have hE_eq := Set.Subsingleton.eq_singleton_of_mem ((ncard_le_one M.ground_finite).mp hcard) he
    exact connected_of_subsingleton_ground (by rw [delete_ground, hE_eq, Set.sdiff_self]; simp)
  have h2 : 2 ≤ M.E.ncard := by omega
  have he_nl : M.IsNonloop e :=
    (isNonloop_iff_notMem_loops he).mpr (connected_not_isLoop_of_two_le_ncard h2)
  have he_nco : ¬ M.IsColoop e := connected_not_isColoop_of_two_le_ncard h2
  by_contra hnot; push Not at hnot; obtain ⟨hnc, hnd⟩ := hnot
  rw [connected_iff] at hnd hnc; push Not at hnd hnc
  obtain ⟨A, hAsep, hAne, hAneE⟩ := hnd; obtain ⟨C, hCsep, hCne, hCneE⟩ := hnc
  set B : Set α := (M.E \ {e}) \ A; set D : Set α := (M.E \ {e}) \ C
  have hAE : A ⊆ M.E \ {e} := by simpa [delete_ground] using hAsep.subset_ground
  have hCE : C ⊆ M.E \ {e} := by simpa [contract_ground] using hCsep.subset_ground
  have hAB_u : A ∪ B = M.E \ {e} := union_sdiff_cancel hAE
  have hCD_u : C ∪ D = M.E \ {e} := union_sdiff_cancel hCE
  have hBne : B.Nonempty :=
    sdiff_nonempty.mpr fun hsub ↦ hAneE (by rw [delete_ground]; exact Subset.antisymm hAE hsub)
  have hDne : D.Nonempty :=
    sdiff_nonempty.mpr fun hsub ↦ hCneE (by rw [contract_ground]; exact Subset.antisymm hCE hsub)
  have hrkAB : M.rk A + M.rk B = M.rank := by
    have hsep := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hAsep).2
    rw [delete_ground, delete_rk_eq, delete_rk_eq, deleteElem_rank_eq_of_not_isColoop he_nco,
      sdiff_eq_left.mpr (disjoint_singleton_right.mpr fun h ↦ (hAE h).2 rfl),
      sdiff_eq_left.mpr (disjoint_singleton_right.mpr fun (h : e ∈ B) ↦ h.1.2 rfl)] at hsep
    exact hsep
  have hrkCD : M.rk (insert e C) + M.rk (insert e D) = M.rank + 1 := by
    have hsep := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hCsep).2
    rw [contract_ground] at hsep
    change (M ／ {e}).rk C + (M ／ {e}).rk D = (M ／ {e}).rank at hsep
    have h1 := M.contract_rk_add_rk_eq {e} C; have h2' := M.contract_rk_add_rk_eq {e} D
    have hre : M.rk {e} = 1 := by rw [he_nl.indep.rk_eq_ncard, ncard_singleton]
    have hcrk := he_nl.contractElem_rank_add_one_eq
    rw [hre, union_singleton] at h1 h2'; omega
  by_cases hpair : (A ∩ C).Nonempty ∧ (B ∩ D).Nonempty
  · exact rk_submod_contradiction he hAE sdiff_subset hCE sdiff_subset hAB_u disjoint_sdiff_right
      hCD_u disjoint_sdiff_right hrkAB hrkCD hpair.1 hpair.2
  · rw [not_and_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hpair
    have hpair' : (A ∩ D).Nonempty ∧ (B ∩ C).Nonempty := hpair.elim
      (fun hAC0 ↦ ⟨hAne.mono (subset_inter Subset.rfl fun x hxA ↦
          ⟨hAE hxA, fun hxC ↦ notMem_empty x (hAC0 ▸ ⟨hxA, hxC⟩)⟩),
        hCne.mono (subset_inter (fun x hxC ↦
          ⟨hCE hxC, fun hxA ↦ notMem_empty x (hAC0 ▸ ⟨hxA, hxC⟩)⟩) Subset.rfl)⟩)
      (fun hBD0 ↦ ⟨hDne.mono (subset_inter (fun x hxD ↦
          (hAB_u.symm ▸ hxD.1).resolve_right fun hxB ↦ notMem_empty x (hBD0 ▸ ⟨hxB, hxD⟩))
          Subset.rfl),
        hBne.mono (subset_inter Subset.rfl fun x hxB ↦
          (hCD_u.symm ▸ hxB.1).resolve_right fun hxD ↦ notMem_empty x (hBD0 ▸ ⟨hxB, hxD⟩))⟩)
    exact rk_submod_contradiction he hAE sdiff_subset sdiff_subset hCE hAB_u disjoint_sdiff_right
      (union_comm D C ▸ hCD_u) disjoint_sdiff_right.symm hrkAB
      (add_comm (M.rk (insert e D)) (M.rk (insert e C)) ▸ hrkCD) hpair'.1 hpair'.2

end ConnectedDeletionContraction

/-! ### 4. Minor-Closed Classes and Nearly-$\mathcal{M}$ Matroids -/

section NearlyMinorClosed

universe u

/-- A predicate `P : Matroid α → Prop` on matroids over a fixed type `α` is *minor-closed* if
every minor `N ≤m M` of a matroid satisfying `P` also satisfies `P`. -/
def IsMinorClosedOn {α : Type*} (P : Matroid α → Prop) : Prop :=
  ∀ ⦃M N : Matroid α⦄, P M → N ≤m M → P N

/-- Unfolded definition of `IsMinorClosedOn`. -/
lemma isMinorClosedOn_def {α : Type*} (P : Matroid α → Prop) :
    IsMinorClosedOn P ↔ ∀ ⦃M N : Matroid α⦄, P M → N ≤m M → P N := Iff.rfl

/-- A matroid `M : Matroid α` is *nearly-`P`* (`IsNearlyOn P M`) if for every element `e ∈ M.E`,
either `M ／ {e}` or `M ＼ {e}` satisfies `P`. -/
def IsNearlyOn {α : Type*} (P : Matroid α → Prop) (M : Matroid α) : Prop :=
  ∀ e ∈ M.E, P (M ／ {e}) ∨ P (M ＼ {e})

/-- Unfolded definition of `IsNearlyOn`. -/
lemma isNearlyOn_def {α : Type*} (P : Matroid α → Prop) (M : Matroid α) :
    IsNearlyOn P M ↔ ∀ e ∈ M.E, P (M ／ {e}) ∨ P (M ＼ {e}) := Iff.rfl

/-- If `P : Matroid α → Prop` is minor-closed, then `IsNearlyOn P` is also minor-closed. -/
theorem IsMinorClosedOn.isNearlyOn {α : Type*} {P : Matroid α → Prop}
    (hP : IsMinorClosedOn P) : IsMinorClosedOn (IsNearlyOn P) := by
  intro M N hM hNM e heN
  obtain ⟨C, D, -, -, -, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  have heM : e ∈ M.E := hNM.subset heN
  have heC : e ∉ C := by rw [delete_ground, contract_ground] at heN; exact heN.1.2
  have heD : e ∉ D := by rw [delete_ground] at heN; exact heN.2
  rcases hM e heM with hc | hd
  · refine Or.inl (hP hc ?_)
    rw [← contract_delete_comm (M ／ C) (disjoint_singleton_left.mpr heD), contract_comm M C {e}]
    exact contract_delete_isMinor (M ／ {e}) C D
  · refine Or.inr (hP hd ?_)
    rw [delete_comm (M ／ C) D {e}, contract_delete_comm M (disjoint_singleton_right.mpr heC)]
    exact contract_delete_isMinor (M ＼ {e}) C D

/-- A universe-polymorphic matroid class `P` is *isomorphic-minor-closed* under `HasIsoMinor`. -/
def IsIsoMinorClosed (P : ∀ {γ : Type u}, Matroid γ → Prop) : Prop :=
  ∀ {α β : Type u} {M : Matroid α} {N : Matroid β}, P M → M.HasIsoMinor N → P N

/-- Unfolded definition of `IsIsoMinorClosed`. -/
lemma isIsoMinorClosed_def (P : ∀ {γ : Type u}, Matroid γ → Prop) :
    IsIsoMinorClosed P ↔
      ∀ {α β : Type u} {M : Matroid α} {N : Matroid β}, P M → M.HasIsoMinor N → P N := Iff.rfl

/-- A matroid `M` is *nearly-`P`* with respect to a universe-polymorphic class `P` if for every
`e ∈ M.E`, either `M ／ {e}` or `M ＼ {e}` satisfies `P`. -/
def IsNearly (P : ∀ {γ : Type u}, Matroid γ → Prop) {α : Type u} (M : Matroid α) : Prop :=
  ∀ e ∈ M.E, P (M ／ {e}) ∨ P (M ＼ {e})

/-- Unfolded definition of `IsNearly`. -/
lemma isNearly_def (P : ∀ {γ : Type u}, Matroid γ → Prop) {α : Type u} (M : Matroid α) :
    IsNearly P M ↔ ∀ e ∈ M.E, P (M ／ {e}) ∨ P (M ＼ {e}) := Iff.rfl

private lemma iso_image_singleton_eq {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {x : α} (hx : x ∈ M.E) : e.image {x} = {(e.toEquiv ⟨x, hx⟩ : β)} := by
  ext y; simp only [Iso.image_def, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, _, rfl, hab⟩, rfl⟩ ↦ congr_arg Subtype.val hab.symm,
    fun h ↦ h ▸ ⟨_, (e.toEquiv ⟨x, hx⟩).2, ⟨x, hx, rfl, rfl⟩, rfl⟩⟩

/-- If a universe-polymorphic class `P` is closed under isomorphic minors, then `IsNearly P` is
also closed under isomorphic minors. -/
theorem IsIsoMinorClosed.isNearly {P : ∀ {γ : Type u}, Matroid γ → Prop}
    (hP : IsIsoMinorClosed P) : IsIsoMinorClosed (IsNearly P) := by
  intro α β M N hM ⟨M', hM'M, ⟨eIso⟩⟩ f hfN
  have hPα : IsMinorClosedOn (P (γ := α)) := fun _ _ h hmin ↦ hP h hmin.hasIsoMinor
  have hM' : IsNearly P M' := hPα.isNearlyOn hM hM'M
  let x : M'.E := eIso.toEquiv.symm ⟨f, hfN⟩
  have himg : eIso.image {x.1} = {f} := by rw [iso_image_singleton_eq eIso x.2]; simp [x]
  have hxsub : ({x.1} : Set α) ⊆ M'.E := singleton_subset_iff.mpr x.2
  exact (hM' x.1 x.2).imp
    (fun hc ↦ hP hc (IsIso.hasIsoMinor ⟨by simpa [himg] using eIso.contract hxsub⟩))
    (fun hd ↦ hP hd (IsIso.hasIsoMinor ⟨by simpa [himg] using eIso.delete hxsub⟩))

end NearlyMinorClosed

/-! ### 5. Direct Sum and Minor Composition Helpers -/

section DirectSumMinors

variable {α β γ δ : Type*}

/-- Whitney duality distributes over `Matroid.sum`: `(M.sum N)✶ = M✶.sum N✶`. -/
theorem sum_dual (M : Matroid α) (N : Matroid β) : (M.sum N)✶ = M✶.sum N✶ := by
  refine ext_isBase (by simp) fun B hB ↦ ?_
  rw [dual_ground, sum_ground] at hB
  rw [dual_isBase_iff (by simpa [sum_ground] using hB), sum_isBase_iff, sum_isBase_iff]
  have hB1 : Sum.inl ⁻¹' B ⊆ M.E := fun a ha ↦ (hB ha).elim (fun ⟨_, hx, h⟩ ↦ Sum.inl.inj h ▸ hx)
    (fun ⟨_, _, h⟩ ↦ absurd h (by simp))
  have hB2 : Sum.inr ⁻¹' B ⊆ N.E := fun b hb ↦ (hB hb).elim (fun ⟨_, _, h⟩ ↦ absurd h (by simp))
    (fun ⟨_, hy, h⟩ ↦ Sum.inr.inj h ▸ hy)
  rw [show Sum.inl ⁻¹' ((M.sum N).E \ B) = M.E \ (Sum.inl ⁻¹' B) by ext a; simp [sum_ground],
    show Sum.inr ⁻¹' ((M.sum N).E \ B) = N.E \ (Sum.inr ⁻¹' B) by ext b; simp [sum_ground],
    dual_isBase_iff hB1, dual_isBase_iff hB2]

private lemma sum_delete (M : Matroid α) (N : Matroid β) (D₁ : Set α) (D₂ : Set β) :
    (M.sum N) ＼ (Sum.inl '' D₁ ∪ Sum.inr '' D₂) = (M ＼ D₁).sum (N ＼ D₂) := by
  refine ext_indep (by ext x; cases x <;> simp) fun I _ ↦ ?_
  rw [delete_indep_iff, sum_indep_iff, sum_indep_iff, delete_indep_iff, delete_indep_iff]
  have hdj : Disjoint I (Sum.inl '' D₁ ∪ Sum.inr '' D₂) ↔
      Disjoint (Sum.inl ⁻¹' I) D₁ ∧ Disjoint (Sum.inr ⁻¹' I) D₂ := by
    simp only [disjoint_left, mem_union, mem_image, mem_preimage]
    exact ⟨fun h ↦ ⟨fun a ha haD ↦ h ha (Or.inl ⟨a, haD, rfl⟩),
        fun b hb hbD ↦ h hb (Or.inr ⟨b, hbD, rfl⟩)⟩,
      fun ⟨h1, h2⟩ _ hx h ↦ h.elim (fun ⟨_, haD, hxa⟩ ↦ h1 (hxa ▸ hx) haD)
        (fun ⟨_, hbD, hxb⟩ ↦ h2 (hxb ▸ hx) hbD)⟩
  rw [hdj]; tauto

private lemma sum_contract (M : Matroid α) (N : Matroid β) (C₁ : Set α) (C₂ : Set β) :
    (M.sum N) ／ (Sum.inl '' C₁ ∪ Sum.inr '' C₂) = (M ／ C₁).sum (N ／ C₂) := by
  rw [← dual_delete_dual, sum_dual, sum_delete, sum_dual, dual_delete_dual, dual_delete_dual]

/-- Canonical isomorphism between `M.disjointSum N hd` on `α` and `M.sum N` on `α ⊕ α`. -/
noncomputable def disjointSumIsoSum (M N : Matroid α) (hd : Disjoint M.E N.E) :
    (M.disjointSum N hd).Iso (M.sum N) := by
  classical
  let f : (M.disjointSum N hd).E ≃ (M.sum N).E :=
    { toFun := fun x ↦ if hx : x.1 ∈ M.E then ⟨Sum.inl x.1, by simp [hx]⟩
        else ⟨Sum.inr x.1, by simp [(by simpa [disjointSum_ground_eq] using x.2 :
          x.1 ∈ M.E ∪ N.E).resolve_left hx]⟩
      invFun := fun
        | ⟨Sum.inl a, ha⟩ => ⟨a, by simp [show a ∈ M.E by simpa using ha]⟩
        | ⟨Sum.inr b, hb⟩ => ⟨b, by simp [show b ∈ N.E by simpa using hb]⟩
      left_inv := fun x ↦ by by_cases hx : x.1 ∈ M.E <;> simp [hx]
      right_inv := fun
        | ⟨Sum.inl a, ha⟩ => by simp [show a ∈ M.E by simpa using ha]
        | ⟨Sum.inr b, hb⟩ => by simp [hd.notMem_of_mem_right (show b ∈ N.E by simpa using hb)] }
  refine Iso.ofForallIndep f fun I ↦ ?_
  have hsub : ((↑) '' I : Set α) ⊆ M.E ∪ N.E := by
    rintro a ⟨⟨a, ha⟩, _, rfl⟩; simpa [disjointSum_ground_eq] using ha
  have h1 : Sum.inl ⁻¹' ((↑) '' (f '' I) : Set (α ⊕ α)) = ((↑) '' I : Set α) ∩ M.E := by
    ext a; refine ⟨fun ⟨_, ⟨x, hxI, hx⟩, hval⟩ ↦ ?_,
      fun ⟨⟨x, hxI, hx⟩, hxM⟩ ↦ by subst hx; exact ⟨f x, ⟨x, hxI, rfl⟩, by simp [f, hxM]⟩⟩
    subst hx
    by_cases hxM : x.1 ∈ M.E
    · simp only [f, Equiv.coe_fn_mk, hxM, ↓reduceDIte, Sum.inl.injEq] at hval
      exact ⟨⟨x, hxI, hval⟩, hval ▸ hxM⟩
    · simp only [f, Equiv.coe_fn_mk, hxM, ↓reduceDIte] at hval; cases hval
  have h2 : Sum.inr ⁻¹' ((↑) '' (f '' I) : Set (α ⊕ α)) = ((↑) '' I : Set α) ∩ N.E := by
    ext b; refine ⟨fun ⟨_, ⟨x, hxI, hx⟩, hval⟩ ↦ ?_, fun ⟨⟨x, hxI, hx⟩, hxN⟩ ↦ by
      subst hx; exact ⟨f x, ⟨x, hxI, rfl⟩, by simp [f, hd.notMem_of_mem_right hxN]⟩⟩
    subst hx
    by_cases hxM : x.1 ∈ M.E
    · simp only [f, Equiv.coe_fn_mk, hxM, ↓reduceDIte] at hval; cases hval
    · simp only [f, Equiv.coe_fn_mk, hxM, ↓reduceDIte, Sum.inr.injEq] at hval
      exact ⟨⟨x, hxI, hval⟩, hval ▸ (by simpa [disjointSum_ground_eq] using x.2 :
        x.1 ∈ M.E ∪ N.E).resolve_left hxM⟩
  rw [disjointSum_indep_iff, sum_indep_iff, h1, h2, and_iff_left hsub]

/-- Functorial direct sum of bundled matroid isomorphisms. -/
def iso_sum {M₁ : Matroid α} {N₁ : Matroid β} {M₂ : Matroid γ} {N₂ : Matroid δ}
    (e₁ : M₁.Iso N₁) (e₂ : M₂.Iso N₂) : (M₁.sum M₂).Iso (N₁.sum N₂) :=
  let f : (M₁.sum M₂).E ≃ (N₁.sum N₂).E :=
    { toFun := fun
        | ⟨Sum.inl a, ha⟩ => ⟨Sum.inl (e₁.toEquiv ⟨a, by simpa using ha⟩).1,
            by simp [(e₁.toEquiv ⟨a, by simpa using ha⟩).2]⟩
        | ⟨Sum.inr c, hc⟩ => ⟨Sum.inr (e₂.toEquiv ⟨c, by simpa using hc⟩).1,
            by simp [(e₂.toEquiv ⟨c, by simpa using hc⟩).2]⟩
      invFun := fun
        | ⟨Sum.inl b, hb⟩ => ⟨Sum.inl (e₁.toEquiv.symm ⟨b, by simpa using hb⟩).1,
            by simp [(e₁.toEquiv.symm ⟨b, by simpa using hb⟩).2]⟩
        | ⟨Sum.inr d, hd⟩ => ⟨Sum.inr (e₂.toEquiv.symm ⟨d, by simpa using hd⟩).1,
            by simp [(e₂.toEquiv.symm ⟨d, by simpa using hd⟩).2]⟩
      left_inv := fun | ⟨Sum.inl _, _⟩ => by ext; simp | ⟨Sum.inr _, _⟩ => by ext; simp
      right_inv := fun | ⟨Sum.inl _, _⟩ => by ext; simp | ⟨Sum.inr _, _⟩ => by ext; simp }
  Iso.ofForallIndep f fun I ↦ by
    have hsub1 : Sum.inl ⁻¹' ((↑) '' I : Set (α ⊕ γ)) ⊆ M₁.E := by
      rintro a ⟨⟨_, hx⟩, _, hxa⟩; cases hxa; simpa using hx
    have hsub2 : Sum.inr ⁻¹' ((↑) '' I : Set (α ⊕ γ)) ⊆ M₂.E := by
      rintro c ⟨⟨_, hx⟩, _, hxc⟩; cases hxc; simpa using hx
    have himg1 : Sum.inl ⁻¹' ((↑) '' (f '' I) : Set (β ⊕ δ)) =
        e₁.image (Sum.inl ⁻¹' ((↑) '' I : Set (α ⊕ γ))) := by
      ext b; refine ⟨?_, fun ⟨_, ⟨⟨a, _⟩, ⟨⟨_, hxE⟩, hxI, hxa⟩, h1⟩, h2⟩ ↦ by
        subst h2 h1; cases hxa; exact ⟨f ⟨Sum.inl a, hxE⟩, ⟨⟨Sum.inl a, hxE⟩, hxI, rfl⟩, rfl⟩⟩
      rintro ⟨_, ⟨⟨a | c, hxE⟩, hxI, rfl⟩, hval⟩
      · simp only [f, Equiv.coe_fn_mk, Sum.inl.injEq] at hval
        exact ⟨e₁.toEquiv ⟨a, by simpa using hxE⟩,
          ⟨⟨a, by simpa using hxE⟩, ⟨⟨Sum.inl a, hxE⟩, hxI, rfl⟩, rfl⟩, hval⟩
      · simp only [f, Equiv.coe_fn_mk] at hval; cases hval
    have himg2 : Sum.inr ⁻¹' ((↑) '' (f '' I) : Set (β ⊕ δ)) =
        e₂.image (Sum.inr ⁻¹' ((↑) '' I : Set (α ⊕ γ))) := by
      ext d; refine ⟨?_, fun ⟨_, ⟨⟨c, _⟩, ⟨⟨_, hxE⟩, hxI, hxc⟩, h1⟩, h2⟩ ↦ by
        subst h2 h1; cases hxc; exact ⟨f ⟨Sum.inr c, hxE⟩, ⟨⟨Sum.inr c, hxE⟩, hxI, rfl⟩, rfl⟩⟩
      rintro ⟨_, ⟨⟨a | c, hxE⟩, hxI, rfl⟩, hval⟩
      · simp only [f, Equiv.coe_fn_mk] at hval; cases hval
      · simp only [f, Equiv.coe_fn_mk, Sum.inr.injEq] at hval
        exact ⟨e₂.toEquiv ⟨c, by simpa using hxE⟩,
          ⟨⟨c, by simpa using hxE⟩, ⟨⟨Sum.inr c, hxE⟩, hxI, rfl⟩, rfl⟩, hval⟩
    rw [sum_indep_iff, sum_indep_iff, himg1, himg2, e₁.indep_image_iff hsub1,
      e₂.indep_image_iff hsub2]

/-- Commutativity isomorphism `(M.sum N).Iso (N.sum M)` for matroid direct sums. -/
def sumCommIso (M : Matroid α) (N : Matroid β) : (M.sum N).Iso (N.sum M) :=
  Iso.ofEquiv (f := Equiv.sumComm α β) <|
    ext_indep (by ext x; cases x <;> simp) fun I _ ↦ by
      rw [mapEquiv_indep_iff, sum_indep_iff, sum_indep_iff, and_comm,
        show Sum.inl ⁻¹' ((Equiv.sumComm α β).symm '' I) = Sum.inr ⁻¹' I by ext a; simp,
        show Sum.inr ⁻¹' ((Equiv.sumComm α β).symm '' I) = Sum.inl ⁻¹' I by ext b; simp]

/-- Associativity isomorphism `((M.sum N).sum P).Iso (M.sum (N.sum P))` for matroid direct sums. -/
def sumAssocIso (M : Matroid α) (N : Matroid β) (P : Matroid γ) :
    ((M.sum N).sum P).Iso (M.sum (N.sum P)) :=
  Iso.ofEquiv (f := Equiv.sumAssoc α β γ) <|
    ext_indep (by ext x; rcases x with a | (b | c) <;> simp) fun I _ ↦ by
      rw [mapEquiv_indep_iff, sum_indep_iff, sum_indep_iff, sum_indep_iff, sum_indep_iff,
        and_assoc, show Sum.inl ⁻¹' (Sum.inl ⁻¹' ((Equiv.sumAssoc α β γ).symm '' I)) =
          Sum.inl ⁻¹' I by ext a; simp,
        show Sum.inr ⁻¹' (Sum.inl ⁻¹' ((Equiv.sumAssoc α β γ).symm '' I)) =
          Sum.inl ⁻¹' (Sum.inr ⁻¹' I) by ext b; simp,
        show Sum.inr ⁻¹' ((Equiv.sumAssoc α β γ).symm '' I) =
          Sum.inr ⁻¹' (Sum.inr ⁻¹' I) by ext c; simp]

/-- Direct sums preserve the isomorphic-minor relation `HasIsoMinor`. -/
theorem hasIsoMinor_sum {M₁ : Matroid α} {N₁ : Matroid β} {M₂ : Matroid γ} {N₂ : Matroid δ}
    (h₁ : M₁.HasIsoMinor N₁) (h₂ : M₂.HasIsoMinor N₂) : (M₁.sum M₂).HasIsoMinor (N₁.sum N₂) := by
  obtain ⟨_, hM₁', ⟨e₁⟩⟩ := h₁; obtain ⟨_, hM₂', ⟨e₂⟩⟩ := h₂
  obtain ⟨C₁, D₁, -, -, -, rfl⟩ := hM₁'.exists_eq_contract_delete_disjoint
  obtain ⟨C₂, D₂, -, -, -, rfl⟩ := hM₂'.exists_eq_contract_delete_disjoint
  refine ⟨(M₁ ／ C₁ ＼ D₁).sum (M₂ ／ C₂ ＼ D₂), ?_, ⟨iso_sum e₁ e₂⟩⟩
  rw [← sum_delete, ← sum_contract]; exact contract_delete_isMinor _ _ _

/-- If `X` is a separator of `M` whose restriction `M ↾ X` has an `N₁`-minor and whose deletion
`M ＼ X` has an `N₂`-minor, then `M` has an `N₁.sum N₂`-minor. -/
theorem isSeparator_hasIsoMinor_sum {M : Matroid α} {N₁ : Matroid β} {N₂ : Matroid γ}
    {X : Set α} (hX : M.IsSeparator X) (h₁ : (M ↾ X).HasIsoMinor N₁)
    (h₂ : (M ＼ X).HasIsoMinor N₂) : M.HasIsoMinor (N₁.sum N₂) := by
  have hiso : M.Iso ((M ↾ X).sum (M ＼ X)) := by
    conv_lhs => rw [hX.eq_disjointSum]
    rw [delete_eq_restrict]; exact disjointSumIsoSum (M ↾ X) (M ↾ (M.E \ X)) disjoint_sdiff_right
  exact hiso.hasIsoMinor_iff_left.mpr (hasIsoMinor_sum h₁ h₂)

/-- Every nonempty loopless coloopless matroid has `unif 1 2` as an isomorphic minor. -/
theorem hasIsoMinor_unif_one_two_of_loopless_coloopless (M : Matroid α)
    [M.Nonempty] [M.Loopless] [M✶.Loopless] : M.HasIsoMinor (unif 1 2) := by
  obtain ⟨e, heE⟩ := M.ground_nonempty
  obtain ⟨C, hC, heC⟩ := exists_mem_isCircuit_of_not_isColoop heE fun hc ↦
    (loopless_iff_forall_not_isLoop.mp (inferInstance : M✶.Loopless)) e heE hc.dual_isLoop
  obtain ⟨f, hfC, hfe⟩ : ∃ f ∈ C, f ≠ e := by
    by_contra h; push Not at h
    exact (loopless_iff_forall_not_isLoop.mp (inferInstance : M.Loopless)) e heE
      (singleton_isCircuit.mp ((Subset.antisymm (fun x hx ↦ h x hx)
        (singleton_subset_iff.mpr heC)) ▸ hC))
  set I₀ : Set α := C \ {e, f}
  have hI₀_ind : M.Indep I₀ :=
    hC.ssubset_indep (ssubset_of_subset_not_subset sdiff_subset fun h ↦ (h heC).2 (Or.inl rfl))
  have hpe_sub : ({e, f} : Set α) ⊆ (M ／ I₀).E := by
    rw [contract_ground]
    exact pair_subset ⟨hC.subset_ground heC, fun h ↦ h.2 (Or.inl rfl)⟩
      ⟨hC.subset_ground hfC, fun h ↦ h.2 (Or.inr rfl)⟩
  set N : Matroid α := (M ／ I₀) ＼ ((M ／ I₀).E \ {e, f})
  have hN_ground : N.E = {e, f} := by rw [delete_ground, sdiff_sdiff_cancel_left hpe_sub]
  have hN_eq : N = unifOn {e, f} 1 := by
    refine ext_indep hN_ground fun J hJ ↦ ?_; rw [hN_ground] at hJ
    rw [unifOn_indep_iff, and_iff_right hJ, delete_indep_iff, hI₀_ind.contract_indep_iff,
      and_iff_left (disjoint_sdiff_right.mono_left hJ),
      and_iff_right (disjoint_sdiff_right.mono_left hJ)]
    refine ⟨fun hJI ↦ by_contra fun hgt ↦ hC.not_indep ?_, fun hle ↦ ?_⟩
    · have hJfin : J.Finite := ((finite_singleton f).insert e).subset hJ
      have hcard : J.ncard = 2 := by
        have h2 : J.ncard ≤ 2 :=
          (ncard_le_ncard hJ ((finite_singleton f).insert e)).trans_eq (ncard_pair hfe.symm)
        have h1 : 1 < J.ncard := by
          rw [← hJfin.cast_ncard_eq, ← Nat.cast_one, Nat.cast_le] at hgt; omega
        omega
      have hJeq := eq_of_subset_of_ncard_le hJ (by rw [ncard_pair hfe.symm, hcard])
        ((finite_singleton f).insert e)
      rwa [hJeq, union_sdiff_cancel (pair_subset heC hfC)] at hJI
    · rcases (encard_le_one_iff_subsingleton.mp hle).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
      · simpa using hI₀_ind
      · refine hC.ssubset_indep (ssubset_of_subset_not_subset
          (union_subset (singleton_subset_iff.mpr (by
            rcases hJ (mem_singleton x) with rfl | rfl <;> assumption)) sdiff_subset) fun hs ↦ ?_)
        rcases hJ (mem_singleton x) with rfl | rfl
        · exact (hs hfC).elim (fun h ↦ hfe (mem_singleton_iff.mp h)) (fun h ↦ h.2 (Or.inr rfl))
        · exact (hs heC).elim (fun h ↦ hfe (mem_singleton_iff.mp h).symm) (fun h ↦ h.2 (Or.inl rfl))
  refine ⟨N, contract_delete_isMinor _ _ _, ?_⟩
  rw [hN_eq, ← ncard_pair hfe.symm]; exact unifOn_isIso_unif ((finite_singleton f).insert e) 1

/-- Every matroid containing a loop has `unif 0 1` as an isomorphic minor. -/
theorem hasIsoMinor_unif_zero_one_of_isLoop {M : Matroid α} {e : α} (he : M.IsLoop e) :
    M.HasIsoMinor (unif 0 1) := by
  set N : Matroid α := M ＼ (M.E \ {e})
  have hN_ground : N.E = {e} := by
    rw [delete_ground, sdiff_sdiff_cancel_left (singleton_subset_iff.mpr he.mem_ground)]
  have hN_eq : N = unifOn {e} 0 := by
    refine ext_indep hN_ground fun I hI ↦ ?_; rw [hN_ground] at hI
    rw [unifOn_indep_iff, and_iff_right hI, Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero,
      delete_indep_iff, and_iff_left (disjoint_sdiff_right.mono_left hI)]
    refine ⟨fun hI_ind ↦ by_contra fun hne ↦ ?_, fun h0 ↦ h0 ▸ M.empty_indep⟩
    obtain ⟨x, hxI⟩ := nonempty_iff_ne_empty.mpr hne
    exact he.dep.not_indep (hI_ind.subset (singleton_subset_iff.mpr (mem_singleton_iff.mp (hI hxI) ▸
      hxI)))
  refine ⟨N, ⟨∅, M.E \ {e}, by simp [N]⟩, ?_⟩
  rw [hN_eq, ← ncard_singleton e]; exact unifOn_isIso_unif (finite_singleton e) 0

/-- Every matroid containing a coloop has `unif 1 1` as an isomorphic minor. -/
theorem hasIsoMinor_unif_one_one_of_isColoop {M : Matroid α} {e : α} (he : M.IsColoop e) :
    M.HasIsoMinor (unif 1 1) := by
  have h := (hasIsoMinor_unif_zero_one_of_isLoop he.dual_isLoop).dual
  rwa [dual_dual, unif_dual_eq (by omega : 0 ≤ 1)] at h

end DirectSumMinors

/-! ### 6. The Rank-2 Wheel $M(\mathcal{W}_2)$ and Gershkoff–Oxley Theorem -/

section WheelTwo

/-- The rank-2 wheel matroid $M(\mathcal{W}_2)$ on `Fin 4`, obtained from $U_{2,3}$ by adding a
parallel copy of one element (here `{0, 1}` is the unique parallel pair). -/
def wheelTwo : Matroid (Fin 4) :=
  (IndepMatroid.ofBddAugment (univ : Set (Fin 4))
    (fun I ↦ I.encard ≤ 2 ∧ ¬ ({(0 : Fin 4), 1} ⊆ I))
    ⟨by simp, fun h ↦ notMem_empty (0 : Fin 4) (h (Or.inl rfl))⟩
    (fun _ _ hJ hIJ ↦ ⟨(encard_mono hIJ).trans hJ.1, fun hsub ↦ hJ.2 (hsub.trans hIJ)⟩)
    (fun {I J} hI hJ hIJ ↦ by
      by_cases hex : ∃ e ∈ J, e ∉ I ∧ e ≠ 0 ∧ e ≠ 1
      · obtain ⟨e, heJ, heI, he0, he1⟩ := hex
        exact ⟨e, heJ, heI, (encard_insert_of_notMem heI).trans_le
          (Order.add_one_le_of_lt (hIJ.trans_le hJ.1)), fun hsub ↦ hI.2 fun x hx ↦
            (hsub hx).resolve_left (by rcases hx with rfl | rfl <;> exact Ne.symm ‹_›)⟩
      · push Not at hex
        obtain ⟨e, heJ, heI⟩ := not_subset.mp fun hsub ↦ hIJ.not_ge (encard_mono hsub)
        refine ⟨e, heJ, heI, (encard_insert_of_notMem heI).trans_le
          (Order.add_one_le_of_lt (hIJ.trans_le hJ.1)), fun hsub ↦ ?_⟩
        have he01 : e = 0 ∨ e = 1 := or_iff_not_imp_left.mpr (hex e heJ heI)
        have hlt2 := hIJ.trans_le hJ.1; rw [← (Set.toFinite I).cast_ncard_eq] at hlt2
        have hI1 : I.ncard ≤ 1 := by
          have : I.ncard < 2 := by exact_mod_cast hlt2
          omega
        have hother_I : (if e = 0 then (1 : Fin 4) else 0) ∈ I := by
          rcases he01 with rfl | rfl
          · exact (hsub (Or.inr rfl)).resolve_left (by decide)
          · exact (hsub (Or.inl rfl)).resolve_left (by decide)
        have hJ_card : J.ncard = 2 := by
          have h1 := hIJ; have h2 := hJ.1
          rw [← (Set.toFinite I).cast_ncard_eq, ← (Set.toFinite J).cast_ncard_eq] at h1
          rw [← (Set.toFinite J).cast_ncard_eq] at h2
          have : I.ncard < J.ncard := by exact_mod_cast h1
          have : J.ncard ≤ 2 := by exact_mod_cast h2
          have : 1 ≤ I.ncard := (ncard_pos (Set.toFinite I)).mpr ⟨_, hother_I⟩
          omega
        by_cases hother_J : (if e = 0 then (1 : Fin 4) else 0) ∈ J
        · exact hJ.2 (by rcases he01 with rfl | rfl <;> simp_all [pair_subset_iff])
        · have hI_eq : I = {if e = 0 then (1 : Fin 4) else 0} :=
            Set.Subsingleton.eq_singleton_of_mem ((ncard_le_one (Set.toFinite I)).mp hI1) hother_I
          have hJ_sub : J ⊆ {(0 : Fin 4), 1} := fun x hxJ ↦ or_iff_not_imp_left.mpr (hex x hxJ
            fun hxI ↦ hother_J ((mem_singleton_iff.mp (hI_eq ▸ hxI)) ▸ hxJ))
          exact hJ.2 (eq_of_subset_of_ncard_le hJ_sub
            (by rw [ncard_pair (by decide : (0 : Fin 4) ≠ 1), hJ_card])
            ((finite_singleton 1).insert 0)).symm.le)
    ⟨2, fun _ hI ↦ hI.1⟩ (fun _ _ ↦ subset_univ _)).matroid

/-- The ground set of `wheelTwo` is `Set.univ : Set (Fin 4)`. -/
@[simp] lemma wheelTwo_ground : wheelTwo.E = univ := rfl

/-- Characterization of independent sets of `wheelTwo`. -/
@[simp] lemma wheelTwo_indep_iff {I : Set (Fin 4)} :
    wheelTwo.Indep I ↔ I.encard ≤ 2 ∧ ¬ ({(0 : Fin 4), 1} ⊆ I) := Iff.rfl

private lemma wheelTwo_isBase_iff {B : Set (Fin 4)} :
    wheelTwo.IsBase B ↔ B.encard = 2 ∧ ¬ ({(0 : Fin 4), 1} ⊆ B) := by
  rw [isBase_iff_maximal_indep, maximal_subset_iff]; simp only [wheelTwo_indep_iff]
  refine ⟨fun ⟨⟨hB2, hB01⟩, hmax⟩ ↦ ⟨le_antisymm hB2 (le_of_not_gt fun hlt ↦ ?_), hB01⟩,
    fun ⟨hB2, hB01⟩ ↦ ⟨⟨hB2.le, hB01⟩, fun J ⟨hJ2, _⟩ hBJ ↦
      (Set.toFinite J).eq_of_subset_of_encard_le' hBJ (hJ2.trans_eq hB2.symm)⟩⟩
  obtain ⟨e, he23, heB⟩ : ∃ e ∈ ({(2 : Fin 4), 3} : Set (Fin 4)), e ∉ B := by
    by_contra h; push Not at h
    exact hlt.not_ge ((encard_pair (by decide : (2 : Fin 4) ≠ 3)).symm.trans_le
      (encard_mono (pair_subset (h 2 (Or.inl rfl)) (h 3 (Or.inr rfl)))))
  exact heB (hmax ⟨(encard_insert_of_notMem heB).trans_le (Order.add_one_le_of_lt hlt),
    fun hsub ↦ hB01 fun x hx ↦ (hsub hx).resolve_left (by
      rcases hx with rfl | rfl <;> rcases he23 with rfl | rfl <;> decide)⟩
    (subset_insert e B) ▸ mem_insert e B)

/-- The rank of `wheelTwo` is `2`. -/
@[simp] lemma wheelTwo_rank : wheelTwo.rank = 2 := by
  have hB : wheelTwo.IsBase ({(2 : Fin 4), 3} : Set (Fin 4)) := by
    rw [wheelTwo_isBase_iff, encard_pair (by decide : (2 : Fin 4) ≠ 3)]
    exact ⟨rfl, fun h ↦ by rcases h (Or.inl rfl) with h0 | h0 <;> exact absurd h0 (by decide)⟩
  rw [← hB.ncard_eq_rank, ncard_pair (by decide : (2 : Fin 4) ≠ 3)]

private lemma wheelTwo_isCircuit_pair_01 : wheelTwo.IsCircuit ({(0 : Fin 4), 1} : Set (Fin 4)) := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, wheelTwo_indep_iff,
    wheelTwo_ground, and_iff_left (subset_univ _)]
  refine ⟨fun h ↦ h.2 Subset.rfl, fun e he ↦ ⟨?_, fun hsub ↦ (hsub he).2 rfl⟩⟩
  rcases he with rfl | rfl
  · rw [show ({(0 : Fin 4), 1} : Set (Fin 4)) \ {0} = {1} by ext x; fin_cases x <;> simp,
      encard_singleton]; norm_num
  · rw [show ({(0 : Fin 4), 1} : Set (Fin 4)) \ {1} = {0} by ext x; fin_cases x <;> simp,
      encard_singleton]; norm_num

private lemma wheelTwo_isCircuit_triple {a : Fin 4} (ha : a = 0 ∨ a = 1) :
    wheelTwo.IsCircuit ({a, 2, 3} : Set (Fin 4)) := by
  have h3card : ({a, 2, 3} : Set (Fin 4)).ncard = 3 := by
    rcases ha with rfl | rfl <;>
      rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide : (2 : Fin 4) ≠ 3)]
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, wheelTwo_indep_iff,
    wheelTwo_ground, and_iff_left (subset_univ _)]
  refine ⟨fun h ↦ absurd (show (3 : ℕ∞) ≤ 2 by
      simpa [← (Set.toFinite _).cast_ncard_eq, h3card] using h.1) (by decide), fun e he ↦ ?_⟩
  have hdiff : (({a, 2, 3} : Set (Fin 4)) \ {e}).ncard = 2 := by
    have := ncard_sdiff_singleton_add_one he (Set.toFinite _); omega
  refine ⟨by rw [← (Set.toFinite _).cast_ncard_eq, hdiff]; norm_num, fun hsub ↦ ?_⟩
  rcases ha with rfl | rfl
  · rcases (hsub (Or.inr rfl)).1 with h1 | h1 | h1 <;> exact absurd h1 (by decide)
  · rcases (hsub (Or.inl rfl)).1 with h0 | h0 | h0 <;> exact absurd h0 (by decide)

/-- The rank-2 wheel `wheelTwo` is connected. -/
theorem wheelTwo_connected : wheelTwo.Connected :=
  connected_of_forall_circuitRel fun x _ y _ ↦ by
    have hto0 : ∀ z : Fin 4, wheelTwo.CircuitRel z 0 := fun z ↦ by
      fin_cases z
      · exact circuitRel_refl (mem_univ _)
      · exact (wheelTwo_isCircuit_pair_01.circuitRel (Or.inl rfl) (Or.inr rfl)).symm
      · exact ((wheelTwo_isCircuit_triple (Or.inl rfl)).circuitRel (Or.inl rfl)
          (Or.inr (Or.inl rfl))).symm
      · exact ((wheelTwo_isCircuit_triple (Or.inl rfl)).circuitRel (Or.inl rfl)
          (Or.inr (Or.inr rfl))).symm
    exact (hto0 x).trans (hto0 y).symm

/-- The rank-2 wheel `wheelTwo` is not uniform. -/
theorem wheelTwo_not_isUniform : ¬ IsUniform wheelTwo := fun h ↦ by
  have hind : wheelTwo.Indep ({(0 : Fin 4), 1} : Set (Fin 4)) := by
    rw [(isUniform_def wheelTwo).mp h, unifOn_indep_iff, wheelTwo_ground, wheelTwo_rank,
      encard_pair (by decide : (0 : Fin 4) ≠ 1)]
    exact ⟨subset_univ _, le_rfl⟩
  exact (wheelTwo_indep_iff.mp hind).2 Subset.rfl

private def wheelTwoDualIso : wheelTwo✶.Iso wheelTwo :=
  let σ : Fin 4 ≃ Fin 4 :=
    { toFun := (· + 2), invFun := (· + 2),
      left_inv := fun i ↦ by fin_cases i <;> decide,
      right_inv := fun i ↦ by fin_cases i <;> decide }
  Iso.ofEquiv (f := σ) <| by
    refine ext_isBase (by simp) fun B _ ↦ ?_
    rw [mapEquiv_isBase_iff, dual_isBase_iff (subset_univ _), wheelTwo_ground,
      wheelTwo_isBase_iff, wheelTwo_isBase_iff]
    have hcard_img : (σ.symm '' B).encard = B.encard := σ.symm.injective.encard_image B
    have hcard_compl : (univ \ (σ.symm '' B)).encard = 2 ↔ B.encard = 2 := by
      have hsum : (σ.symm '' B).ncard + (univ \ (σ.symm '' B)).ncard = 4 := by
        rw [← ncard_union_eq disjoint_sdiff_right (Set.toFinite _) (Set.toFinite _),
          union_sdiff_cancel (subset_univ _), ncard_univ, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      have hBnc : (σ.symm '' B).ncard = B.ncard := by rw [ncard_def, hcard_img, ← ncard_def]
      rw [← (Set.toFinite _).cast_ncard_eq, ← (Set.toFinite B).cast_ncard_eq]
      change ((univ \ (σ.symm '' B)).ncard : ℕ∞) = (2 : ℕ) ↔ (B.ncard : ℕ∞) = (2 : ℕ)
      rw [Nat.cast_inj, Nat.cast_inj]; omega
    rw [hcard_compl]; refine and_congr_right fun hB2 ↦ not_congr ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
    · have hsub23 : σ.symm '' B ⊆ {(2 : Fin 4), 3} := fun y hy ↦ by
        fin_cases y; · exact False.elim ((hsub (Or.inl rfl)).2 hy)
        · exact False.elim ((hsub (Or.inr rfl)).2 hy)
        · exact Or.inl rfl
        · exact Or.inr rfl
      have heq23 : σ.symm '' B = {(2 : Fin 4), 3} := (Set.toFinite _).eq_of_subset_of_encard_le'
        hsub23 ((encard_pair (by decide : (2 : Fin 4) ≠ 3)).trans (hcard_img.trans hB2).symm).le
      intro x hx
      obtain ⟨y, hyB, hyx⟩ := heq23.symm ▸ (by rcases hx with rfl | rfl <;> simp [σ] :
        σ.symm x ∈ ({(2 : Fin 4), 3} : Set (Fin 4)))
      exact (σ.symm.injective hyx) ▸ hyB
    · have heq01 : B = {(0 : Fin 4), 1} := ((Set.toFinite _).eq_of_subset_of_encard_le' hsub
        (hB2.trans (encard_pair (by decide : (0 : Fin 4) ≠ 1)).symm).le).symm
      intro x hx; refine ⟨mem_univ _, fun ⟨y, hyB, hyx⟩ ↦ ?_⟩
      rw [heq01] at hyB; rcases hx with rfl | rfl <;> rcases hyB with rfl | rfl <;> simp [σ] at hyx

/-- The rank-2 wheel `wheelTwo` is self-dual up to isomorphism. -/
theorem wheelTwo_isIso_dual : wheelTwo✶.IsIso wheelTwo := ⟨wheelTwoDualIso⟩

/-- Contracting element `0` from `wheelTwo` yields a matroid isomorphic to
`(unif 0 1).sum (unif 1 2)`. -/
theorem wheelTwo_contract_zero_isIso :
    (wheelTwo ／ {(0 : Fin 4)}).IsIso ((unif 0 1).sum (unif 1 2)) := by
  let f : (wheelTwo ／ {(0 : Fin 4)}).E ≃ ((unif 0 1).sum (unif 1 2)).E :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | 0, hx => False.elim (hx.2 rfl) | 1, _ => ⟨Sum.inl 0, by simp⟩
        | 2, _ => ⟨Sum.inr 0, by simp⟩ | 3, _ => ⟨Sum.inr 1, by simp⟩
      invFun := fun ⟨y, _⟩ ↦ match y with
        | Sum.inl 0 => ⟨1, ⟨mem_univ _, by decide⟩⟩ | Sum.inr 0 => ⟨2, ⟨mem_univ _, by decide⟩⟩
        | Sum.inr 1 => ⟨3, ⟨mem_univ _, by decide⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by fin_cases x; · exact False.elim (hx.2 rfl)
                                   all_goals rfl
      right_inv := fun ⟨y, _⟩ ↦ by rcases y with a | b; · fin_cases a; rfl
                                   · fin_cases b <;> rfl }
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  set S : Set (Fin 4) := (↑) '' I; set T : Set (Fin 1 ⊕ Fin 2) := (↑) '' (f '' I)
  have h0S : (0 : Fin 4) ∉ S := by rintro ⟨⟨_, hx⟩, _, rfl⟩; exact hx.2 rfl
  have h0nl : wheelTwo.IsNonloop (0 : Fin 4) := indep_singleton.mp
    ⟨by rw [encard_singleton]; norm_num, fun h ↦ (by decide : (1 : Fin 4) ≠ 0) (h (Or.inr rfl))⟩
  have hcard_eq : T.encard = S.encard := by
    rw [Subtype.val_injective.encard_image, f.injective.encard_image,
      Subtype.val_injective.encard_image]
  have h1_iff : (1 : Fin 4) ∈ S ↔ Sum.inl (0 : Fin 1) ∈ T :=
    ⟨fun ⟨⟨_, hx⟩, hxI, h⟩ ↦ by subst h; exact ⟨f ⟨1, hx⟩, ⟨⟨1, hx⟩, hxI, rfl⟩, rfl⟩,
      fun ⟨_, ⟨⟨x, hx⟩, hxI, rfl⟩, hval⟩ ↦ by
        fin_cases x; · exact False.elim (hx.2 rfl)
        · exact ⟨⟨1, hx⟩, hxI, rfl⟩
        · cases hval
        · cases hval⟩
  have hLHS : (wheelTwo ／ {(0 : Fin 4)}).Indep S ↔ S.encard ≤ 1 ∧ (1 : Fin 4) ∉ S := by
    rw [h0nl.contractElem_indep_iff, and_iff_right h0S, wheelTwo_indep_iff,
      encard_insert_of_notMem h0S,
      show S.encard + 1 ≤ 2 ↔ S.encard ≤ 1 by
        rw [← (Set.toFinite S).cast_ncard_eq]
        change (((S.ncard + 1 : ℕ) : ℕ∞) ≤ (2 : ℕ)) ↔ ((S.ncard : ℕ∞) ≤ (1 : ℕ))
        rw [Nat.cast_le, Nat.cast_le]; omega,
      not_congr (⟨fun hsub ↦ (hsub (Or.inr rfl)).resolve_left (by decide),
        fun h1S x hx ↦ hx.elim (fun h ↦ h ▸ Or.inl rfl) (fun h ↦ h ▸ Or.inr h1S)⟩ :
        ({(0 : Fin 4), 1} ⊆ insert 0 S) ↔ (1 : Fin 4) ∈ S)]
  have hRHS : ((unif 0 1).sum (unif 1 2)).Indep T ↔ T.encard ≤ 1 ∧ Sum.inl (0 : Fin 1) ∉ T := by
    rw [sum_indep_iff, unif_indep_iff, unif_indep_iff, Nat.cast_zero, nonpos_iff_eq_zero,
      encard_eq_zero, Nat.cast_one,
      show Sum.inl ⁻¹' T = ∅ ↔ Sum.inl (0 : Fin 1) ∉ T from
        ⟨fun hemp hmem ↦ notMem_empty (0 : Fin 1) (hemp ▸ hmem),
          fun hnot ↦ by ext a; fin_cases a; simpa using hnot⟩, and_comm]
    refine and_congr_left fun hnot ↦ ?_
    have hT_eq : T = Sum.inr '' (Sum.inr ⁻¹' T) := by
      ext z; rcases z with a | b; · fin_cases a; simp [hnot]
      · simp
    conv_rhs => rw [hT_eq, Sum.inr_injective.encard_image]
  rw [hLHS, hRHS, hcard_eq, h1_iff]

/-- Deleting element `2` from `wheelTwo` yields a matroid isomorphic to
`(unif 1 2).sum (unif 1 1)`. -/
theorem wheelTwo_delete_two_isIso :
    (wheelTwo ＼ {(2 : Fin 4)}).IsIso ((unif 1 2).sum (unif 1 1)) := by
  have himg : wheelTwoDualIso.symm.image {(2 : Fin 4)} = {(0 : Fin 4)} := by
    rw [iso_image_singleton_eq wheelTwoDualIso.symm (mem_univ _),
      show wheelTwoDualIso.symm.toEquiv ⟨(2 : Fin 4), mem_univ _⟩ = ⟨0, mem_univ _⟩ by
        rw [← (show wheelTwoDualIso.toEquiv ⟨(0 : Fin 4), mem_univ _⟩ = ⟨2, mem_univ _⟩ by
          ext; decide), Iso.symm_toEquiv, Equiv.symm_apply_apply]]
  have h1 : (wheelTwo ＼ {(2 : Fin 4)}).IsIso (wheelTwo✶ ＼ {(0 : Fin 4)}) :=
    ⟨himg ▸ wheelTwoDualIso.symm.delete (subset_univ _)⟩
  have h2 : (wheelTwo✶ ＼ {(0 : Fin 4)}).IsIso ((unif 0 1).sum (unif 1 2))✶ := by
    rw [← dual_contract]; obtain ⟨e⟩ := wheelTwo_contract_zero_isIso; exact ⟨e.dual⟩
  exact h1.trans (h2.trans (by
    rw [sum_dual, unif_dual_eq (by omega : 0 ≤ 1), unif_dual_eq (by omega : 1 ≤ 2)]
    exact ⟨sumCommIso (unif 1 1) (unif 1 2)⟩))

/-- `wheelTwo` has `(unif 1 2).sum (unif 1 1)` as an isomorphic minor. -/
theorem wheelTwo_hasIsoMinor_u12_u11 : wheelTwo.HasIsoMinor ((unif 1 2).sum (unif 1 1)) :=
  ⟨wheelTwo ＼ {2}, ⟨∅, {2}, by simp⟩, wheelTwo_delete_two_isIso⟩

/-- `wheelTwo` has `(unif 0 1).sum (unif 1 2)` as an isomorphic minor. -/
theorem wheelTwo_hasIsoMinor_u01_u12 : wheelTwo.HasIsoMinor ((unif 0 1).sum (unif 1 2)) :=
  ⟨wheelTwo ／ {0}, ⟨{0}, ∅, by simp⟩, wheelTwo_contract_zero_isIso⟩

private lemma rk_eq_one_of_dep_pair {α : Type*} {M : Matroid α} [M.Finite]
    (hrank : M.rank = 2) {x y : α} (hxE : x ∈ M.E) (hyE : y ∈ M.E) (hxy : x ≠ y)
    (hxnl : M.IsNonloop x) (hdep : ¬ M.Indep {x, y}) : M.rk {x, y} = 1 := by
  have hge : 1 ≤ M.rk {x, y} := by
    have h1 : M.rk {x} = 1 := by rw [hxnl.indep.rk_eq_ncard, ncard_singleton]
    exact h1 ▸ M.rk_mono (singleton_subset_iff.mpr (Or.inl rfl))
  have hlt : M.rk {x, y} < 2 := lt_of_le_of_ne (hrank ▸ M.rk_le_rank _) fun heq ↦ hdep <| by
    rw [← nullity_eq_zero_iff_indep (pair_subset hxE hyE) ((finite_singleton y).insert x),
      nullity_def, inter_eq_self_of_subset_left (pair_subset hxE hyE), ncard_pair hxy, heq,
      Nat.sub_self]
  omega

/-- Every finite connected non-uniform matroid of rank `2` on `4` elements is isomorphic to
`wheelTwo`. -/
theorem isIso_wheelTwo_of_rank_two_four_elem {α : Type*} {M : Matroid α}
    [M.Finite] [M.Connected] (hcard : M.E.ncard = 4) (hrank : M.rank = 2)
    (hnu : ¬ IsUniform M) : M.IsIso wheelTwo := by
  have hnl : ∀ x ∈ M.E, M.IsNonloop x := fun x hx ↦
    (isNonloop_iff_notMem_loops hx).mpr (connected_not_isLoop_of_two_le_ncard (by omega))
  obtain ⟨P, hPE, hP2, hPdep⟩ : ∃ P ⊆ M.E, P.encard ≤ 2 ∧ ¬ M.Indep P := by
    by_contra hall; push Not at hall; apply hnu; rw [isUniform_def, hrank]
    refine ext_indep rfl fun I hIE ↦ ?_; rw [unifOn_indep_iff, and_iff_right hIE]
    refine ⟨fun hI ↦ ?_, hall I hIE⟩
    rw [← (M.set_finite I hIE).cast_ncard_eq]
    have : I.ncard ≤ 2 := by rw [← hI.rk_eq_ncard, ← hrank]; exact M.rk_le_rank I
    exact_mod_cast this
  have hPeq2 : P.encard = 2 := le_antisymm hP2 (le_of_not_gt fun hlt ↦ hPdep <| by
    have hPfin := M.set_finite P hPE; rw [← hPfin.cast_ncard_eq] at hlt
    have : P.ncard < 2 := by exact_mod_cast hlt
    have hle1 : P.encard ≤ 1 := by
      rw [← hPfin.cast_ncard_eq]; exact_mod_cast (by omega : P.ncard ≤ 1)
    rcases (encard_le_one_iff_subsingleton.mp hle1).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
    · exact M.empty_indep
    · exact (hnl x (hPE (mem_singleton x))).indep)
  obtain ⟨a, b, hab, rfl⟩ := encard_eq_two.mp hPeq2
  have haE : a ∈ M.E := hPE (Or.inl rfl); have hbE : b ∈ M.E := hPE (Or.inr rfl)
  have hdiff_card : (M.E \ {a, b}).encard = 2 := by
    have hsum : ({a, b} : Set α).ncard + (M.E \ {a, b}).ncard = M.E.ncard := by
      rw [← ncard_union_eq disjoint_sdiff_right ((finite_singleton b).insert a)
        M.ground_finite.sdiff, union_sdiff_cancel hPE]
    rw [ncard_pair hab, hcard] at hsum
    rw [← M.ground_finite.sdiff.cast_ncard_eq, show (M.E \ {a, b}).ncard = 2 by omega]; rfl
  obtain ⟨c, d, hcd, hdiff_eq⟩ := encard_eq_two.mp hdiff_card
  have hc_mem : c ∈ M.E \ {a, b} := hdiff_eq.symm ▸ (Or.inl rfl : c ∈ ({c, d} : Set α))
  have hd_mem : d ∈ M.E \ {a, b} := hdiff_eq.symm ▸ (Or.inr rfl : d ∈ ({c, d} : Set α))
  have hca : c ≠ a := fun h ↦ hc_mem.2 (Or.inl h); have hcb : c ≠ b := fun h ↦ hc_mem.2 (Or.inr h)
  have hda : d ≠ a := fun h ↦ hd_mem.2 (Or.inl h); have hdb : d ≠ b := fun h ↦ hd_mem.2 (Or.inr h)
  have hE_eq : M.E = {a, b, c, d} := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hxE ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxab : x ∈ ({a, b} : Set α)
      · exact hxab.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
      · exact (hdiff_eq ▸ ⟨hxE, hxab⟩ : x ∈ ({c, d} : Set α)).elim
          (fun h ↦ Or.inr (Or.inr (Or.inl h))) (fun h ↦ Or.inr (Or.inr (Or.inr h)))
    · rcases h with rfl | rfl | rfl | rfl; exacts [haE, hbE, hc_mem.1, hd_mem.1]
  have hrk_ab : M.rk {a, b} = 1 := rk_eq_one_of_dep_pair hrank haE hbE hab (hnl a haE) hPdep
  have hpair_indep : ∀ {x y : α}, x ∈ M.E → y ∈ M.E → x ≠ y → ({x, y} : Set α) ≠ {a, b} →
      M.Indep ({x, y} : Set α) := by
    intro x y hxE hyE hxy hne_ab; by_contra hdep
    have hrk_xy : M.rk {x, y} = 1 := rk_eq_one_of_dep_pair hrank hxE hyE hxy (hnl x hxE) hdep
    by_cases hdisj : Disjoint ({x, y} : Set α) {a, b}
    · have hxy_cd : ({x, y} : Set α) = M.E \ {a, b} :=
        eq_of_subset_of_ncard_le (subset_sdiff.mpr ⟨pair_subset hxE hyE, hdisj⟩)
          (by rw [hdiff_eq, ncard_pair hcd, ncard_pair hxy]) M.ground_finite.sdiff
      rcases (isSeparator_iff_rk_add_rk_compl_eq_rank.mpr
          ⟨hPE, by rw [← hxy_cd, hrk_ab, hrk_xy, hrank]⟩).eq_empty_or_eq_ground with hemp | hgr
      · exact notMem_empty a (hemp ▸ Or.inl rfl)
      · exact hc_mem.2 (hgr.symm ▸ hc_mem.1)
    · obtain ⟨u, hu_xy, hu_ab⟩ := not_disjoint_iff.mp hdisj
      obtain ⟨z, hz_xy, hz_ab⟩ : ∃ z ∈ ({x, y} : Set α), z ∉ ({a, b} : Set α) := by
        by_contra hall; push Not at hall
        exact hne_ab (eq_of_subset_of_ncard_le hall
          (by rw [ncard_pair hab, ncard_pair hxy]) ((finite_singleton b).insert a))
      have huE : u ∈ M.E := hPE hu_ab; have hzE : z ∈ M.E := (pair_subset hxE hyE) hz_xy
      have huz : ({u, z} : Set α) = {x, y} := eq_of_subset_of_ncard_le (pair_subset hu_xy hz_xy)
        (by rw [ncard_pair (show u ≠ z from fun h ↦ hz_ab (h ▸ hu_ab)), ncard_pair hxy])
        ((finite_singleton y).insert x)
      have hsub_cl : ({a, b, z} : Set α) ⊆ M.closure {u} := by
        have hab_cl : ∀ w ∈ ({a, b} : Set α), w ∈ M.closure {u} := fun w hw ↦ by
          rcases eq_or_ne w u with rfl | hwu
          · exact M.mem_closure_self w (hPE hw)
          · rw [mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (hPE hw),
              show ({w, u} : Set α) = {a, b} from eq_of_subset_of_ncard_le (pair_subset hw hu_ab)
                (by rw [ncard_pair hwu, ncard_pair hab]) ((finite_singleton b).insert a),
              hrk_ab, (hnl u huE).indep.rk_eq_ncard, ncard_singleton]
        rintro w (rfl | rfl | rfl)
        · exact hab_cl _ (Or.inl rfl)
        · exact hab_cl _ (Or.inr rfl)
        · rw [mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hzE, pair_comm, huz, hrk_xy,
            (hnl u huE).indep.rk_eq_ncard, ncard_singleton]
      have hrk1 : M.rk {a, b, z} = 1 := le_antisymm
        (by have := M.rk_mono hsub_cl; rwa [rk_closure_eq, (hnl u huE).indep.rk_eq_ncard,
          ncard_singleton] at this)
        (by have h1 : M.rk {a} = 1 := by rw [(hnl a haE).indep.rk_eq_ncard, ncard_singleton]
            exact h1 ▸ M.rk_mono (singleton_subset_iff.mpr (Or.inl rfl)))
      have haz : a ≠ z := fun h ↦ hz_ab (Or.inl h.symm)
      have hbz : b ≠ z := fun h ↦ hz_ab (Or.inr h.symm)
      obtain ⟨w, hw_eq⟩ := ncard_eq_one.mp (show (M.E \ {a, b, z}).ncard = 1 by
        have h3 : ({a, b, z} : Set α).ncard = 3 := by
          rw [ncard_insert_of_notMem (by simp [hab, haz]), ncard_pair hbz]
        have hsum := ncard_union_eq (disjoint_sdiff_right : Disjoint ({a, b, z} : Set α) _)
          (((finite_singleton z).insert b).insert a) M.ground_finite.sdiff
        rw [union_sdiff_cancel (insert_subset haE (pair_subset hbE hzE))] at hsum; omega)
      have hwE : w ∈ M.E := (hw_eq.symm ▸ mem_singleton w : w ∈ M.E \ {a, b, z}).1
      rcases (isSeparator_iff_rk_add_rk_compl_eq_rank.mpr
          ⟨insert_subset haE (pair_subset hbE hzE), by
            rw [hw_eq, hrk1, (hnl w hwE).indep.rk_eq_ncard, ncard_singleton, hrank]⟩
        ).eq_empty_or_eq_ground with hemp | hgr
      · exact notMem_empty a (hemp ▸ Or.inl rfl)
      · exact notMem_empty w (by
          have hw_mem : w ∈ M.E \ {a, b, z} := hw_eq.symm ▸ mem_singleton w
          rwa [hgr, Set.sdiff_self] at hw_mem)
  let gFun : Fin 4 → M.E := fun
    | 0 => ⟨a, haE⟩ | 1 => ⟨b, hbE⟩ | 2 => ⟨c, hc_mem.1⟩ | 3 => ⟨d, hd_mem.1⟩
  have hg_inj : Injective gFun := fun i j hij ↦ by
    have hval := congr_arg Subtype.val hij; fin_cases i <;> fin_cases j <;> simp only [gFun] at hval
    all_goals first | rfl | exact False.elim (hab hval) | exact False.elim (hab.symm hval) |
      exact False.elim (hca hval) | exact False.elim (hca.symm hval) |
      exact False.elim (hcb hval) | exact False.elim (hcb.symm hval) |
      exact False.elim (hda hval) | exact False.elim (hda.symm hval) |
      exact False.elim (hdb hval) | exact False.elim (hdb.symm hval) |
      exact False.elim (hcd hval) | exact False.elim (hcd.symm hval)
  let g : wheelTwo.E ≃ M.E := (Equiv.Set.univ (Fin 4)).trans (Equiv.ofBijective gFun ⟨hg_inj,
    fun ⟨x, hxE⟩ ↦ by rw [hE_eq] at hxE; rcases hxE with rfl | rfl | rfl | rfl
                      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]⟩)
  refine ⟨(Iso.ofForallIndep g fun I ↦ ?_).symm⟩
  set S : Set (Fin 4) := (↑) '' I; set T : Set α := (↑) '' (g '' I)
  have hTE : T ⊆ M.E := by rintro x ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  have hcard_eq : T.encard = S.encard := by
    rw [Subtype.val_injective.encard_image, g.injective.encard_image,
      Subtype.val_injective.encard_image]
  have hmem_iff : ∀ i : Fin 4, (gFun i).1 ∈ T ↔ i ∈ S := fun i ↦ by
    constructor
    · rintro ⟨_, ⟨⟨j, hj⟩, hjI, rfl⟩, hval⟩; exact ⟨⟨j, hj⟩, hjI, hg_inj (Subtype.ext hval)⟩
    · rintro ⟨⟨j, hj⟩, hjI, rfl⟩; exact ⟨g ⟨j, hj⟩, ⟨⟨j, hj⟩, hjI, rfl⟩, rfl⟩
  rw [wheelTwo_indep_iff, ← hcard_eq, show ({(0 : Fin 4), 1} : Set (Fin 4)) ⊆ S ↔
    ({a, b} : Set α) ⊆ T by simp only [pair_subset_iff, ← hmem_iff 0, ← hmem_iff 1, gFun]]
  refine ⟨fun ⟨hle2, hnab⟩ ↦ ?_, fun hI ↦ ⟨?_, fun hsub ↦ hPdep (hI.subset hsub)⟩⟩
  · have hTfin : T.Finite := M.set_finite T hTE
    have hTnc : T.ncard ≤ 2 := by rw [← hTfin.cast_ncard_eq] at hle2; exact_mod_cast hle2
    rcases (by omega : T.ncard = 0 ∨ T.ncard = 1 ∨ T.ncard = 2) with h0 | h1 | h2'
    · rw [(ncard_eq_zero hTfin).mp h0]; exact M.empty_indep
    · obtain ⟨x, hx⟩ := ncard_eq_one.mp h1
      exact hx ▸ (hnl x (hTE (hx.symm ▸ mem_singleton x))).indep
    · obtain ⟨x, y, hxy, hxy_eq⟩ := ncard_eq_two.mp h2'
      exact hxy_eq ▸ hpair_indep (hTE (hxy_eq.symm ▸ Or.inl rfl)) (hTE (hxy_eq.symm ▸ Or.inr rfl))
        hxy (fun hEq ↦ hnab (hxy_eq.symm ▸ hEq.symm.le))
  · rw [← (M.set_finite T hTE).cast_ncard_eq]
    have : T.ncard ≤ 2 := by rw [← hI.rk_eq_ncard, ← hrank]; exact M.rk_le_rank T
    exact_mod_cast this

private lemma fundCircuit_contract_restrict_eq' {α : Type*} {M : Matroid α} {B S : Set α}
    (hB : M.IsBase B) (hSE : S ⊆ M.E) {y : α} (hyS : y ∈ S) (hyB : y ∉ B) :
    ((M ／ (B \ S)) ↾ S).fundCircuit y (B ∩ S) = M.fundCircuit y B ∩ S := by
  set C := B \ S; have hCind : M.Indep C := hB.indep.subset sdiff_subset
  have hB_con : (M ／ C).IsBase (B ∩ S) := hCind.contract_isBase_iff.mpr
    ⟨by rwa [inter_union_sdiff], disjoint_sdiff_right.mono_left inter_subset_right⟩
  have hBS_base : ((M ／ C) ↾ S).IsBase (B ∩ S) :=
    (restrict_indep_iff.mpr ⟨hB_con.indep, inter_subset_right⟩).isBase_of_forall_insert
      fun e he ↦ by
        rw [restrict_ground_eq] at he; rw [restrict_indep_iff, not_and]
        exact fun hI ↦ absurd (hB_con.insert_dep ⟨⟨hSE he.1, fun h ↦ h.2 he.1⟩, he.2⟩).not_indep
          (not_not.mpr hI)
  ext x; by_cases hxy : x = y; · subst hxy; simp [mem_fundCircuit, hyS]
  have hset : x ∈ S → insert y (B ∩ S) \ {x} ∪ C = insert y B \ {x} := fun hxS ↦ by
    ext z; simp only [mem_union, mem_sdiff, mem_insert_iff, mem_inter_iff, mem_singleton_iff, C]
    refine ⟨?_, fun ⟨hz, hzx⟩ ↦ ?_⟩
    · rintro (⟨hz | ⟨hzB, _⟩, hzx⟩ | ⟨hzB, hzS⟩)
      exacts [⟨Or.inl hz, hzx⟩, ⟨Or.inr hzB, hzx⟩, ⟨Or.inr hzB, fun h ↦ hzS (h ▸ hxS)⟩]
    · rcases hz with rfl | hzB
      · exact Or.inl ⟨Or.inl rfl, hzx⟩
      · by_cases hzS : z ∈ S
        · exact Or.inl ⟨Or.inr ⟨hzB, hzS⟩, hzx⟩
        · exact Or.inr ⟨hzB, hzS⟩
  have hycl : y ∈ ((M ／ C) ↾ S).closure (B ∩ S) := by rw [hBS_base.closure_eq]; exact hyS
  refine ⟨fun hx ↦ ?_, fun ⟨hxFC, hxS⟩ ↦ ?_⟩
  · have hxBS : x ∈ B ∩ S := (fundCircuit_subset_insert _ _ _ hx).resolve_left hxy
    refine ⟨(hB.indep.mem_fundCircuit_iff (hB.closure_eq ▸ hSE hyS) hyB).mpr ?_, hxBS.2⟩
    have hx_ind := (hBS_base.indep.mem_fundCircuit_iff hycl (fun h ↦ hyB h.1)).mp hx
    rw [restrict_indep_iff, hCind.contract_indep_iff, hset hxBS.2] at hx_ind; exact hx_ind.1.2
  · rw [hBS_base.indep.mem_fundCircuit_iff hycl (fun h ↦ hyB h.1),
      restrict_indep_iff, hCind.contract_indep_iff, hset hxS]
    exact ⟨⟨disjoint_left.mpr fun _ hz1 hz2 ↦
      hz1.1.elim (fun h ↦ hz2.2 (h ▸ hyS)) (fun h ↦ hz2.2 h.2),
      (hB.indep.mem_fundCircuit_iff (hB.closure_eq ▸ hSE hyS) hyB).mp hxFC⟩,
      sdiff_subset.trans (insert_subset hyS inter_subset_right)⟩

private lemma shortest_walk_nodup_and_chordless {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hmin : ∀ q : G.Walk u v, p.length ≤ q.length) :
    (∀ i j, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j) ∧
    (∀ i j, i ≤ p.length → j ≤ p.length → G.Adj (p.getVert i) (p.getVert j) →
      i + 1 = j ∨ j + 1 = i) := by
  refine ⟨fun i j hi hj hij ↦ by_contra fun hne ↦ ?_, fun i j hi hj hadj ↦ ?_⟩
  · have hlt : ∀ a b, a < b → b ≤ p.length → p.getVert a = p.getVert b → False :=
      fun a b hab hb heq ↦ by
        let q : G.Walk u v := (p.take a).append ((p.drop b).copy heq.symm rfl)
        have : q.length = a + (p.length - b) := by simp [q, min_eq_left (hab.le.trans hb)]
        have := hmin q; omega
    exact (lt_or_gt_of_ne hne).elim (fun h ↦ hlt i j h hj hij) (fun h ↦ hlt j i h hi hij.symm)
  · have hlt : ∀ a b, a + 1 < b → b ≤ p.length → G.Adj (p.getVert a) (p.getVert b) → False :=
      fun a b hab hb ha ↦ by
        let q : G.Walk u v := (p.take a).append (SimpleGraph.Walk.cons ha (p.drop b))
        have : q.length = a + (p.length - b + 1) := by
          simp [q, min_eq_left (by omega : a ≤ p.length)]
        have := hmin q; omega
    have hne : i ≠ j := fun h ↦ G.loopless.irrefl _ (h ▸ hadj)
    exact (lt_or_gt_of_ne hne).elim
      (fun h ↦ Or.inl (by_contra fun _ ↦ hlt i j (by omega) hj hadj))
      (fun h ↦ Or.inr (by_contra fun _ ↦ hlt j i (by omega) hi hadj.symm))

private lemma fundCircuit_contractElem_deleteElem_eq {α : Type*} {N : Matroid α}
    {B₁ : Set α} {v₁ u₁ y : α} (hB'' : N.IsBase (insert v₁ B₁))
    (hv₁ : v₁ ∉ B₁) (hu₁ : u₁ ∉ insert v₁ B₁)
    (hyE : y ∈ N.E) (hyv₁ : y ≠ v₁) (hyu₁ : y ≠ u₁) (hyB₁ : y ∉ B₁) :
    ((N ／ {v₁}) ＼ {u₁}).fundCircuit y B₁ = N.fundCircuit y (insert v₁ B₁) \ {v₁} := by
  set B'' := insert v₁ B₁; set N' := (N ／ {v₁}) ＼ {u₁}
  have hv₁_ind : N.Indep {v₁} := hB''.indep.subset (singleton_subset_iff.mpr (mem_insert _ _))
  have hv₁_nl : N.IsNonloop v₁ := indep_singleton.mp hv₁_ind
  have hB₁_con : (N ／ {v₁}).IsBase B₁ := hv₁_ind.contract_isBase_iff.mpr
    ⟨by simpa [union_singleton] using hB'', disjoint_singleton_right.mpr hv₁⟩
  have hB₁_base : N'.IsBase B₁ := delete_isBase_iff.mpr <|
    hB₁_con.indep.isBasis_of_subset_of_subset_closure
      (fun z hz ↦ ⟨⟨hB''.subset_ground (Or.inr hz), fun h ↦ hv₁ (h ▸ hz)⟩,
        fun h ↦ hu₁ (Or.inr (h ▸ hz))⟩) (sdiff_subset.trans hB₁_con.closure_eq.symm.subset)
  have hyN' : y ∈ N'.E := ⟨⟨hyE, hyv₁⟩, hyu₁⟩; have hyB'' : y ∉ B'' := by simp [B'', hyv₁, hyB₁]
  ext x; by_cases hxy : x = y; · subst hxy; simp [mem_fundCircuit, hyv₁]
  by_cases hxB₁ : x ∈ B₁
  · have hxv₁ : x ≠ v₁ := fun h ↦ hv₁ (h ▸ hxB₁)
    have hset : insert v₁ (insert y B₁ \ {x}) = insert y B'' \ {x} := by
      ext z; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff, B'']
      exact ⟨fun h ↦ h.elim (fun hz ↦ ⟨Or.inr (Or.inl hz), hz ▸ hxv₁.symm⟩)
          (fun ⟨hz, hzx⟩ ↦ ⟨hz.elim Or.inl (fun hb ↦ Or.inr (Or.inr hb)), hzx⟩),
        fun ⟨hz, hzx⟩ ↦ hz.elim (fun h ↦ Or.inr ⟨Or.inl h, hzx⟩)
          (fun h ↦ h.elim Or.inl (fun hb ↦ Or.inr ⟨Or.inr hb, hzx⟩))⟩
    have hdj_u₁ : Disjoint (insert y B₁ \ {x}) {u₁} :=
      disjoint_singleton_right.mpr fun h ↦ h.1.elim hyu₁.symm (fun hmem ↦ hu₁ (Or.inr hmem))
    have hv₁_not : v₁ ∉ insert y B₁ \ {x} := fun h ↦ h.1.elim hyv₁.symm hv₁
    rw [mem_sdiff, mem_singleton_iff, and_iff_left hxv₁,
      hB₁_base.indep.mem_fundCircuit_iff (hB₁_base.closure_eq ▸ hyN') hyB₁,
      hB''.indep.mem_fundCircuit_iff (hB''.closure_eq ▸ hyE) hyB'', delete_indep_iff,
      and_iff_left hdj_u₁, hv₁_nl.contractElem_indep_iff, and_iff_right hv₁_not, hset]
  · exact iff_of_false (fun hx ↦ hxB₁ ((N'.fundCircuit_subset_insert y B₁ hx).resolve_left hxy))
      (fun ⟨hx, hxv₁⟩ ↦ hxB₁ (((N.fundCircuit_subset_insert y B'' hx).resolve_left hxy).resolve_left
        hxv₁))

private lemma mem_circuit_of_fundCocircuit_inter {α : Type*} {N : Matroid α} {B C' : Set α}
    {a b c d : α} (hB : N.IsBase B) (hC' : N.IsCircuit C') (hC'4 : C' ⊆ {a, b, c, d})
    (hbB : b ∈ B) (haC' : a ∈ C') (haK : a ∈ N.fundCocircuit b B)
    (hcK : c ∉ N.fundCocircuit b B) (hdK : d ∉ N.fundCocircuit b B) : b ∈ C' := by
  by_contra hnot
  have hK : N.IsCocircuit (N.fundCocircuit b B) := fundCocircuit_isCocircuit hbB hB
  refine hC'.inter_isCocircuit_ne_singleton hK
    (Subset.antisymm (fun x ⟨hxC', hxK⟩ ↦ ?_) (singleton_subset_iff.mpr ⟨haC', haK⟩))
  rcases hC'4 hxC' with rfl | rfl | rfl | rfl
  exacts [mem_singleton _, False.elim (hnot hxC'), False.elim (hcK hxK), False.elim (hdK hxK)]

private lemma wheelTwo_minor_of_fundCircuit_path {α : Type*} :
    ∀ (m : ℕ) (N : Matroid α) [N.Finite] (B : Set α) (u v : Fin (m + 2) → α),
      N.IsBase B → Injective u → Injective v → Disjoint (range u) (range v) →
      B = range u → N.E \ B = range v → N.fundCircuit (v 0) B = {v 0, u 0} →
      (∀ i : Fin (m + 1), N.fundCircuit (v i.succ) B = {v i.succ, u i.castSucc, u i.succ}) →
      N.HasIsoMinor wheelTwo
  | 0, N, _, B, u, v, hB, hu, hv, hdisj, hB_eq, hE_eq, hfc0, hfcS => by
    have hE_union : N.E = range u ∪ range v := by
      rw [← hB_eq, ← hE_eq, union_sdiff_cancel hB.subset_ground]
    have hu_card : (range u).ncard = 2 := by
      rw [ncard_range_of_injective hu, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hv_card : (range v).ncard = 2 := by
      rw [ncard_range_of_injective hv, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hE_card : N.E.ncard = 4 := by
      rw [hE_union, ncard_union_eq hdisj (finite_range u) (finite_range v), hu_card, hv_card]
    have hrank : N.rank = 2 := by rw [← hB.ncard_eq_rank, hB_eq, hu_card]
    have hC0 : N.IsCircuit {v 0, u 0} := hfc0 ▸ hB.fundCircuit_isCircuit
      (hE_eq.symm ▸ mem_range_self 0).1 (hE_eq.symm ▸ mem_range_self 0).2
    have hC1 : N.IsCircuit {v 1, u 0, u 1} := by
      simpa using hfcS 0 ▸ hB.fundCircuit_isCircuit (hE_eq.symm ▸ mem_range_self 1).1
        (hE_eq.symm ▸ mem_range_self 1).2
    have hconn : N.Connected := connected_of_forall_circuitRel fun x hx y hy ↦ by
      have hto : ∀ z ∈ N.E, N.CircuitRel z (u 0) := fun z hz ↦ by
        rw [hE_union] at hz; rcases hz with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · fin_cases i; · exact circuitRel_refl (hB.subset_ground (hB_eq ▸ mem_range_self 0))
          · exact hC1.circuitRel (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
        · fin_cases j; · exact hC0.circuitRel (Or.inl rfl) (Or.inr rfl)
          · exact hC1.circuitRel (Or.inl rfl) (Or.inr (Or.inl rfl))
      exact (hto x hx).trans (hto y hy).symm
    have hnu : ¬ IsUniform N := fun hunif ↦ hC0.not_indep <| by
      have hne0 : v 0 ≠ u 0 := fun h ↦
        disjoint_left.mp hdisj (mem_range_self 0) (h.symm ▸ mem_range_self 0)
      rw [(isUniform_def N).mp hunif, unifOn_indep_iff, hrank, encard_pair hne0]
      exact ⟨hC0.subset_ground, le_rfl⟩
    exact (isIso_wheelTwo_of_rank_two_four_elem hE_card hrank hnu).hasIsoMinor
  | m + 1, N, _, B, u, v, hB, hu, hv, hdisj, hB_eq, hE_eq, hfc0, hfcS => by
    let idx0 : Fin (m + 3) := 0; let idx1 : Fin (m + 3) := (0 : Fin (m + 2)).succ
    let idx2 : Fin (m + 3) := ((0 : Fin (m + 1)).succ).succ
    have hidx01 : idx0 ≠ idx1 := Fin.ne_of_val_ne (by simp [idx0, idx1])
    have hidx12 : idx1 ≠ idx2 := Fin.ne_of_val_ne (by change (1 : ℕ) ≠ 2; omega)
    have hidx02 : idx0 ≠ idx2 := Fin.ne_of_val_ne (by change (0 : ℕ) ≠ 2; omega)
    have hne_uv : ∀ i j, u i ≠ v j := fun i j h ↦
      disjoint_left.mp hdisj (mem_range_self i) (h ▸ mem_range_self j)
    have hC1_eq : N.fundCircuit (v idx1) B = {v idx1, u idx0, u idx1} := hfcS 0
    have hC2_eq : N.fundCircuit (v idx2) B = {v idx2, u idx1, u idx2} := hfcS (0 : Fin (m + 1)).succ
    have hv1E : v idx1 ∈ N.E := (hE_eq.symm ▸ mem_range_self idx1).1
    have hv1B : v idx1 ∉ B := (hE_eq.symm ▸ mem_range_self idx1).2
    have hu1B : u idx1 ∈ B := hB_eq ▸ mem_range_self idx1
    have hC1 : N.IsCircuit {v idx1, u idx0, u idx1} := hC1_eq ▸ hB.fundCircuit_isCircuit hv1E hv1B
    have hC2 : N.IsCircuit {v idx2, u idx1, u idx2} := hC2_eq ▸ hB.fundCircuit_isCircuit
      (hE_eq.symm ▸ mem_range_self idx2).1 (hE_eq.symm ▸ mem_range_self idx2).2
    set B₁ : Set α := B \ {u idx1}; set B'' : Set α := insert (v idx1) B₁
    have hB''_ind : N.Indep B'' := by
      have h1 := (hB.indep.mem_fundCircuit_iff (hB.closure_eq ▸ hv1E) hv1B).mp
        (by rw [hC1_eq]; simp : u idx1 ∈ N.fundCircuit (v idx1) B)
      rwa [insert_sdiff_of_notMem _ (fun h ↦ hne_uv idx1 idx1 (mem_singleton_iff.mp h).symm)] at h1
    have hB'' : N.IsBase B'' := hB''_ind.isBase_of_eRk_ge (N.set_finite B'' hB''_ind.subset_ground)
      (by rw [hB''_ind.eRk_eq_encard, encard_insert_of_notMem (fun (h : v idx1 ∈ B₁) ↦ hv1B h.1),
        encard_sdiff_singleton_add_one hu1B, hB.encard_eq_eRank])
    set N' : Matroid α := (N ／ {v idx1}) ＼ {u idx1}
    have hB₁_base : N'.IsBase B₁ := by
      have hcon : (N ／ {v idx1}).IsBase B₁ :=
        (hB''.indep.subset (singleton_subset_iff.mpr (mem_insert _ _))).contract_isBase_iff.mpr
          ⟨by simpa [union_singleton] using hB'', disjoint_singleton_right.mpr (fun h ↦ hv1B h.1)⟩
      exact delete_isBase_iff.mpr <| hcon.indep.isBasis_of_subset_of_subset_closure
        (fun z hz ↦ ⟨⟨hB.subset_ground hz.1, fun h ↦ hv1B (h ▸ hz.1)⟩, hz.2⟩)
        (sdiff_subset.trans hcon.closure_eq.symm.subset)
    let skip : Fin (m + 2) → Fin (m + 3) := fun j ↦ if j.1 = 0 then 0 else j.succ
    have hskip_inj : Injective skip := fun i j hij ↦ by
      dsimp only [skip] at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · exact False.elim (by have := congr_arg Fin.val hij; simp at this)
      · exact False.elim (by have := congr_arg Fin.val hij; simp at this)
      · exact Fin.succ_injective _ hij
    have hskip_ne1 : ∀ j, skip j ≠ idx1 := fun j h ↦ by
      dsimp only [skip] at h; split_ifs at h with hj; · exact hidx01 h
      have hval := congr_arg Fin.val h; simp only [Fin.val_succ, idx1, Fin.val_zero] at hval; omega
    have hskip_range : range skip = univ \ {idx1} := by
      ext k; simp only [mem_range, mem_sdiff, mem_univ, mem_singleton_iff, true_and]
      refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ hskip_ne1 j, fun hk ↦ ?_⟩
      by_cases hk0 : k.1 = 0
      · exact ⟨0, by simp only [skip, Fin.val_zero, ↓reduceIte]; exact Fin.ext hk0.symm⟩
      · have hk1 : k.1 ≠ 1 := fun h ↦ hk (Fin.ext h)
        exact ⟨⟨k.1 - 1, by omega⟩, by
          dsimp only [skip]; rw [ite_eq_right (by omega : k.1 - 1 ≠ 0)]
          exact Fin.ext (by simp; omega)⟩
    let u' : Fin (m + 2) → α := u ∘ skip; let v' : Fin (m + 2) → α := v ∘ skip
    have hB₁_eq : B₁ = range u' := by
      ext x; simp only [B₁, mem_sdiff, hB_eq, mem_range, mem_singleton_iff, u', comp_apply]
      constructor
      · rintro ⟨⟨k, rfl⟩, hne⟩
        obtain ⟨j, hj⟩ : k ∈ range skip := hskip_range ▸ ⟨mem_univ _, fun h ↦ hne (congr_arg u h)⟩
        exact ⟨j, congr_arg u hj⟩
      · rintro ⟨j, rfl⟩; exact ⟨⟨skip j, rfl⟩, fun h ↦ hskip_ne1 j (hu h)⟩
    have hE'_eq : N'.E \ B₁ = range v' := by
      ext x; simp only [N', delete_ground, contract_ground, mem_sdiff, mem_singleton_iff, B₁,
        mem_range, v', comp_apply]
      constructor
      · rintro ⟨⟨⟨hxE, hxv1⟩, hxu1⟩, hnotB1⟩
        obtain ⟨k, rfl⟩ : x ∈ range v := hE_eq ▸ ⟨hxE, fun hxB ↦ hnotB1 ⟨hxB, hxu1⟩⟩
        obtain ⟨j, hj⟩ : k ∈ range skip := hskip_range ▸ ⟨mem_univ _, fun h ↦ hxv1 (congr_arg v h)⟩
        exact ⟨j, congr_arg v hj⟩
      · rintro ⟨j, rfl⟩
        exact ⟨⟨⟨(hE_eq.symm ▸ mem_range_self _).1, fun h ↦ hskip_ne1 j (hv h)⟩,
          (hne_uv idx1 (skip j)).symm⟩, fun h ↦ (hE_eq.symm ▸ mem_range_self _).2 h.1⟩
    have hfc_rel : ∀ j : Fin (m + 2),
        N'.fundCircuit (v' j) B₁ = N.fundCircuit (v' j) B'' \ {v idx1} := fun j ↦
      fundCircuit_contractElem_deleteElem_eq hB'' (fun h ↦ hv1B h.1)
        (by simp [B₁, hne_uv idx1 idx1]) ((hE_eq.symm ▸ mem_range_self _).1)
        (fun h ↦ hskip_ne1 j (hv h)) (hne_uv idx1 (skip j)).symm
        (fun h ↦ (hE_eq.symm ▸ mem_range_self _).2 h.1)
    have hfc0' : N'.fundCircuit (v' 0) B₁ = {v' 0, u' 0} := by
      rw [hfc_rel 0]; change N.fundCircuit (v idx0) B'' \ {v idx1} = {v idx0, u idx0}
      have hC0 : N.IsCircuit {v idx0, u idx0} := hfc0 ▸ hB.fundCircuit_isCircuit
        (hE_eq.symm ▸ mem_range_self idx0).1 (hE_eq.symm ▸ mem_range_self idx0).2
      rw [← hC0.eq_fundCircuit_of_subset hB''.indep (pair_subset (Or.inl rfl)
        (Or.inr (Or.inr ⟨hB_eq ▸ mem_range_self idx0, fun h ↦ hidx01 (hu h)⟩)))]
      exact sdiff_singleton_eq_self (by simp [hv.ne hidx01.symm, (hne_uv idx0 idx1).symm])
    have hC2_B'' : N.fundCircuit (v idx2) B'' = {v idx2, v idx1, u idx0, u idx2} := by
      obtain ⟨C', hC'sub, hC', hv2C'⟩ := hC2.strong_elimination hC1
        (show u idx1 ∈ ({v idx2, u idx1, u idx2} : Set α) by simp)
        (show u idx1 ∈ ({v idx1, u idx0, u idx1} : Set α) by simp)
        (show v idx2 ∈ ({v idx2, u idx1, u idx2} : Set α) by simp)
        (show v idx2 ∉ ({v idx1, u idx0, u idx1} : Set α) by
          simp [hv.ne hidx12.symm, (hne_uv _ _).symm])
      have hC'4 : C' ⊆ {v idx2, v idx1, u idx0, u idx2} := fun x hx ↦ by
        obtain ⟨hxU, hxu1⟩ := hC'sub hx; rcases hxU with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        exacts [Or.inl rfl, False.elim (hxu1 rfl), Or.inr (Or.inr (Or.inr rfl)),
          Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), False.elim (hxu1 rfl)]
      have hC'_eq : C' = N.fundCircuit (v idx2) B'' :=
        hC'.eq_fundCircuit_of_subset hB''.indep (hC'4.trans fun x hx ↦ by
          rcases hx with rfl | rfl | rfl | rfl
          exacts [Or.inl rfl, Or.inr (Or.inl rfl),
            Or.inr (Or.inr ⟨hB_eq ▸ mem_range_self idx0, fun h ↦ hidx01 (hu h)⟩),
            Or.inr (Or.inr ⟨hB_eq ▸ mem_range_self idx2, fun h ↦ hidx12.symm (hu h)⟩)])
      have hv1C' : v idx1 ∈ C' := by_contra fun hnot ↦ by
        have heq := hC'.eq_fundCircuit_of_subset hB.indep fun x hx ↦ by
          rcases hC'4 hx with rfl | rfl | rfl | rfl
          exacts [Or.inl rfl, False.elim (hnot hx), Or.inr (hB_eq ▸ mem_range_self idx0),
            Or.inr (hB_eq ▸ mem_range_self idx2)]
        rw [hC2_eq] at heq
        exact (hC'sub (heq.symm ▸ (by simp : u idx1 ∈ ({v idx2, u idx1, u idx2} : Set α)))).2 rfl
      have hu0B : u idx0 ∈ B := hB_eq ▸ mem_range_self idx0
      have hu2B : u idx2 ∈ B := hB_eq ▸ mem_range_self idx2
      have hu0C' : u idx0 ∈ C' := mem_circuit_of_fundCocircuit_inter
        (a := v idx1) (b := u idx0) (c := v idx2) (d := u idx2) hB hC'
        (hC'4.trans fun x h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp) hu0B hv1C'
        (hB.mem_fundCocircuit_iff_mem_fundCircuit.mpr (by rw [hC1_eq]; simp))
        (fun h ↦ by
          have hm := hB.mem_fundCocircuit_iff_mem_fundCircuit.mp h; rw [hC2_eq] at hm
          rcases hm with h1 | h2 | h3; exacts [hne_uv idx0 idx2 h1, hidx01 (hu h2), hidx02 (hu h3)])
        (fun h ↦ hidx02.symm (hu (mem_singleton_iff.mp
          (N.fundCocircuit_inter_eq hu0B ▸ ⟨h, hu2B⟩))))
      have hu2C' : u idx2 ∈ C' := mem_circuit_of_fundCocircuit_inter
        (a := v idx2) (b := u idx2) (c := v idx1) (d := u idx0) hB hC'
        (hC'4.trans fun x h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp) hu2B hv2C'
        (hB.mem_fundCocircuit_iff_mem_fundCircuit.mpr (by rw [hC2_eq]; simp))
        (fun h ↦ by
          have hm := hB.mem_fundCocircuit_iff_mem_fundCircuit.mp h; rw [hC1_eq] at hm
          rcases hm with h1 | h2 | h3
          exacts [hne_uv idx2 idx1 h1, hidx02.symm (hu h2), hidx12.symm (hu h3)])
        (fun h ↦ hidx02 (hu (mem_singleton_iff.mp (N.fundCocircuit_inter_eq hu2B ▸ ⟨h, hu0B⟩))))
      rw [← hC'_eq]; exact Subset.antisymm hC'4 (by rintro x (rfl | rfl | rfl | rfl) <;> assumption)
    have hfcS' : ∀ j : Fin (m + 1),
        N'.fundCircuit (v' j.succ) B₁ = {v' j.succ, u' j.castSucc, u' j.succ} := fun j ↦ by
      rw [hfc_rel j.succ]; cases j using Fin.cases with
      | zero =>
        change N.fundCircuit (v idx2) B'' \ {v idx1} = {v idx2, u idx0, u idx2}
        rw [hC2_B'']; ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hx, hne⟩ ↦ by
            rcases hx with rfl | rfl | rfl | rfl
            exacts [Or.inl rfl, False.elim (hne rfl), Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)],
          fun hx ↦ by
            rcases hx with rfl | rfl | rfl
            exacts [⟨Or.inl rfl, hv.ne hidx12.symm⟩,
              ⟨Or.inr (Or.inr (Or.inl rfl)), hne_uv idx0 idx1⟩,
              ⟨Or.inr (Or.inr (Or.inr rfl)), hne_uv idx2 idx1⟩]⟩
      | succ k =>
        rw [show v' k.succ.succ = v k.succ.succ.succ by simp [v', skip],
          show u' k.succ.castSucc = u k.succ.succ.castSucc by simp [u', skip],
          show u' k.succ.succ = u k.succ.succ.succ by simp [u', skip]]
        have hCk : N.IsCircuit {v k.succ.succ.succ, u k.succ.succ.castSucc, u k.succ.succ.succ} :=
          hfcS k.succ.succ ▸ hB.fundCircuit_isCircuit
            (hE_eq.symm ▸ mem_range_self _).1 (hE_eq.symm ▸ mem_range_self _).2
        have hne1_p : k.succ.succ.castSucc ≠ idx1 := fun h ↦ by
          have := congr_arg Fin.val h; simp [idx1] at this
        have hne1_c : k.succ.succ.succ ≠ idx1 := fun h ↦ by
          have := congr_arg Fin.val h; simp [idx1] at this
        rw [← hCk.eq_fundCircuit_of_subset hB''.indep (by
          rintro x (rfl | rfl | rfl)
          exacts [Or.inl rfl, Or.inr (Or.inr ⟨hB_eq ▸ mem_range_self _, fun h ↦ hne1_p (hu h)⟩),
            Or.inr (Or.inr ⟨hB_eq ▸ mem_range_self _, fun h ↦ hne1_c (hu h)⟩)])]
        exact sdiff_singleton_eq_self (by simp [hv.ne hne1_c.symm, (hne_uv _ _).symm])
    exact (contract_delete_isMinor N {v idx1} {u idx1}).hasIsoMinor.trans
      (wheelTwo_minor_of_fundCircuit_path m N' B₁ u' v' hB₁_base (hu.comp hskip_inj)
        (hv.comp hskip_inj)
        (hdisj.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))
        hB₁_eq hE'_eq hfc0' hfcS')

/-- Every finite connected non-uniform matroid contains `wheelTwo` as an isomorphic minor. -/
theorem connected_hasIsoMinor_wheelTwo_of_not_isUniform {α : Type*} {M : Matroid α}
    [M.Finite] [M.Connected] (hnu : ¬ IsUniform M) : M.HasIsoMinor wheelTwo := by
  classical
  obtain ⟨X, hXE, hXcard, hXdep⟩ : ∃ X ⊆ M.E, X.ncard ≤ M.rank ∧ ¬ M.Indep X := by
    by_contra hall; push Not at hall; apply hnu; rw [isUniform_def]
    refine ext_indep rfl fun I hIE ↦ ?_
    rw [unifOn_indep_iff, and_iff_right hIE, ← (M.set_finite I hIE).cast_ncard_eq, Nat.cast_le]
    exact ⟨fun hI ↦ by rw [← hI.rk_eq_ncard]; exact M.rk_le_rank I, hall I hIE⟩
  obtain ⟨C, hCX, hC⟩ := ((not_indep_iff hXE).mp hXdep).exists_isCircuit_subset
  have hCcard : C.ncard ≤ M.rank := (ncard_le_ncard hCX (M.set_finite X hXE)).trans hXcard
  obtain ⟨e, heC⟩ := hC.nonempty
  obtain ⟨B, hB, hCeB⟩ := (hC.sdiff_singleton_indep heC).exists_isBase_superset
  have heE : e ∈ M.E := hC.subset_ground heC
  have heB : e ∉ B := fun heB' ↦ hC.not_indep (hB.indep.subset fun x hx ↦
    if hxe : x = e then hxe ▸ heB' else hCeB ⟨hx, hxe⟩)
  have hfc_e : M.fundCircuit e B = C := (hC.eq_fundCircuit_of_subset hB.indep fun x hx ↦
    if hxe : x = e then Or.inl hxe else Or.inr (hCeB ⟨hx, hxe⟩)).symm
  obtain ⟨f, hfB, hfCe⟩ : (B \ (C \ {e})).Nonempty := sdiff_nonempty.mpr fun hsub ↦ by
    have h1 := ncard_sdiff_singleton_add_one heC (M.set_finite C hC.subset_ground)
    have h2 := ncard_le_ncard hsub (M.set_finite (C \ {e}) (sdiff_subset.trans hC.subset_ground))
    rw [hB.ncard_eq_rank] at h2; omega
  have hfE : f ∈ M.E := hB.subset_ground hfB
  have hne_adj : ¬ (M.fundamentalGraph B).Adj e f := fun h ↦ (fundamentalGraph_adj_iff M B e f).mp
    h |>.elim (fun h ↦ heB h.1) fun h ↦ hfCe ⟨hfc_e ▸ h.2.2, fun hfe ↦ heB (hfe ▸ hfB)⟩
  have : M.Nonempty := ⟨⟨e, heE⟩⟩; set G : SimpleGraph M.E := (M.fundamentalGraph B).induce M.E
  have hreach := ((connected_iff_fundamentalGraph_connected hB).mp inferInstance) ⟨e, heE⟩ ⟨f, hfE⟩
  let L : Set ℕ := {n | ∃ q : G.Walk ⟨e, heE⟩ ⟨f, hfE⟩, q.length = n}
  have hLne : L.Nonempty := let ⟨q⟩ := hreach; ⟨q.length, q, rfl⟩
  obtain ⟨p, hp_len⟩ : ∃ p : G.Walk ⟨e, heE⟩ ⟨f, hfE⟩, p.length = sInf L := Nat.sInf_mem hLne
  obtain ⟨hp_inj, hp_chord⟩ := shortest_walk_nodup_and_chordless p fun q ↦
    hp_len ▸ Nat.sInf_le ⟨q, rfl⟩
  have hparity : ∀ k ≤ p.length, (p.getVert k).1 ∈ B ↔ Odd k := fun k ↦ by
    induction k with
    | zero => intro _; simp [heB]
    | succ k ih =>
      intro hk; have hprev := ih (by omega)
      have hadj := (fundamentalGraph_adj_iff M B _ _).mp (p.adj_getVert_succ (i := k) (by omega))
      rw [Nat.odd_add_one]
      exact ⟨fun h1 hodd ↦ hadj.elim (fun h ↦ h.2.1.2 h1) (fun h ↦ h.2.1.2 (hprev.mpr hodd)),
        fun hnot ↦ hadj.elim (fun h ↦ False.elim (hnot (hprev.mp h.1))) (fun h ↦ h.1)⟩
  have hlen_odd : Odd p.length := (hparity p.length le_rfl).mp (by simp [hfB])
  have hlen_ne1 : p.length ≠ 1 := fun h1 ↦ hne_adj <| by
    have hadj : (M.fundamentalGraph B).Adj (p.getVert 0).1 (p.getVert 1).1 :=
      p.adj_getVert_succ (by omega)
    rwa [SimpleGraph.Walk.getVert_zero, ← h1, SimpleGraph.Walk.getVert_length] at hadj
  obtain ⟨r, hr⟩ := hlen_odd; set m : ℕ := r - 1; have hplen : p.length = 2 * m + 3 := by omega
  let v : Fin (m + 2) → α := fun i ↦ (p.getVert (2 * i.1)).1
  let u : Fin (m + 2) → α := fun i ↦ (p.getVert (2 * i.1 + 1)).1
  have hu_inj : Injective u := fun i j hij ↦ Fin.ext (by
    have := hp_inj (2 * i.1 + 1) (2 * j.1 + 1) (by omega) (by omega) (Subtype.ext hij); omega)
  have hv_inj : Injective v := fun i j hij ↦ Fin.ext (by
    have := hp_inj (2 * i.1) (2 * j.1) (by omega) (by omega) (Subtype.ext hij); omega)
  have huB : ∀ i, u i ∈ B := fun i ↦ (hparity (2 * i.1 + 1) (by omega)).mpr ⟨i.1, rfl⟩
  have hvB : ∀ i, v i ∉ B := fun i h ↦ by
    obtain ⟨t, ht⟩ := (hparity (2 * i.1) (by omega)).mp h; omega
  have hdisj : Disjoint (range u) (range v) :=
    disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ hvB j (hj ▸ hi ▸ huB i)
  set S : Set α := range u ∪ range v
  have hSE : S ⊆ M.E := fun _ h ↦ h.elim (fun ⟨_, h⟩ ↦ h ▸ (p.getVert _).2)
    (fun ⟨_, h⟩ ↦ h ▸ (p.getVert _).2)
  have hBS_eq : B ∩ S = range u := Set.ext fun _ ↦
    ⟨fun ⟨hxB, h⟩ ↦ h.elim id fun ⟨j, hj⟩ ↦ False.elim (hvB j (hj ▸ hxB)),
      fun ⟨i, hi⟩ ↦ ⟨hi ▸ huB i, Or.inl ⟨i, hi⟩⟩⟩
  have hS_sdiff : S \ (B ∩ S) = range v := Set.ext fun _ ↦
    ⟨fun ⟨h, hn⟩ ↦ h.elim (fun ⟨i, hi⟩ ↦ False.elim (hn ⟨hi ▸ huB i, Or.inl ⟨i, hi⟩⟩)) id,
      fun ⟨j, hj⟩ ↦ ⟨Or.inr ⟨j, hj⟩, fun h ↦ hvB j (hj ▸ h.1)⟩⟩
  set N : Matroid α := (M ／ (B \ S)) ↾ S
  have hS_sub_con : S ⊆ (M ／ (B \ S)).E := by
    rw [contract_ground]; exact subset_sdiff.mpr ⟨hSE, disjoint_sdiff_right⟩
  have hN_minor : N ≤m M := by
    rw [show N = (M ／ (B \ S)) ＼ ((M ／ (B \ S)).E \ S) by
      rw [delete_eq_restrict, sdiff_sdiff_cancel_left hS_sub_con]]
    exact contract_delete_isMinor _ _ _
  have : N.Finite := ⟨M.set_finite S hSE⟩
  have hB_con : (M ／ (B \ S)).IsBase (B ∩ S) :=
    (hB.indep.subset sdiff_subset).contract_isBase_iff.mpr
      ⟨by rwa [inter_union_sdiff], disjoint_sdiff_right.mono_left inter_subset_right⟩
  have hN_base : N.IsBase (B ∩ S) :=
    (restrict_indep_iff.mpr ⟨hB_con.indep, inter_subset_right⟩).isBase_of_forall_insert
      fun x hx ↦ by
        rw [restrict_ground_eq] at hx; rw [restrict_indep_iff, not_and]
        exact fun hI ↦ absurd (hB_con.insert_dep ⟨hS_sub_con hx.1, hx.2⟩).not_indep (not_not.mpr hI)
  have hfc_u_iff : ∀ (i j : Fin (m + 2)),
      u j ∈ M.fundCircuit (v i) B ↔ 2 * j.1 + 1 + 1 = 2 * i.1 ∨ 2 * i.1 + 1 = 2 * j.1 + 1 :=
    fun i j ↦ ⟨fun hmem ↦ (hp_chord (2 * i.1) (2 * j.1 + 1) (by omega) (by omega)
        (Or.inr ⟨huB j, ⟨(p.getVert _).2, hvB i⟩, hmem⟩)).symm, fun h ↦ h.elim
      (fun h ↦ (by simpa [h] using p.adj_getVert_succ (i := 2 * j.1 + 1) (by omega) :
        G.Adj (p.getVert (2 * j.1 + 1)) (p.getVert (2 * i.1))).elim
        (fun h' ↦ h'.2.2) (fun h' ↦ False.elim (hvB i h'.1)))
      (fun h ↦ (by simpa [h] using p.adj_getVert_succ (i := 2 * i.1) (by omega) :
        G.Adj (p.getVert (2 * i.1)) (p.getVert (2 * j.1 + 1))).elim
        (fun h' ↦ False.elim (hvB i h'.1)) (fun h' ↦ h'.2.2))⟩
  have hfc0 : N.fundCircuit (v 0) (B ∩ S) = {v 0, u 0} := by
    rw [fundCircuit_contract_restrict_eq' hB hSE (Or.inr (mem_range_self 0)) (hvB 0)]
    ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hxFC, hxS⟩ ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl
      exacts [⟨M.mem_fundCircuit _ _, Or.inr (mem_range_self 0)⟩,
        ⟨(hfc_u_iff 0 0).mpr (Or.inr rfl), Or.inl (mem_range_self 0)⟩]⟩
    by_cases hxv : x = v 0; · exact Or.inl hxv
    obtain ⟨j, rfl⟩ : x ∈ range u :=
      hBS_eq ▸ ⟨(M.fundCircuit_subset_insert (v 0) B hxFC).resolve_left hxv, hxS⟩
    exact Or.inr (congr_arg u (Fin.ext (by have h := (hfc_u_iff 0 j).mp hxFC; simp at h; omega)))
  have hfcS : ∀ i : Fin (m + 1),
      N.fundCircuit (v i.succ) (B ∩ S) = {v i.succ, u i.castSucc, u i.succ} := fun i ↦ by
    rw [fundCircuit_contract_restrict_eq' hB hSE (Or.inr (mem_range_self i.succ)) (hvB i.succ)]
    ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hxFC, hxS⟩ ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl | rfl
      exacts [⟨M.mem_fundCircuit _ _, Or.inr (mem_range_self _)⟩,
        ⟨(hfc_u_iff i.succ i.castSucc).mpr (Or.inl (by simp; omega)), Or.inl (mem_range_self _)⟩,
        ⟨(hfc_u_iff i.succ i.succ).mpr (Or.inr (by simp)), Or.inl (mem_range_self _)⟩]⟩
    by_cases hxv : x = v i.succ; · exact Or.inl hxv
    obtain ⟨j, rfl⟩ : x ∈ range u :=
      hBS_eq ▸ ⟨(M.fundCircuit_subset_insert (v i.succ) B hxFC).resolve_left hxv, hxS⟩
    have hcond := (hfc_u_iff i.succ j).mp hxFC; simp only [Fin.val_succ] at hcond
    exact hcond.elim (fun _ ↦ Or.inr (Or.inl (congr_arg u (Fin.ext (by simp; omega)))))
      (fun _ ↦ Or.inr (Or.inr (congr_arg u (Fin.ext (by simp; omega)))))
  exact hN_minor.hasIsoMinor.trans (wheelTwo_minor_of_fundCircuit_path m N (B ∩ S) u v hN_base
    hu_inj hv_inj hdisj hBS_eq (by rw [restrict_ground_eq]; exact hS_sdiff) hfc0 hfcS)

end WheelTwo
end Papers.arxiv_2202_04371
