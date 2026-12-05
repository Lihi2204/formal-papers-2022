module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz, "Data
   Synchronization: A Complete Theoretical Solution for Filesystems", arXiv:2210.04565 (v1),
   https://arxiv.org/abs/2210.04565. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2210_04565.ConflictTheory
public import «Papers».arxiv_2210_04565.UpdateDetector

import Mathlib.Tactic.FinCases

/-!
# Synchronization Algorithms (`alg:1`, `alg:2`), Section 2 Conditions, and Figures 3–5

This module formalizes Section 6.2 (Algorithms 1 and 2, Invariants 1–3, termination, soundness,
and completeness), the Section 2 synchronization conditions `C0`–`C2`, and the concrete 9-node
model of Figures 3–5 of Elod P. Csirmaz and Laszlo Csirmaz, *Data Synchronization: A Complete
Theoretical Solution for Filesystems* (`arXiv:2210.04565v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.04565».isMerger_conflictFree_right_iff`,
  `Papers.«arxiv-2210.04565».isMerger_conflictFree_left_iff`: characterization of mergers after
  eliminating commands in conflict with a chosen winner.
- `Papers.«arxiv-2210.04565».Alg2Invariants`, `Papers.«arxiv-2210.04565».Alg2Step`,
  `Papers.«arxiv-2210.04565».conflictCount`: state invariants, nondeterministic resolution
  steps, and decreasing conflict-count measure for Algorithm 2 (`alg:2`).
- `Papers.«arxiv-2210.04565».alg2_soundness`, `Papers.«arxiv-2210.04565».alg2_completeness`,
  `Papers.«arxiv-2210.04565».alg2_exists_run`, `Papers.«arxiv-2210.04565».alg2_guided_exists_run`,
  `Papers.«arxiv-2210.04565».runAlg2Guided`: correctness and guided execution of Algorithm 2.
- `Papers.«arxiv-2210.04565».runAlg1`, `Papers.«arxiv-2210.04565».alg1_soundness`,
  `Papers.«arxiv-2210.04565».alg1_completeness`,
  `Papers.«arxiv-2210.04565».isMerger_satisfies_C0_C1_C2`,
  `Papers.«arxiv-2210.04565».not_isMerger_empty_of_nonempty`: Algorithm 1 (`alg:1`),
  equivalence of `IsMerger` with Section 2 conditions `C0`–`C2`, and non-vacuity.
- `Papers.«arxiv-2210.04565».figNs`, `Papers.«arxiv-2210.04565».figPhi`, `figPhi1`, `figPhi2`,
  `figA`, `figB`, `figM1`, `figM2`, `figM3`, `fig_alg2_trace`: concrete 9-node model of
  Figures 3–5 with verified mergers and a 3-step `Alg2Step` trace.

## Source correspondence

- Conditions `C0`–`C2` (`data-sync.tex:425-450`): `isMerger_satisfies_C0_C1_C2`,
  `not_isMerger_empty_of_nonempty`.
- Algorithm 1 (`alg:1`, `data-sync.tex:1681-1696`): `runAlg1`, `alg1_soundness`,
  `alg1_completeness`, `runAlg1_eq`.
- Algorithm 2 and Invariants 1–3 (`alg:2`, `data-sync.tex:1773-1859`):
  `isMerger_conflictFree_right_iff`, `isMerger_conflictFree_left_iff`, `Alg2Invariants`,
  `Alg2Step`, `conflictCount`, `alg2Step_conflictCount_lt`, `alg2_init_invariants`,
  `alg2Step_preserves_invariants`, `alg2_guided_conflict_exists`, `alg2_soundness`,
  `alg2_completeness`, `alg2_exists_run`, `alg2_guided_exists_run`, `runAlg2Guided`.
- Concrete 9-node example (`data-sync.tex:166-185, 1017-1053, 1170-1206, 1446-1528,
  1804-1813`): `figParent`, `figNs`, `figPhi`, `figPhi1`, `figPhi2`, `figA`, `figB`,
  `fig_stateDiffCmds_A`, `fig_stateDiffCmds_B`, `figM1`–`figM3`, `figMerged1`–`figMerged3`,
  `fig_alg2_trace`.
-/

namespace Papers.arxiv_2210_04565

public section

variable {N F : Type*} (ns : Namespace N)

/-! ### 1. SubCanonical Reflexivity and Conflict-Removal Merger Characterization -/

private theorem exists_isMerger_superset [DecidableEq N] [DecidableEq F]
    (A B : Finset (Cmd N F)) :
    ∀ (n : Nat) (M₀ : Finset (Cmd N F)),
      IsCanonicalSet ns M₀ → M₀ ⊆ A ∪ B → ((A ∪ B) \ M₀).card ≤ n →
      ∃ M : Finset (Cmd N F), IsMerger ns A B M ∧ M₀ ⊆ M := by
  intro n
  induction n with
  | zero =>
    intro M₀ hcan hsub hcard
    have heq : M₀ = A ∪ B := Finset.Subset.antisymm hsub
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)))
    exact ⟨M₀, (isMerger_def ns A B M₀).mpr ⟨hcan, hsub, fun M' _ hsub' hM0' ↦
      Finset.Subset.antisymm (heq ▸ hsub') hM0'⟩, Finset.Subset.rfl⟩
  | succ n ih =>
    intro M₀ hcan hsub hcard
    by_cases hmax : ∃ M', IsCanonicalSet ns M' ∧ M' ⊆ A ∪ B ∧ M₀ ⊆ M' ∧ M' ≠ M₀
    · obtain ⟨M', hcan', hsub', hM0', hne⟩ := hmax
      obtain ⟨x, hxM', hxM0⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hM0', hne.symm⟩)
      have hssub : (A ∪ B) \ M' ⊂ (A ∪ B) \ M₀ :=
        (Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff Finset.Subset.rfl hM0')).mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨hsub' hxM', hxM0⟩, fun hx ↦ (Finset.mem_sdiff.mp hx).2 hxM'⟩
      obtain ⟨M, hM, hM'⟩ := ih M' hcan' hsub' (by have := Finset.card_lt_card hssub; omega)
      exact ⟨M, hM, hM0'.trans hM'⟩
    · exact ⟨M₀, (isMerger_def ns A B M₀).mpr ⟨hcan, hsub, fun M' hcan' hsub' hM0' ↦
        by_contra fun hne ↦ hmax ⟨M', hcan', hsub', hM0', hne⟩⟩, Finset.Subset.rfl⟩

private theorem refluent_of_subCanonical_left [DecidableEq N] [DecidableEq F]
    {A A' B : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    (hsub : SubCanonical ns A' A) (href : Refluent ns A B) :
    Refluent ns A' B := by
  obtain ⟨Φ, hΦA, hΦB⟩ := (refluent_def ns A B).mp href
  exact (refluent_def ns A' B).mpr ⟨Φ, setApplicable_of_subCanonical ns hA hsub hΦA, hΦB⟩

private theorem refluent_of_subCanonical_right [DecidableEq N] [DecidableEq F]
    {A B B' : Finset (Cmd N F)} (hB : IsCanonicalSet ns B)
    (hsub : SubCanonical ns B' B) (href : Refluent ns A B) :
    Refluent ns A B' :=
  (refluent_of_subCanonical_left ns hB hsub href.symm).symm

/-- Every canonical set is an initial segment of itself (`A ⋐ A`). -/
theorem subCanonical_refl [DecidableEq N] [DecidableEq F] {A : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) : SubCanonical ns A A :=
  (prop5_subCanonical_iff ns hA Finset.Subset.rfl).mpr fun _ _ hσ _ _ ↦ hσ

/-- Removing all commands in `B` that conflict with `σ ∈ A` restricts the mergers to precisely
those mergers of `(A, B)` containing `σ`. -/
theorem isMerger_conflictFree_right_iff [DecidableEq N] [DecidableEq F]
    {A B M : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    (hdisj : Disjoint A B) (href : Refluent ns A B) {σ : Cmd N F} (hσ : σ ∈ A) :
    IsMerger ns A (conflictFree ns B σ) M ↔ IsMerger ns A B M ∧ σ ∈ M := by
  let B' := conflictFree ns B σ
  have hsubB : SubCanonical ns B' B := conflictFree_subCanonical ns hA hB hdisj href hσ
  have hB'_can : IsCanonicalSet ns B' := (prop5_canonical_of_subCanonical ns hB hsubB).1
  have hB'_sub : B' ⊆ B := conflictFree_subset ns B σ
  have hdisj' : Disjoint A B' := hdisj.mono_right hB'_sub
  have href' : Refluent ns A B' := refluent_of_subCanonical_right ns hB hsubB href
  constructor
  · intro hM'
    obtain ⟨hM_can, hM_sub', hM_max'⟩ := (isMerger_def ns A B' M).mp hM'
    have hnone : conflictSet ns B' σ = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ ?_
      rw [mem_conflictSet, mem_conflictFree, inConflict_def] at hτ
      exact hτ.2 hτ.1.2
    have hσM : σ ∈ M := prop_indep ns hA hB'_can hdisj' href' hM' hσ hnone
    have hM_sub : M ⊆ A ∪ B := hM_sub'.trans
      (Finset.union_subset Finset.subset_union_left (hB'_sub.trans Finset.subset_union_right))
    refine ⟨(isMerger_def ns A B M).mpr ⟨hM_can, hM_sub, fun M' hM'_can hM'_sub hM_M' ↦ ?_⟩, hσM⟩
    refine hM_max' M' hM'_can (fun x hxM' ↦ ?_) hM_M'
    rcases Finset.mem_union.mp (hM'_sub hxM') with hxA | hxB
    · exact Finset.mem_union_left B' hxA
    · refine Finset.mem_union_right A ((mem_conflictFree ns).mpr ⟨hxB, ?_⟩)
      by_contra hnc
      exact canonical_not_both_in_conflict ns hA hB hdisj href hM'_can hM'_sub hσ hxB
        ((inConflict_def ns _ _).mpr hnc) ⟨hM_M' hσM, hxM'⟩
  · rintro ⟨hM, hσM⟩
    obtain ⟨hM_can, hM_sub, hM_max⟩ := (isMerger_def ns A B M).mp hM
    have hM_sub' : M ⊆ A ∪ B' := by
      intro x hxM
      rcases Finset.mem_union.mp (hM_sub hxM) with hxA | hxB
      · exact Finset.mem_union_left B' hxA
      · refine Finset.mem_union_right A ((mem_conflictFree ns).mpr ⟨hxB, ?_⟩)
        by_contra hnc
        exact prop_conflict_AB ns hA hB hdisj href hM hσ hxB
          ((inConflict_def ns _ _).mpr hnc) ⟨hσM, hxM⟩
    refine (isMerger_def ns A B' M).mpr ⟨hM_can, hM_sub', fun M' hM'_can hM'_sub' hM_M' ↦ ?_⟩
    exact hM_max M' hM'_can
      (hM'_sub'.trans (Finset.union_subset Finset.subset_union_left
        (hB'_sub.trans Finset.subset_union_right))) hM_M'

/-- Symmetric version of `isMerger_conflictFree_right_iff` for `τ ∈ B`. -/
theorem isMerger_conflictFree_left_iff [DecidableEq N] [DecidableEq F]
    {A B M : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    (hdisj : Disjoint A B) (href : Refluent ns A B) {τ : Cmd N F} (hτ : τ ∈ B) :
    IsMerger ns (conflictFree ns A τ) B M ↔ IsMerger ns A B M ∧ τ ∈ M := by
  have hiff := isMerger_conflictFree_right_iff ns hB hA hdisj.symm href.symm hτ (M := M)
  exact ⟨fun h ↦ let ⟨h1, h2⟩ := hiff.mp h.symm; ⟨h1.symm, h2⟩,
    fun ⟨h1, h2⟩ ↦ (hiff.mpr ⟨h1.symm, h2⟩).symm⟩

/-! ### 2. Algorithm 2: Invariants, Resolution Steps, Termination, Soundness, Completeness -/

/-- State invariants 1–3 maintained by Algorithm 2 (`alg:2`) relative to initial disjoint refluent
canonical sets `A₀, B₀` and optional target merger `M₀`. -/
def Alg2Invariants [DecidableEq N] [DecidableEq F]
    (A₀ B₀ : Finset (Cmd N F)) (M₀ : Option (Finset (Cmd N F)))
    (A B : Finset (Cmd N F)) : Prop :=
  SubCanonical ns A A₀ ∧
  SubCanonical ns B B₀ ∧
  (∀ M, IsMerger ns A B M → IsMerger ns A₀ B₀ M) ∧
  (∀ M, M₀ = some M → IsMerger ns A B M)

theorem alg2Invariants_def [DecidableEq N] [DecidableEq F]
    (A₀ B₀ : Finset (Cmd N F)) (M₀ : Option (Finset (Cmd N F)))
    (A B : Finset (Cmd N F)) :
    Alg2Invariants ns A₀ B₀ M₀ A B ↔
      SubCanonical ns A A₀ ∧
      SubCanonical ns B B₀ ∧
      (∀ M, IsMerger ns A B M → IsMerger ns A₀ B₀ M) ∧
      (∀ M, M₀ = some M → IsMerger ns A B M) := Iff.rfl

theorem Alg2Invariants.canonical_left [DecidableEq N] [DecidableEq F]
    {A₀ B₀ A B : Finset (Cmd N F)} {M₀ : Option (Finset (Cmd N F))}
    (hA₀ : IsCanonicalSet ns A₀) (hinv : Alg2Invariants ns A₀ B₀ M₀ A B) :
    IsCanonicalSet ns A :=
  (prop5_canonical_of_subCanonical ns hA₀ ((alg2Invariants_def ns A₀ B₀ M₀ A B).mp hinv).1).1

theorem Alg2Invariants.canonical_right [DecidableEq N] [DecidableEq F]
    {A₀ B₀ A B : Finset (Cmd N F)} {M₀ : Option (Finset (Cmd N F))}
    (hB₀ : IsCanonicalSet ns B₀) (hinv : Alg2Invariants ns A₀ B₀ M₀ A B) :
    IsCanonicalSet ns B :=
  (prop5_canonical_of_subCanonical ns hB₀ ((alg2Invariants_def ns A₀ B₀ M₀ A B).mp hinv).2.1).1

theorem Alg2Invariants.disjoint [DecidableEq N] [DecidableEq F]
    {A₀ B₀ A B : Finset (Cmd N F)} {M₀ : Option (Finset (Cmd N F))}
    (hdisj₀ : Disjoint A₀ B₀) (hinv : Alg2Invariants ns A₀ B₀ M₀ A B) :
    Disjoint A B := by
  have hinv' := (alg2Invariants_def ns A₀ B₀ M₀ A B).mp hinv
  exact hdisj₀.mono ((subCanonical_def ns A A₀).mp hinv'.1).1
    ((subCanonical_def ns B B₀).mp hinv'.2.1).1

theorem Alg2Invariants.refluent [DecidableEq N] [DecidableEq F]
    {A₀ B₀ A B : Finset (Cmd N F)} {M₀ : Option (Finset (Cmd N F))}
    (hA₀ : IsCanonicalSet ns A₀) (hB₀ : IsCanonicalSet ns B₀) (href₀ : Refluent ns A₀ B₀)
    (hinv : Alg2Invariants ns A₀ B₀ M₀ A B) :
    Refluent ns A B := by
  have hinv' := (alg2Invariants_def ns A₀ B₀ M₀ A B).mp hinv
  exact refluent_of_subCanonical_right ns hB₀ hinv'.2.1
    (refluent_of_subCanonical_left ns hA₀ hinv'.1 href₀)

/-- One nondeterministic conflict-resolution iteration of Algorithm 2 (`alg:2`), optionally guided
by a target merger `M₀`. -/
inductive Alg2Step [DecidableEq N] [DecidableEq F] (M₀ : Option (Finset (Cmd N F))) :
    Finset (Cmd N F) × Finset (Cmd N F) → Finset (Cmd N F) × Finset (Cmd N F) → Prop
  | resolveLeft {A B : Finset (Cmd N F)} {σ τ : Cmd N F} :
      σ ∈ A → τ ∈ B → InConflict ns σ τ → (∀ M, M₀ = some M → σ ∈ M) →
      Alg2Step M₀ (A, B) (A, conflictFree ns B σ)
  | resolveRight {A B : Finset (Cmd N F)} {σ τ : Cmd N F} :
      σ ∈ A → τ ∈ B → InConflict ns σ τ → (∀ M, M₀ = some M → τ ∈ M) →
      Alg2Step M₀ (A, B) (conflictFree ns A τ, B)

/-- Number of conflicting command pairs `(σ, τ) ∈ A × B` (the termination measure for `alg:2`). -/
noncomputable def conflictCount (A B : Finset (Cmd N F)) : Nat := by
  classical
  exact ((A ×ˢ B).filter (fun p ↦ InConflict ns p.1 p.2)).card

theorem conflictCount_eq_zero_iff {A B : Finset (Cmd N F)} :
    conflictCount ns A B = 0 ↔ ∀ σ ∈ A, ∀ τ ∈ B, ¬ InConflict ns σ τ := by
  classical
  simp only [conflictCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_product]
  constructor
  · intro h σ hσ τ hτ
    exact @h (σ, τ) ⟨hσ, hτ⟩
  · rintro h ⟨σ, τ⟩ ⟨hσ, hτ⟩
    exact h σ hσ τ hτ

/-- Every step of Algorithm 2 strictly decreases `conflictCount`. -/
theorem alg2Step_conflictCount_lt [DecidableEq N] [DecidableEq F]
    {M₀ : Option (Finset (Cmd N F))} {A B A' B' : Finset (Cmd N F)}
    (hstep : Alg2Step ns M₀ (A, B) (A', B')) :
    conflictCount ns A' B' < conflictCount ns A B := by
  classical
  cases hstep with
  | @resolveLeft A B σ τ hσ hτ hconf _ =>
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨(σ, τ), ?_, ?_⟩)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_conflictFree] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.1⟩, hp.2⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hσ, hτ⟩, hconf⟩
    · simp only [Finset.mem_filter, Finset.mem_product, mem_conflictFree, not_and]
      intro hmem _
      exact (inConflict_def ns σ τ).mp hconf hmem.2.2
  | @resolveRight A B σ τ hσ hτ hconf _ =>
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨(σ, τ), ?_, ?_⟩)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_conflictFree] at hp ⊢
      exact ⟨⟨hp.1.1.1, hp.1.2⟩, hp.2⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hσ, hτ⟩, hconf⟩
    · simp only [Finset.mem_filter, Finset.mem_product, mem_conflictFree, not_and]
      intro hmem _
      exact (inConflict_def ns τ σ).mp (inConflict_symm ns hconf) hmem.1.2

/-- After initialization, `(A₀, B₀)` satisfies `Alg2Invariants`. -/
theorem alg2_init_invariants [DecidableEq N] [DecidableEq F]
    {A₀ B₀ : Finset (Cmd N F)} (hA₀ : IsCanonicalSet ns A₀) (hB₀ : IsCanonicalSet ns B₀)
    {M₀ : Option (Finset (Cmd N F))} (hM₀ : ∀ M, M₀ = some M → IsMerger ns A₀ B₀ M) :
    Alg2Invariants ns A₀ B₀ M₀ A₀ B₀ :=
  ⟨subCanonical_refl ns hA₀, subCanonical_refl ns hB₀, fun _ h ↦ h, hM₀⟩

/-- Every step of Algorithm 2 preserves `Alg2Invariants`. -/
theorem alg2Step_preserves_invariants [DecidableEq N] [DecidableEq F]
    {A₀ B₀ : Finset (Cmd N F)} (hA₀ : IsCanonicalSet ns A₀) (hB₀ : IsCanonicalSet ns B₀)
    (hdisj₀ : Disjoint A₀ B₀) (href₀ : Refluent ns A₀ B₀)
    {M₀ : Option (Finset (Cmd N F))} {A B A' B' : Finset (Cmd N F)}
    (hinv : Alg2Invariants ns A₀ B₀ M₀ A B)
    (hstep : Alg2Step ns M₀ (A, B) (A', B')) :
    Alg2Invariants ns A₀ B₀ M₀ A' B' := by
  have hA := hinv.canonical_left ns hA₀
  have hB := hinv.canonical_right ns hB₀
  have hdisj := hinv.disjoint ns hdisj₀
  have href := hinv.refluent ns hA₀ hB₀ href₀
  obtain ⟨hAA₀, hBB₀, hlift, htarget⟩ := (alg2Invariants_def ns A₀ B₀ M₀ A B).mp hinv
  cases hstep with
  | @resolveLeft _ _ σ τ hσ _ _ hwin =>
    have hsubB : SubCanonical ns (conflictFree ns B σ) B :=
      conflictFree_subCanonical ns hA hB hdisj href hσ
    have hiff := fun M ↦ isMerger_conflictFree_right_iff ns hA hB hdisj href hσ (M := M)
    refine ⟨hAA₀, subCanonical_trans ns hB₀ hsubB hBB₀, ?_, ?_⟩
    · intro M hM
      exact hlift M ((hiff M).mp hM).1
    · intro M heq
      exact (hiff M).mpr ⟨htarget M heq, hwin M heq⟩
  | @resolveRight _ _ σ τ _ hτ _ hwin =>
    have hsubA : SubCanonical ns (conflictFree ns A τ) A :=
      conflictFree_subCanonical ns hB hA hdisj.symm href.symm hτ
    have hiff := fun M ↦ isMerger_conflictFree_left_iff ns hA hB hdisj href hτ (M := M)
    refine ⟨subCanonical_trans ns hA₀ hsubA hAA₀, hBB₀, ?_, ?_⟩
    · intro M hM
      exact hlift M ((hiff M).mp hM).1
    · intro M heq
      exact (hiff M).mpr ⟨htarget M heq, hwin M heq⟩

/-- Multi-step execution of Algorithm 2 preserves `Alg2Invariants`. -/
theorem alg2_reflTransGen_invariants [DecidableEq N] [DecidableEq F]
    {A₀ B₀ : Finset (Cmd N F)} (hA₀ : IsCanonicalSet ns A₀) (hB₀ : IsCanonicalSet ns B₀)
    (hdisj₀ : Disjoint A₀ B₀) (href₀ : Refluent ns A₀ B₀)
    {M₀ : Option (Finset (Cmd N F))} {A B : Finset (Cmd N F)}
    (hinv : Alg2Invariants ns A₀ B₀ M₀ A₀ B₀)
    (hrun : Relation.ReflTransGen (Alg2Step ns M₀) (A₀, B₀) (A, B)) :
    Alg2Invariants ns A₀ B₀ M₀ A B := by
  have hgen : ∀ p q : Finset (Cmd N F) × Finset (Cmd N F),
      Relation.ReflTransGen (Alg2Step ns M₀) p q →
      Alg2Invariants ns A₀ B₀ M₀ p.1 p.2 →
      Alg2Invariants ns A₀ B₀ M₀ q.1 q.2 := by
    intro p q hpq hp
    induction hpq with
    | refl => exact hp
    | @tail r s _ hrs ih => exact alg2Step_preserves_invariants ns hA₀ hB₀ hdisj₀ href₀ ih hrs
  exact hgen (A₀, B₀) (A, B) hrun hinv

/-- Guided choice lemma: if `M` is a merger of disjoint refluent canonical sets `A, B` and a
conflict exists, then some conflict `(σ, τ)` has `σ ∈ M` or `τ ∈ M`. -/
theorem alg2_guided_conflict_exists [DecidableEq N] [DecidableEq F]
    {A B M : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    (hdisj : Disjoint A B) (href : Refluent ns A B) (hM : IsMerger ns A B M)
    (hex : ∃ σ ∈ A, ∃ τ ∈ B, InConflict ns σ τ) :
    ∃ σ ∈ A, ∃ τ ∈ B, InConflict ns σ τ ∧ (σ ∈ M ∨ τ ∈ M) := by
  by_contra hno
  obtain ⟨σ₀, hσ₀A, τ₀, hτ₀B, hconf₀⟩ := hex
  obtain ⟨hM_can, hM_sub, hM_max⟩ := (isMerger_def ns A B M).mp hM
  let B' := conflictFree ns B σ₀
  have hM_sub' : M ⊆ A ∪ B' := by
    intro x hxM
    rcases Finset.mem_union.mp (hM_sub hxM) with hxA | hxB
    · exact Finset.mem_union_left B' hxA
    · refine Finset.mem_union_right A ((mem_conflictFree ns).mpr ⟨hxB, ?_⟩)
      by_contra hnc
      exact hno ⟨σ₀, hσ₀A, x, hxB, (inConflict_def ns _ _).mpr hnc, Or.inr hxM⟩
  obtain ⟨Mstar, hMstar, hM_Mstar⟩ := exists_isMerger_superset ns A B'
    ((A ∪ B') \ M).card M hM_can hM_sub' (Nat.le_refl _)
  obtain ⟨hMstar_can, hMstar_sub', _⟩ := (isMerger_def ns A B' Mstar).mp hMstar
  have hMstar_sub : Mstar ⊆ A ∪ B := hMstar_sub'.trans
    (Finset.union_subset Finset.subset_union_left
      ((conflictFree_subset ns B σ₀).trans Finset.subset_union_right))
  have heq : Mstar = M := hM_max Mstar hMstar_can hMstar_sub hM_Mstar
  have hM_in_B' : IsMerger ns A B' M := heq ▸ hMstar
  have hσ₀M : σ₀ ∈ M := ((isMerger_conflictFree_right_iff ns hA hB hdisj href hσ₀A).mp
    hM_in_B').2
  exact hno ⟨σ₀, hσ₀A, τ₀, hτ₀B, hconf₀, Or.inl hσ₀M⟩

/-- Soundness of Algorithm 2 (`alg:2`): any terminating execution produces a valid merger
`A ∪ B` of `(A₀, B₀)`. -/
theorem alg2_soundness [DecidableEq N] [DecidableEq F]
    {A₀ B₀ : Finset (Cmd N F)} (hA₀ : IsCanonicalSet ns A₀) (hB₀ : IsCanonicalSet ns B₀)
    (hdisj₀ : Disjoint A₀ B₀) (href₀ : Refluent ns A₀ B₀)
    {M₀ : Option (Finset (Cmd N F))} (hM₀ : ∀ M, M₀ = some M → IsMerger ns A₀ B₀ M)
    {A B : Finset (Cmd N F)}
    (hrun : Relation.ReflTransGen (Alg2Step ns M₀) (A₀, B₀) (A, B))
    (hnone : ∀ σ ∈ A, ∀ τ ∈ B, ¬ InConflict ns σ τ) :
    IsMerger ns A₀ B₀ (A ∪ B) := by
  have hinv := alg2_reflTransGen_invariants ns hA₀ hB₀ hdisj₀ href₀
    (alg2_init_invariants ns hA₀ hB₀ hM₀) hrun
  obtain ⟨M', hM'⟩ := exists_isMerger ns A B
  have heq := corr_termination ns (hinv.canonical_left ns hA₀) (hinv.canonical_right ns hB₀)
    (hinv.disjoint ns hdisj₀) (hinv.refluent ns hA₀ hB₀ href₀) hM' hnone
  exact ((alg2Invariants_def ns A₀ B₀ M₀ A B).mp hinv).2.2.1 (A ∪ B) (heq ▸ hM')

/-- Completeness of Algorithm 2 (`alg:2`): when guided by a target merger `M`, any terminating
execution returns `A ∪ B = M`. -/
theorem alg2_completeness [DecidableEq N] [DecidableEq F]
    {A₀ B₀ M : Finset (Cmd N F)} (hA₀ : IsCanonicalSet ns A₀) (hB₀ : IsCanonicalSet ns B₀)
    (hdisj₀ : Disjoint A₀ B₀) (href₀ : Refluent ns A₀ B₀) (hM : IsMerger ns A₀ B₀ M)
    {A B : Finset (Cmd N F)}
    (hrun : Relation.ReflTransGen (Alg2Step ns (some M)) (A₀, B₀) (A, B))
    (hnone : ∀ σ ∈ A, ∀ τ ∈ B, ¬ InConflict ns σ τ) :
    A ∪ B = M := by
  have hinv := alg2_reflTransGen_invariants ns hA₀ hB₀ hdisj₀ href₀
    (alg2_init_invariants ns hA₀ hB₀ (fun M' heq ↦ Option.some.inj heq ▸ hM)) hrun
  have hM' := ((alg2Invariants_def ns A₀ B₀ (some M) A B).mp hinv).2.2.2 M rfl
  exact (corr_termination ns (hinv.canonical_left ns hA₀) (hinv.canonical_right ns hB₀)
    (hinv.disjoint ns hdisj₀) (hinv.refluent ns hA₀ hB₀ href₀) hM' hnone).symm

/-- Existence of a terminating unguided run of Algorithm 2 (`alg:2`). -/
theorem alg2_exists_run [DecidableEq N] [DecidableEq F] (A₀ B₀ : Finset (Cmd N F)) :
    ∃ A B : Finset (Cmd N F),
      Relation.ReflTransGen (Alg2Step ns none) (A₀, B₀) (A, B) ∧
      ∀ σ ∈ A, ∀ τ ∈ B, ¬ InConflict ns σ τ := by
  have hgen : ∀ (n : Nat) (A B : Finset (Cmd N F)), conflictCount ns A B ≤ n →
      ∃ A' B' : Finset (Cmd N F),
        Relation.ReflTransGen (Alg2Step ns none) (A, B) (A', B') ∧
        ∀ σ ∈ A', ∀ τ ∈ B', ¬ InConflict ns σ τ := by
    intro n
    induction n with
    | zero =>
      intro A B hle
      exact ⟨A, B, Relation.ReflTransGen.refl,
        (conflictCount_eq_zero_iff ns).mp (Nat.le_zero.mp hle)⟩
    | succ n ih =>
      intro A B hle
      by_cases hex : ∃ σ ∈ A, ∃ τ ∈ B, InConflict ns σ τ
      · obtain ⟨σ, hσ, τ, hτ, hconf⟩ := hex
        have hstep : Alg2Step ns none (A, B) (A, conflictFree ns B σ) :=
          Alg2Step.resolveLeft hσ hτ hconf (fun _ heq ↦ by cases heq)
        have hlt := alg2Step_conflictCount_lt ns hstep
        obtain ⟨A', B', hrun, hnone⟩ := ih A (conflictFree ns B σ) (by omega)
        exact ⟨A', B', Relation.ReflTransGen.head hstep hrun, hnone⟩
      · push Not at hex
        exact ⟨A, B, Relation.ReflTransGen.refl, hex⟩
  exact hgen (conflictCount ns A₀ B₀) A₀ B₀ (Nat.le_refl _)

/-- Existence of a terminating guided run of Algorithm 2 (`alg:2`) producing `M`. -/
theorem alg2_guided_exists_run [DecidableEq N] [DecidableEq F]
    {A₀ B₀ M : Finset (Cmd N F)} (hA₀ : IsCanonicalSet ns A₀) (hB₀ : IsCanonicalSet ns B₀)
    (hdisj₀ : Disjoint A₀ B₀) (href₀ : Refluent ns A₀ B₀) (hM : IsMerger ns A₀ B₀ M) :
    ∃ A B : Finset (Cmd N F),
      Relation.ReflTransGen (Alg2Step ns (some M)) (A₀, B₀) (A, B) ∧
      (∀ σ ∈ A, ∀ τ ∈ B, ¬ InConflict ns σ τ) ∧ A ∪ B = M := by
  have hgen : ∀ (n : Nat) (A B : Finset (Cmd N F)), conflictCount ns A B ≤ n →
      Alg2Invariants ns A₀ B₀ (some M) A B →
      ∃ A' B' : Finset (Cmd N F),
        Relation.ReflTransGen (Alg2Step ns (some M)) (A, B) (A', B') ∧
        ∀ σ ∈ A', ∀ τ ∈ B', ¬ InConflict ns σ τ := by
    intro n
    induction n with
    | zero =>
      intro A B hle _
      exact ⟨A, B, Relation.ReflTransGen.refl,
        (conflictCount_eq_zero_iff ns).mp (Nat.le_zero.mp hle)⟩
    | succ n ih =>
      intro A B hle hinv
      by_cases hex : ∃ σ ∈ A, ∃ τ ∈ B, InConflict ns σ τ
      · have hM_cur := ((alg2Invariants_def ns A₀ B₀ (some M) A B).mp hinv).2.2.2 M rfl
        obtain ⟨σ, hσ, τ, hτ, hconf, hor⟩ := alg2_guided_conflict_exists ns
          (hinv.canonical_left ns hA₀) (hinv.canonical_right ns hB₀)
          (hinv.disjoint ns hdisj₀) (hinv.refluent ns hA₀ hB₀ href₀) hM_cur hex
        rcases hor with hσM | hτM
        · have hstep : Alg2Step ns (some M) (A, B) (A, conflictFree ns B σ) :=
            Alg2Step.resolveLeft hσ hτ hconf (fun _ heq ↦ Option.some.inj heq ▸ hσM)
          have hinv' := alg2Step_preserves_invariants ns hA₀ hB₀ hdisj₀ href₀ hinv hstep
          have hlt := alg2Step_conflictCount_lt ns hstep
          obtain ⟨A', B', hrun, hnone⟩ := ih A (conflictFree ns B σ) (by omega) hinv'
          exact ⟨A', B', Relation.ReflTransGen.head hstep hrun, hnone⟩
        · have hstep : Alg2Step ns (some M) (A, B) (conflictFree ns A τ, B) :=
            Alg2Step.resolveRight hσ hτ hconf (fun _ heq ↦ Option.some.inj heq ▸ hτM)
          have hinv' := alg2Step_preserves_invariants ns hA₀ hB₀ hdisj₀ href₀ hinv hstep
          have hlt := alg2Step_conflictCount_lt ns hstep
          obtain ⟨A', B', hrun, hnone⟩ := ih (conflictFree ns A τ) B (by omega) hinv'
          exact ⟨A', B', Relation.ReflTransGen.head hstep hrun, hnone⟩
      · push Not at hex
        exact ⟨A, B, Relation.ReflTransGen.refl, hex⟩
  obtain ⟨A, B, hrun, hnone⟩ := hgen (conflictCount ns A₀ B₀) A₀ B₀ (Nat.le_refl _)
    (alg2_init_invariants ns hA₀ hB₀ (fun M' heq ↦ Option.some.inj heq ▸ hM))
  exact ⟨A, B, hrun, hnone, alg2_completeness ns hA₀ hB₀ hdisj₀ href₀ hM hrun hnone⟩

/-- Deterministic guided execution of Algorithm 2 (`alg:2`) by well-founded recursion on
`conflictCount`. -/
noncomputable def runAlg2Guided [DecidableEq N] [DecidableEq F]
    (A B M : Finset (Cmd N F)) : Finset (Cmd N F) := by
  classical
  exact if h : ∃ σ ∈ A, ∃ τ ∈ B, InConflict ns σ τ ∧ (σ ∈ M ∨ τ ∈ M) then
    let σ := h.choose
    let τ := h.choose_spec.2.choose
    have hσ : σ ∈ A := h.choose_spec.1
    have hτ : τ ∈ B := h.choose_spec.2.choose_spec.1
    have hconf : InConflict ns σ τ := h.choose_spec.2.choose_spec.2.1
    have hor : σ ∈ M ∨ τ ∈ M := h.choose_spec.2.choose_spec.2.2
    if hσM : σ ∈ M then
      have hdec_right : conflictCount ns A (conflictFree ns B σ) < conflictCount ns A B :=
        alg2Step_conflictCount_lt ns
          (Alg2Step.resolveLeft (M₀ := some M) hσ hτ hconf
            (fun _ heq ↦ Option.some.inj heq ▸ hσM))
      runAlg2Guided A (conflictFree ns B σ) M
    else
      have hτM : τ ∈ M := hor.resolve_left hσM
      have hdec_left : conflictCount ns (conflictFree ns A τ) B < conflictCount ns A B :=
        alg2Step_conflictCount_lt ns
          (Alg2Step.resolveRight (M₀ := some M) hσ hτ hconf
            (fun _ heq ↦ Option.some.inj heq ▸ hτM))
      runAlg2Guided (conflictFree ns A τ) B M
  else
    A ∪ B
termination_by conflictCount ns A B

/-- On disjoint refluent canonical sets `A, B` and a merger `M`, `runAlg2Guided` evaluates to `M`.
-/
theorem runAlg2Guided_eq [DecidableEq N] [DecidableEq F]
    {A B M : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    (hdisj : Disjoint A B) (href : Refluent ns A B) (hM : IsMerger ns A B M) :
    runAlg2Guided ns A B M = M := by
  have hgen : ∀ (n : Nat) (A B : Finset (Cmd N F)), conflictCount ns A B ≤ n →
      IsCanonicalSet ns A → IsCanonicalSet ns B → Disjoint A B → Refluent ns A B →
      IsMerger ns A B M → runAlg2Guided ns A B M = M := by
    intro n
    induction n with
    | zero =>
      intro A B hle hA hB hdisj href hM
      have hnone := (conflictCount_eq_zero_iff ns).mp (Nat.le_zero.mp hle)
      rw [runAlg2Guided]
      split_ifs with h
      · obtain ⟨σ, hσ, τ, hτ, hconf, _⟩ := h
        exact (hnone σ hσ τ hτ hconf).elim
      · exact (corr_termination ns hA hB hdisj href hM hnone).symm
    | succ n ih =>
      intro A B hle hA hB hdisj href hM
      rw [runAlg2Guided]
      split_ifs with h
      · have hσ := h.choose_spec.1
        have hτ := h.choose_spec.2.choose_spec.1
        have hconf := h.choose_spec.2.choose_spec.2.1
        have hor := h.choose_spec.2.choose_spec.2.2
        dsimp only
        split_ifs with hσM
        · have hstep : Alg2Step ns (some M) (A, B) (A, conflictFree ns B h.choose) :=
            Alg2Step.resolveLeft hσ hτ hconf (fun _ heq ↦ Option.some.inj heq ▸ hσM)
          have hinv := alg2Step_preserves_invariants ns hA hB hdisj href
            (alg2_init_invariants ns hA hB (fun _ heq ↦ Option.some.inj heq ▸ hM)) hstep
          have hM' := ((alg2Invariants_def ns A B (some M) _ _).mp hinv).2.2.2 M rfl
          have hlt := alg2Step_conflictCount_lt ns hstep
          exact ih A (conflictFree ns B h.choose) (by omega)
            (hinv.canonical_left ns hA) (hinv.canonical_right ns hB)
            (hinv.disjoint ns hdisj) (hinv.refluent ns hA hB href) hM'
        · have hτM := hor.resolve_left hσM
          have hstep : Alg2Step ns (some M) (A, B)
              (conflictFree ns A h.choose_spec.2.choose, B) :=
            Alg2Step.resolveRight hσ hτ hconf (fun _ heq ↦ Option.some.inj heq ▸ hτM)
          have hinv := alg2Step_preserves_invariants ns hA hB hdisj href
            (alg2_init_invariants ns hA hB (fun _ heq ↦ Option.some.inj heq ▸ hM)) hstep
          have hM' := ((alg2Invariants_def ns A B (some M) _ _).mp hinv).2.2.2 M rfl
          have hlt := alg2Step_conflictCount_lt ns hstep
          exact ih (conflictFree ns A h.choose_spec.2.choose) B (by omega)
            (hinv.canonical_left ns hA) (hinv.canonical_right ns hB)
            (hinv.disjoint ns hdisj) (hinv.refluent ns hA hB href) hM'
      · have hnone : ∀ σ ∈ A, ∀ τ ∈ B, ¬ InConflict ns σ τ := by
          intro σ hσ τ hτ hconf
          obtain ⟨σ', hσ', τ', hτ', hconf', hor⟩ := alg2_guided_conflict_exists ns hA hB
            hdisj href hM ⟨σ, hσ, τ, hτ, hconf⟩
          exact h ⟨σ', hσ', τ', hτ', hconf', hor⟩
        exact (corr_termination ns hA hB hdisj href hM hnone).symm
  exact hgen (conflictCount ns A B) A B (Nat.le_refl _) hA hB hdisj href hM

/-! ### 3. Algorithm 1 (`alg:1`) and Section 2 Conditions `C0`–`C2` -/

/-- Algorithm 1 (`alg:1`): reduce refluent canonical sets `A₀, B₀` to disjoint sets
`(A₀ \ C, B₀ \ C)` with `C = A₀ ∩ B₀`, run Algorithm 2 guided by `M₀ \ C`, and rejoin `C`. -/
noncomputable def runAlg1 [DecidableEq N] [DecidableEq F]
    (A₀ B₀ M₀ : Finset (Cmd N F)) : Finset (Cmd N F) :=
  (A₀ ∩ B₀) ∪ runAlg2Guided ns (A₀ \ (A₀ ∩ B₀)) (B₀ \ (A₀ ∩ B₀)) (M₀ \ (A₀ ∩ B₀))

theorem runAlg1_def [DecidableEq N] [DecidableEq F] (A₀ B₀ M₀ : Finset (Cmd N F)) :
    runAlg1 ns A₀ B₀ M₀ =
      (A₀ ∩ B₀) ∪ runAlg2Guided ns (A₀ \ (A₀ ∩ B₀)) (B₀ \ (A₀ ∩ B₀)) (M₀ \ (A₀ ∩ B₀)) := by
  rfl

private theorem canonical_refluent_sdiff_inter [DecidableEq N] [DecidableEq F]
    {A₀ B₀ : Finset (Cmd N F)} (hA₀ : IsCanonicalSet ns A₀) (hB₀ : IsCanonicalSet ns B₀)
    (href₀ : Refluent ns A₀ B₀) :
    IsCanonicalSet ns (A₀ \ (A₀ ∩ B₀)) ∧ IsCanonicalSet ns (B₀ \ (A₀ ∩ B₀)) ∧
      Disjoint (A₀ \ (A₀ ∩ B₀)) (B₀ \ (A₀ ∩ B₀)) ∧
      Refluent ns (A₀ \ (A₀ ∩ B₀)) (B₀ \ (A₀ ∩ B₀)) := by
  obtain ⟨Φ, hΦA, hΦB⟩ := (refluent_def ns A₀ B₀).mp href₀
  obtain ⟨Ψ, _, hA', hB', hdisj', hΨA', hΨB'⟩ :=
    disjoint_reduction_refluent ns hA₀ hB₀ hΦA hΦB
  exact ⟨hA', hB', hdisj', (refluent_def ns _ _).mpr ⟨Ψ, hΨA', hΨB'⟩⟩

/-- Soundness of Algorithm 1 (`alg:1`): running Algorithm 2 on `(A₀ \ (A₀ ∩ B₀), B₀ \ (A₀ ∩ B₀))`
and adjoining `A₀ ∩ B₀` produces a valid merger of `(A₀, B₀)`. -/
theorem alg1_soundness [DecidableEq N] [DecidableEq F]
    {A₀ B₀ : Finset (Cmd N F)} (hA₀ : IsCanonicalSet ns A₀) (hB₀ : IsCanonicalSet ns B₀)
    (href₀ : Refluent ns A₀ B₀) {Mopt : Option (Finset (Cmd N F))}
    (hMopt : ∀ M', Mopt = some M' → IsMerger ns (A₀ \ (A₀ ∩ B₀)) (B₀ \ (A₀ ∩ B₀)) M')
    {A B : Finset (Cmd N F)}
    (hrun : Relation.ReflTransGen (Alg2Step ns Mopt)
      (A₀ \ (A₀ ∩ B₀), B₀ \ (A₀ ∩ B₀)) (A, B))
    (hnone : ∀ σ ∈ A, ∀ τ ∈ B, ¬ InConflict ns σ τ) :
    IsMerger ns A₀ B₀ ((A₀ ∩ B₀) ∪ (A ∪ B)) := by
  obtain ⟨hA', hB', hdisj', href'⟩ := canonical_refluent_sdiff_inter ns hA₀ hB₀ href₀
  exact isMerger_union_inter_of_sdiff ns hA₀ hB₀ href₀
    (alg2_soundness ns hA' hB' hdisj' href' hMopt hrun hnone)

/-- Completeness of Algorithm 1 (`alg:1`): any merger `M₀` of `(A₀, B₀)` contains `C = A₀ ∩ B₀`,
restricts to a merger `M₀ \ C` of `(A₀ \ C, B₀ \ C)`, and is reconstructed identically by any
terminating guided run of Algorithm 2. -/
theorem alg1_completeness [DecidableEq N] [DecidableEq F]
    {A₀ B₀ M₀ : Finset (Cmd N F)} (hA₀ : IsCanonicalSet ns A₀) (hB₀ : IsCanonicalSet ns B₀)
    (href₀ : Refluent ns A₀ B₀) (hM₀ : IsMerger ns A₀ B₀ M₀) :
    A₀ ∩ B₀ ⊆ M₀ ∧
    IsMerger ns (A₀ \ (A₀ ∩ B₀)) (B₀ \ (A₀ ∩ B₀)) (M₀ \ (A₀ ∩ B₀)) ∧
    (∀ A B : Finset (Cmd N F),
      Relation.ReflTransGen (Alg2Step ns (some (M₀ \ (A₀ ∩ B₀))))
        (A₀ \ (A₀ ∩ B₀), B₀ \ (A₀ ∩ B₀)) (A, B) →
      (∀ σ ∈ A, ∀ τ ∈ B, ¬ InConflict ns σ τ) →
      A ∪ B = M₀ \ (A₀ ∩ B₀) ∧ (A₀ ∩ B₀) ∪ (A ∪ B) = M₀) := by
  have hC_sub := (prop_intersectionM ns hA₀ hB₀ href₀ hM₀).2.2.1
  have hM'_is := isMerger_sdiff_inter ns hA₀ hB₀ href₀ hM₀
  obtain ⟨hA', hB', hdisj', href'⟩ := canonical_refluent_sdiff_inter ns hA₀ hB₀ href₀
  refine ⟨hC_sub, hM'_is, fun A B hrun hnone ↦ ?_⟩
  have heq := alg2_completeness ns hA' hB' hdisj' href' hM'_is hrun hnone
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Finset.union_sdiff_of_subset hC_sub

/-- On refluent canonical sets `A₀, B₀` and any merger `M₀`, `runAlg1` evaluates to `M₀`. -/
theorem runAlg1_eq [DecidableEq N] [DecidableEq F]
    {A₀ B₀ M₀ : Finset (Cmd N F)} (hA₀ : IsCanonicalSet ns A₀) (hB₀ : IsCanonicalSet ns B₀)
    (href₀ : Refluent ns A₀ B₀) (hM₀ : IsMerger ns A₀ B₀ M₀) :
    runAlg1 ns A₀ B₀ M₀ = M₀ := by
  obtain ⟨hA', hB', hdisj', href'⟩ := canonical_refluent_sdiff_inter ns hA₀ hB₀ href₀
  have hC_sub := (prop_intersectionM ns hA₀ hB₀ href₀ hM₀).2.2.1
  have hM' := isMerger_sdiff_inter ns hA₀ hB₀ href₀ hM₀
  rw [runAlg1_def, runAlg2Guided_eq ns hA' hB' hdisj' href' hM']
  exact Finset.union_sdiff_of_subset hC_sub

/-- Section 2 conditions `C0`–`C2`: when canonical sets `A, B` are both applicable to `Φ`, `M` is
a merger of `A` and `B` if and only if `M` is canonical, applicable to `Φ` (`C0`), contained in
`A ∪ B` (`C1`), and maximal among canonical subsets of `A ∪ B` applicable to `Φ` (`C2`). -/
theorem isMerger_satisfies_C0_C1_C2 [DecidableEq N] [DecidableEq F]
    {A B M : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    {Φ : Filesystem ns F} (hΦA : SetApplicable ns A Φ) (hΦB : SetApplicable ns B Φ) :
    IsMerger ns A B M ↔
      IsCanonicalSet ns M ∧
      SetApplicable ns M Φ ∧
      M ⊆ A ∪ B ∧
      ∀ M', IsCanonicalSet ns M' → SetApplicable ns M' Φ → M' ⊆ A ∪ B → M ⊆ M' → M' = M := by
  constructor
  · intro hM
    obtain ⟨hM_can, hM_sub, hM_max⟩ := (isMerger_def ns A B M).mp hM
    have hΦM := (thm_merge_c ns hA hB hM hΦA hΦB).1
    exact ⟨hM_can, hΦM, hM_sub, fun M' hM'_can _ hM'_sub hM_M' ↦
      hM_max M' hM'_can hM'_sub hM_M'⟩
  · rintro ⟨hM_can, _, hM_sub, hC2⟩
    refine (isMerger_def ns A B M).mpr ⟨hM_can, hM_sub, fun M' hM'_can hM'_sub hM_M' ↦ ?_⟩
    obtain ⟨Mstar, hMstar, hM'_Mstar⟩ := exists_isMerger_superset ns A B
      ((A ∪ B) \ M').card M' hM'_can hM'_sub (Nat.le_refl _)
    obtain ⟨hMstar_can, hMstar_sub, _⟩ := (isMerger_def ns A B Mstar).mp hMstar
    have hΦMstar := (thm_merge_c ns hA hB hMstar hΦA hΦB).1
    have heq := hC2 Mstar hMstar_can hΦMstar hMstar_sub (hM_M'.trans hM'_Mstar)
    exact Finset.Subset.antisymm (heq ▸ hM'_Mstar) hM_M'

/-- Non-vacuity of conditions `C0`–`C2` (`data-sync.tex:442-450`): whenever `A` or `B` is
non-empty (with `A` and `B` canonical), the empty set is not a merger. -/
theorem not_isMerger_empty_of_nonempty [DecidableEq N] [DecidableEq F]
    {A B : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    (hne : A.Nonempty ∨ B.Nonempty) : ¬ IsMerger ns A B ∅ := by
  intro hM
  have hmax := ((isMerger_def ns A B ∅).mp hM).2.2
  rcases hne with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · have heq := hmax A hA Finset.subset_union_left (Finset.empty_subset A)
    rw [heq] at hσ
    exact Finset.notMem_empty σ hσ
  · have heq := hmax B hB Finset.subset_union_right (Finset.empty_subset B)
    rw [heq] at hτ
    exact Finset.notMem_empty τ hτ

/-! ### 4. Concrete 9-Node Model of Figures 3–5 (`data-sync.tex:166-185, 1017-1053, 1170-1206`) -/

/-- Parent map for the 9-node namespace of Figures 3–5 (`0 ↦ n₁, …, 8 ↦ n₉`). -/
def figParent (i : Fin 9) : Option (Fin 9) :=
  match i with
  | 0 => none
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | 4 => some 3
  | 5 => some 0
  | 6 => some 1
  | 7 => some 2
  | 8 => some 3

private theorem figParent_lt {p c : Fin 9} (h : figParent c = some p) : p.val < c.val := by
  have hall : ∀ p c : Fin 9, figParent c = some p → p.val < c.val := by decide
  exact hall p c h

/-- The 9-node namespace of Figures 3–5. -/
def figNs : Namespace (Fin 9) where
  parent := figParent
  wf := Subrelation.wf figParent_lt (InvImage.wf Fin.val Nat.lt_wfRel.wf)

private def figAncBoolFuel : Nat → Fin 9 → Fin 9 → Bool
  | 0, a, b => decide (a = b)
  | n + 1, a, b =>
    if a == b then true
    else match figParent b with
    | none => false
    | some p => figAncBoolFuel n a p

private theorem figNs_isAncEq_of_bool :
    ∀ (k : Nat) (a b : Fin 9), figAncBoolFuel k a b = true → figNs.IsAncEq a b := by
  intro k
  induction k with
  | zero =>
    intro a b h
    simp only [figAncBoolFuel, decide_eq_true_eq] at h
    exact h ▸ figNs.isAncEq_refl b
  | succ k ih =>
    intro a b h
    simp only [figAncBoolFuel] at h
    split_ifs at h with hab
    · simp only [beq_iff_eq] at hab
      exact hab ▸ figNs.isAncEq_refl b
    · cases hp : figParent b with
      | none => simp [hp] at h
      | some p =>
        rw [hp] at h
        exact figNs.isAncEq_trans (ih a p h) (figNs.isAncEq_of_parent hp)

private theorem figAncBoolFuel_of_isAncEq :
    ∀ (k : Nat) (a b : Fin 9), b.val < k → figNs.IsAncEq a b → figAncBoolFuel k a b = true := by
  intro k
  induction k with
  | zero =>
    intro a b hb _
    exact (Nat.not_lt_zero b.val hb).elim
  | succ k ih =>
    intro a b hb hab
    simp only [figAncBoolFuel]
    by_cases heq : a = b
    · simp [heq]
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      rw [Namespace.isAncEq_def] at hab
      rcases Relation.ReflTransGen.cases_tail hab with rfl | ⟨p, hap, hpb⟩
      · exact (heq rfl).elim
      · have hp : figParent b = some p := (Namespace.step_def figNs p b).mp hpb
        rw [hp]
        exact ih a p (Nat.lt_of_lt_of_le (figParent_lt hp) (Nat.lt_succ_iff.mp hb))
          ((Namespace.isAncEq_def figNs a p).mpr hap)

private theorem figNs_incomp_iff (a b : Fin 9) :
    figNs.Incomp a b ↔ !(figAncBoolFuel 9 a b || figAncBoolFuel 9 b a) = true := by
  rw [Namespace.incomp_def, Namespace.comparable_def]
  have h1 : figNs.IsAncEq a b ↔ figAncBoolFuel 9 a b = true :=
    ⟨figAncBoolFuel_of_isAncEq 9 a b b.isLt, figNs_isAncEq_of_bool 9 a b⟩
  have h2 : figNs.IsAncEq b a ↔ figAncBoolFuel 9 b a = true :=
    ⟨figAncBoolFuel_of_isAncEq 9 b a a.isLt, figNs_isAncEq_of_bool 9 b a⟩
  rw [h1, h2]
  cases figAncBoolFuel 9 a b <;> cases figAncBoolFuel 9 b a <;> decide

private theorem figInConflict_iff (σ τ : Cmd (Fin 9) (Fin 9)) :
    InConflict figNs σ τ ↔
      (figAncBoolFuel 9 σ.node τ.node || figAncBoolFuel 9 τ.node σ.node) = true := by
  rw [inConflict_def, figNs_incomp_iff]
  cases figAncBoolFuel 9 σ.node τ.node <;> cases figAncBoolFuel 9 τ.node σ.node <;> decide

private def figPhiVal (i : Fin 9) : NodeVal (Fin 9) :=
  if i.val < 5 then .dir else .empty

/-- Original filesystem `Φ` in Figure 3 (`n₁..n₅` are directories; `n₆..n₉` are empty). -/
def figPhi : Filesystem figNs (Fin 9) where
  val := figPhiVal
  tree_prop := fun {p c} hpc hc ↦ by
    have hall : ∀ p c : Fin 9, figParent c = some p →
        figPhiVal c ≠ .empty → figPhiVal p = .dir := by decide
    exact hall p c hpc hc
  finite_support := Set.toFinite _

/-- First replica `Φ₁` in Figure 3 (all nodes empty). -/
def figPhi1 : Filesystem figNs (Fin 9) where
  val _ := .empty
  tree_prop := fun {_ _} _ hc ↦ (hc rfl).elim
  finite_support := Set.toFinite _

private def figPhi2Val (i : Fin 9) : NodeVal (Fin 9) :=
  if i.val < 4 then .dir else .file i

/-- Second replica `Φ₂` in Figure 3 (`n₁..n₄` directories; `n₅..n₉` store file `f_i`). -/
def figPhi2 : Filesystem figNs (Fin 9) where
  val := figPhi2Val
  tree_prop := fun {p c} hpc _ ↦ by
    have hall : ∀ p c : Fin 9, figParent c = some p → figPhi2Val p = .dir := by decide
    exact hall p c hpc
  finite_support := Set.toFinite _

/-- Command `σ₁` in `A` erasing directory `n₁`. -/
def figσ₁ : Cmd (Fin 9) (Fin 9) := ⟨0, .dir, .empty⟩
/-- Command `σ₂` in `A` erasing directory `n₂`. -/
def figσ₂ : Cmd (Fin 9) (Fin 9) := ⟨1, .dir, .empty⟩
/-- Command `σ₃` in `A` erasing directory `n₃`. -/
def figσ₃ : Cmd (Fin 9) (Fin 9) := ⟨2, .dir, .empty⟩
/-- Command `σ₄` in `A` erasing directory `n₄`. -/
def figσ₄ : Cmd (Fin 9) (Fin 9) := ⟨3, .dir, .empty⟩
/-- Command `σ₅` in `A` erasing directory `n₅`. -/
def figσ₅ : Cmd (Fin 9) (Fin 9) := ⟨4, .dir, .empty⟩

/-- Command `τ₅` in `B` replacing directory `n₅` with file `f₅`. -/
def figτ₅ : Cmd (Fin 9) (Fin 9) := ⟨4, .dir, .file 4⟩
/-- Command `τ₆` in `B` creating file `f₆` at `n₆`. -/
def figτ₆ : Cmd (Fin 9) (Fin 9) := ⟨5, .empty, .file 5⟩
/-- Command `τ₇` in `B` creating file `f₇` at `n₇`. -/
def figτ₇ : Cmd (Fin 9) (Fin 9) := ⟨6, .empty, .file 6⟩
/-- Command `τ₈` in `B` creating file `f₈` at `n₈`. -/
def figτ₈ : Cmd (Fin 9) (Fin 9) := ⟨7, .empty, .file 7⟩
/-- Command `τ₉` in `B` creating file `f₉` at `n₉`. -/
def figτ₉ : Cmd (Fin 9) (Fin 9) := ⟨8, .empty, .file 8⟩

/-- Canonical command set `A = {σ₁, …, σ₅}` of Figure 3. -/
def figA : Finset (Cmd (Fin 9) (Fin 9)) := {figσ₁, figσ₂, figσ₃, figσ₄, figσ₅}

/-- Canonical command set `B = {τ₅, …, τ₉}` of Figure 3. -/
def figB : Finset (Cmd (Fin 9) (Fin 9)) := {figτ₅, figτ₆, figτ₇, figτ₈, figτ₉}

/-- The state-based update detector recovers `figA` from `(figPhi, figPhi1)`. -/
theorem fig_stateDiffCmds_A : stateDiffCmds figNs figPhi figPhi1 = figA := by
  ext ⟨n, pre, post⟩
  rw [mem_stateDiffCmds]
  fin_cases n <;>
    simp [figPhi, figPhiVal, figPhi1, figA, figσ₁, figσ₂, figσ₃, figσ₄, figσ₅]

/-- The state-based update detector recovers `figB` from `(figPhi, figPhi2)`. -/
theorem fig_stateDiffCmds_B : stateDiffCmds figNs figPhi figPhi2 = figB := by
  ext ⟨n, pre, post⟩
  rw [mem_stateDiffCmds]
  fin_cases n <;>
    simp [figPhi, figPhiVal, figPhi2, figPhi2Val, figB, figτ₅, figτ₆, figτ₇, figτ₈, figτ₉]

theorem figA_canonical : IsCanonicalSet figNs figA := by
  rw [← fig_stateDiffCmds_A]
  exact (prop6_state_update_detector figNs figPhi figPhi1).1

theorem figB_canonical : IsCanonicalSet figNs figB := by
  rw [← fig_stateDiffCmds_B]
  exact (prop6_state_update_detector figNs figPhi figPhi2).1

theorem figAB_disjoint : Disjoint figA figB := by
  rw [Finset.disjoint_left]
  intro σ hσA hσB
  simp only [figA, figB, Finset.mem_insert, Finset.mem_singleton] at hσA hσB
  rcases hσA with rfl | rfl | rfl | rfl | rfl <;>
    rcases hσB with h | h | h | h | h <;> cases h

theorem figAB_refluent : Refluent figNs figA figB := by
  refine (refluent_def figNs figA figB).mpr ⟨figPhi, ?_, ?_⟩
  · rw [← fig_stateDiffCmds_A, setApplicable_def,
      (prop6_state_update_detector figNs figPhi figPhi1).2]
    rfl
  · rw [← fig_stateDiffCmds_B, setApplicable_def,
      (prop6_state_update_detector figNs figPhi figPhi2).2]
    rfl

/-- Concrete merger `M₁ = {σ₅, τ₆, τ₇, τ₈, τ₉}` of Figure 4. -/
def figM1 : Finset (Cmd (Fin 9) (Fin 9)) := {figσ₅, figτ₆, figτ₇, figτ₈, figτ₉}
/-- Concrete merger `M₂ = {σ₄, σ₅, τ₆, τ₇, τ₈}` of Figure 4. -/
def figM2 : Finset (Cmd (Fin 9) (Fin 9)) := {figσ₄, figσ₅, figτ₆, figτ₇, figτ₈}
/-- Concrete merger `M₃ = {σ₂, σ₃, σ₄, σ₅, τ₆}` of Figure 4. -/
def figM3 : Finset (Cmd (Fin 9) (Fin 9)) := {figσ₂, figσ₃, figσ₄, figσ₅, figτ₆}

private def figMerged1Val (i : Fin 9) : NodeVal (Fin 9) :=
  if i.val < 4 then .dir else if i.val = 4 then .empty else .file i

private def figMerged2Val (i : Fin 9) : NodeVal (Fin 9) :=
  if i.val < 3 then .dir else if i.val < 5 ∨ i.val = 8 then .empty else .file i

private def figMerged3Val (i : Fin 9) : NodeVal (Fin 9) :=
  if i.val = 0 then .dir else if i.val = 5 then .file i else .empty

/-- Merged filesystem `M₁ Φ` (`Φ*₁` of Figure 4). -/
def figMerged1 : Filesystem figNs (Fin 9) where
  val := figMerged1Val
  tree_prop := fun {p c} hpc hc ↦ by
    have hall : ∀ p c : Fin 9, figParent c = some p →
        figMerged1Val c ≠ .empty → figMerged1Val p = .dir := by decide
    exact hall p c hpc hc
  finite_support := Set.toFinite _

/-- Merged filesystem `M₂ Φ` (`Φ*₂` of Figure 4). -/
def figMerged2 : Filesystem figNs (Fin 9) where
  val := figMerged2Val
  tree_prop := fun {p c} hpc hc ↦ by
    have hall : ∀ p c : Fin 9, figParent c = some p →
        figMerged2Val c ≠ .empty → figMerged2Val p = .dir := by decide
    exact hall p c hpc hc
  finite_support := Set.toFinite _

/-- Merged filesystem `M₃ Φ` (`Φ*₃` of Figure 4). -/
def figMerged3 : Filesystem figNs (Fin 9) where
  val := figMerged3Val
  tree_prop := fun {p c} hpc hc ↦ by
    have hall : ∀ p c : Fin 9, figParent c = some p →
        figMerged3Val c ≠ .empty → figMerged3Val p = .dir := by decide
    exact hall p c hpc hc
  finite_support := Set.toFinite _

private theorem fig_stateDiffCmds_M1 : stateDiffCmds figNs figPhi figMerged1 = figM1 := by
  ext ⟨n, pre, post⟩
  rw [mem_stateDiffCmds]
  fin_cases n <;>
    simp [figPhi, figPhiVal, figMerged1, figMerged1Val, figM1,
      figσ₅, figτ₆, figτ₇, figτ₈, figτ₉]

private theorem fig_stateDiffCmds_M2 : stateDiffCmds figNs figPhi figMerged2 = figM2 := by
  ext ⟨n, pre, post⟩
  rw [mem_stateDiffCmds]
  fin_cases n <;>
    simp [figPhi, figPhiVal, figMerged2, figMerged2Val, figM2,
      figσ₄, figσ₅, figτ₆, figτ₇, figτ₈]

private theorem fig_stateDiffCmds_M3 : stateDiffCmds figNs figPhi figMerged3 = figM3 := by
  ext ⟨n, pre, post⟩
  rw [mem_stateDiffCmds]
  fin_cases n <;>
    simp [figPhi, figPhiVal, figMerged3, figMerged3Val, figM3,
      figσ₂, figσ₃, figσ₄, figσ₅, figτ₆]

theorem figM1_applySet : applySet figNs figM1 figPhi = some figMerged1 := by
  rw [← fig_stateDiffCmds_M1]
  exact (prop6_state_update_detector figNs figPhi figMerged1).2

theorem figM2_applySet : applySet figNs figM2 figPhi = some figMerged2 := by
  rw [← fig_stateDiffCmds_M2]
  exact (prop6_state_update_detector figNs figPhi figMerged2).2

theorem figM3_applySet : applySet figNs figM3 figPhi = some figMerged3 := by
  rw [← fig_stateDiffCmds_M3]
  exact (prop6_state_update_detector figNs figPhi figMerged3).2

private theorem fig_not_both_in_conflict {M' : Finset (Cmd (Fin 9) (Fin 9))}
    (hM'_can : IsCanonicalSet figNs M') (hM'_sub : M' ⊆ figA ∪ figB)
    (σ τ : Cmd (Fin 9) (Fin 9)) (hσ : σ ∈ figA) (hτ : τ ∈ figB)
    (hconf : (figAncBoolFuel 9 σ.node τ.node || figAncBoolFuel 9 τ.node σ.node) = true) :
    ¬ (σ ∈ M' ∧ τ ∈ M') :=
  canonical_not_both_in_conflict figNs figA_canonical figB_canonical
    figAB_disjoint figAB_refluent hM'_can hM'_sub hσ hτ ((figInConflict_iff σ τ).mpr hconf)

private theorem fig_isMerger_of_stateDiff {M : Finset (Cmd (Fin 9) (Fin 9))}
    {Merged : Filesystem figNs (Fin 9)} (hdiff : stateDiffCmds figNs figPhi Merged = M)
    (hsub : M ⊆ figA ∪ figB)
    (hexcl : ∀ M', IsCanonicalSet figNs M' → M' ⊆ figA ∪ figB → M ⊆ M' →
      ∀ x ∈ M', x ∈ figA ∪ figB → x ∈ M) :
    IsMerger figNs figA figB M := by
  have hcan : IsCanonicalSet figNs M := by
    rw [← hdiff]
    exact (prop6_state_update_detector figNs figPhi Merged).1
  refine (isMerger_def figNs figA figB M).mpr ⟨hcan, hsub, fun M' hM'_can hM'_sub hM_M' ↦ ?_⟩
  exact Finset.Subset.antisymm
    (fun x hxM' ↦ hexcl M' hM'_can hM'_sub hM_M' x hxM' (hM'_sub hxM')) hM_M'

theorem figM1_isMerger : IsMerger figNs figA figB figM1 := by
  refine fig_isMerger_of_stateDiff fig_stateDiffCmds_M1 (fun x hx ↦ ?_)
    (fun M' hM'_can hM'_sub hM1_M' x hxM' hxAB ↦ ?_)
  · simp only [figM1, figA, figB, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    tauto
  · have hnot := fig_not_both_in_conflict hM'_can hM'_sub
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · simp only [figA, Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl | rfl | rfl
      · exact (hnot figσ₁ figτ₆ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hxM', hM1_M' (by simp [figM1])⟩).elim
      · exact (hnot figσ₂ figτ₇ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hxM', hM1_M' (by simp [figM1])⟩).elim
      · exact (hnot figσ₃ figτ₈ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hxM', hM1_M' (by simp [figM1])⟩).elim
      · exact (hnot figσ₄ figτ₉ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hxM', hM1_M' (by simp [figM1])⟩).elim
      · simp [figM1]
    · simp only [figB, Finset.mem_insert, Finset.mem_singleton] at hxB
      rcases hxB with rfl | rfl | rfl | rfl | rfl
      · exact (hnot figσ₅ figτ₅ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hM1_M' (by simp [figM1]), hxM'⟩).elim
      all_goals simp [figM1]

theorem figM2_isMerger : IsMerger figNs figA figB figM2 := by
  refine fig_isMerger_of_stateDiff fig_stateDiffCmds_M2 (fun x hx ↦ ?_)
    (fun M' hM'_can hM'_sub hM2_M' x hxM' hxAB ↦ ?_)
  · simp only [figM2, figA, figB, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    tauto
  · have hnot := fig_not_both_in_conflict hM'_can hM'_sub
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · simp only [figA, Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl | rfl | rfl
      · exact (hnot figσ₁ figτ₆ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hxM', hM2_M' (by simp [figM2])⟩).elim
      · exact (hnot figσ₂ figτ₇ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hxM', hM2_M' (by simp [figM2])⟩).elim
      · exact (hnot figσ₃ figτ₈ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hxM', hM2_M' (by simp [figM2])⟩).elim
      all_goals simp [figM2]
    · simp only [figB, Finset.mem_insert, Finset.mem_singleton] at hxB
      rcases hxB with rfl | rfl | rfl | rfl | rfl
      · exact (hnot figσ₅ figτ₅ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hM2_M' (by simp [figM2]), hxM'⟩).elim
      · simp [figM2]
      · simp [figM2]
      · simp [figM2]
      · exact (hnot figσ₄ figτ₉ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hM2_M' (by simp [figM2]), hxM'⟩).elim

theorem figM3_isMerger : IsMerger figNs figA figB figM3 := by
  refine fig_isMerger_of_stateDiff fig_stateDiffCmds_M3 (fun x hx ↦ ?_)
    (fun M' hM'_can hM'_sub hM3_M' x hxM' hxAB ↦ ?_)
  · simp only [figM3, figA, figB, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    tauto
  · have hnot := fig_not_both_in_conflict hM'_can hM'_sub
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · simp only [figA, Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl | rfl | rfl
      · exact (hnot figσ₁ figτ₆ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hxM', hM3_M' (by simp [figM3])⟩).elim
      all_goals simp [figM3]
    · simp only [figB, Finset.mem_insert, Finset.mem_singleton] at hxB
      rcases hxB with rfl | rfl | rfl | rfl | rfl
      · exact (hnot figσ₅ figτ₅ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hM3_M' (by simp [figM3]), hxM'⟩).elim
      · simp [figM3]
      · exact (hnot figσ₂ figτ₇ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hM3_M' (by simp [figM3]), hxM'⟩).elim
      · exact (hnot figσ₃ figτ₈ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hM3_M' (by simp [figM3]), hxM'⟩).elim
      · exact (hnot figσ₄ figτ₉ (by simp [figA]) (by simp [figB]) (by decide)
          ⟨hM3_M' (by simp [figM3]), hxM'⟩).elim

/-- First intermediate set `A₁ = {σ₃, σ₄, σ₅}` in the Figure 5 trace. -/
def figA1 : Finset (Cmd (Fin 9) (Fin 9)) := {figσ₃, figσ₄, figσ₅}
/-- Intermediate set `B₂ = {τ₆, τ₇, τ₈}` in the Figure 5 trace. -/
def figB2 : Finset (Cmd (Fin 9) (Fin 9)) := {figτ₆, figτ₇, figτ₈}
/-- Final left command set `A₂ = {σ₄, σ₅}` in the Figure 5 trace. -/
def figA2 : Finset (Cmd (Fin 9) (Fin 9)) := {figσ₄, figσ₅}

theorem fig_conflictFree_step1 : conflictFree figNs figA figτ₇ = figA1 := by
  ext ω
  rw [mem_conflictFree, figNs_incomp_iff]
  simp only [figA, figA1, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl, hinc⟩
    · exact absurd hinc (by decide)
    · exact absurd hinc (by decide)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, by decide⟩

theorem fig_conflictFree_step2 : conflictFree figNs figB figσ₄ = figB2 := by
  ext ω
  rw [mem_conflictFree, figNs_incomp_iff]
  simp only [figB, figB2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl, hinc⟩
    · exact absurd hinc (by decide)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hinc (by decide)
  · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, by decide⟩

theorem fig_conflictFree_step3 : conflictFree figNs figA1 figτ₈ = figA2 := by
  ext ω
  rw [mem_conflictFree, figNs_incomp_iff]
  simp only [figA1, figA2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hinc⟩
    · exact absurd hinc (by decide)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> exact ⟨by decide, by decide⟩

theorem fig_alg2_step1 : Alg2Step figNs (some figM2) (figA, figB) (figA1, figB) := by
  rw [← fig_conflictFree_step1]
  exact Alg2Step.resolveRight (by simp [figA]) (by simp [figB])
    ((figInConflict_iff figσ₂ figτ₇).mpr (by decide))
    (fun M heq ↦ Option.some.inj heq ▸ (by simp [figM2]))

theorem fig_alg2_step2 : Alg2Step figNs (some figM2) (figA1, figB) (figA1, figB2) := by
  rw [← fig_conflictFree_step2]
  exact Alg2Step.resolveLeft (by simp [figA1]) (by simp [figB])
    ((figInConflict_iff figσ₄ figτ₅).mpr (by decide))
    (fun M heq ↦ Option.some.inj heq ▸ (by simp [figM2]))

theorem fig_alg2_step3 : Alg2Step figNs (some figM2) (figA1, figB2) (figA2, figB2) := by
  rw [← fig_conflictFree_step3]
  exact Alg2Step.resolveRight (by simp [figA1]) (by simp [figB2])
    ((figInConflict_iff figσ₃ figτ₈).mpr (by decide))
    (fun M heq ↦ Option.some.inj heq ▸ (by simp [figM2]))

/-- Concrete 3-step `Alg2Step` run of Figure 5a–c converging to `figM2`. -/
theorem fig_alg2_trace :
    Relation.ReflTransGen (Alg2Step figNs (some figM2)) (figA, figB) (figA2, figB2) :=
  Relation.ReflTransGen.head fig_alg2_step1
    (Relation.ReflTransGen.head fig_alg2_step2
      (Relation.ReflTransGen.single fig_alg2_step3))

theorem fig_alg2_final_eq : figA2 ∪ figB2 = figM2 := by
  ext ω
  simp only [figA2, figB2, figM2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem fig_alg2_final_no_conflicts : ∀ σ ∈ figA2, ∀ τ ∈ figB2, ¬ InConflict figNs σ τ := by
  intro σ hσ τ hτ hconf
  rw [figInConflict_iff] at hconf
  simp only [figA2, figB2, Finset.mem_insert, Finset.mem_singleton] at hσ hτ
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;>
    exact absurd hconf (by decide)

theorem fig_runAlg1_M2 : runAlg1 figNs figA figB figM2 = figM2 :=
  runAlg1_eq figNs figA_canonical figB_canonical figAB_refluent figM2_isMerger

end

end Papers.arxiv_2210_04565
