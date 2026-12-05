module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Zoe
   Markman, Izah Tahir, Amanda Verga, "On Flattened Parking Functions", arXiv:2210.14206,
   https://arxiv.org/abs/2210.14206. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14206.WordOps

import Mathlib.Tactic.FinCases

/-!
# Recurrences for Flattened Permutations

This module proves the boundary identities, first-run decomposition APIs, and the three
combinatorial recurrences of Nabawanda, Rakotondrajao, and Bamunoba for the numbers
$f_{n, k} = |\mathcal{F}_{n, k}|$ of flattened permutations of length $n$ with $k$ runs cited in
Elder, Harris, Markman, Tahir, and Verga, *On Flattened Parking Functions* (`arXiv:2210.14206`),
under standard Lean axioms.

## Main declarations

* **Boundary properties of $f_{n, k}$**:
  * `flattenedPermCount_eq_zero_of_two_mul_sub_one_gt`, `flattenedPermCount_two_two`,
    `flattenedPermCount_three_two`, `flattenedPermCount_le_factorial`.
* **First-run length and `Fin.append` run-index APIs**:
  * `firstRunLen`, `runIndex_eq_one_iff_lt_firstRunLen`, `runIndex_append_castAdd_of_lt`,
    `runIndex_append_natAdd_of_lt`, `firstRunLen_append_of_monotone_of_lt`.
* **Nabawanda et al. recurrences**:
  * `flattenedPermCount_rec_firstRun`: first-run recurrence.
  * `flattenedPermCount_succ_succ`, `flattenedPermCount_rec_binom`:
    binomial recurrence via the position of the second-smallest entry.

## Source correspondence

* `main.tex`:
  * Section 4.1, lines 520–525: first-run recurrence.
  * Section 4.1, lines 704–709: binomial recurrence.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_14206

public section

/-! ### Boundary lemmas on `flattenedPermCount` -/

/-- If `n < 2 * k - 1`, there are no flattened permutations on `Fin n` with `k` runs. -/
theorem flattenedPermCount_eq_zero_of_two_mul_sub_one_gt {n k : ℕ} (h : n < 2 * k - 1) :
    flattenedPermCount n k = 0 := by
  rw [flattenedPermCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  obtain ⟨hflat, hrun⟩ := mem_flattenedPermsOfRuns.mp hσ
  have hle := two_mul_runCount_sub_one_le_of_isFlattened hflat
  rw [hrun] at hle
  omega

/-- There are no flattened permutations of length `2` with `2` runs ($f_{2, 2} = 0$). -/
@[simp, grind =]
theorem flattenedPermCount_two_two : flattenedPermCount 2 2 = 0 :=
  flattenedPermCount_eq_zero_of_two_mul_sub_one_gt (by decide)

/-- There is a unique flattened permutation of length `3` with `2` runs ($f_{3, 2} = 1$). -/
@[simp, grind =]
theorem flattenedPermCount_three_two : flattenedPermCount 3 2 = 1 := by
  rw [flattenedPermCount_def]
  have heq : flattenedPermsOfRuns 3 2 = {Equiv.swap (1 : Fin 3) 2} := by
    ext σ
    rw [mem_flattenedPermsOfRuns, Finset.mem_singleton]
    constructor
    · rintro ⟨hflat, hrun⟩
      have h0 : σ 0 = 0 := apply_zero_eq_zero_of_mem_flattenedPerms (mem_flattenedPerms.mpr hflat)
      have h12 : σ 1 ≠ σ 2 := fun h ↦ by have := σ.injective h; contradiction
      have hne1 : σ 1 ≠ 0 := fun h ↦ by
        have := σ.injective (h.trans h0.symm); contradiction
      have hne2 : σ 2 ≠ 0 := fun h ↦ by
        have := σ.injective (h.trans h0.symm); contradiction
      have hnot : ¬ (σ 1 < σ 2) := fun hlt ↦ by
        have hmono : Monotone (σ : Fin 3 → Fin 3) := Fin.monotone_iff_le_succ.mpr fun j ↦ by
          fin_cases j
          · simp [h0]
          · exact le_of_lt hlt
        have h1 : runCount (σ : Fin 3 → Fin 3) = 1 :=
          (runCount_eq_one_iff_monotone (by decide) _).mpr hmono
        omega
      have h1_eq : σ 1 = 2 := by omega
      have h2_eq : σ 2 = 1 := by omega
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h0
      · exact h1_eq
      · exact h2_eq
    · rintro rfl
      decide
  rw [heq, Finset.card_singleton]

/-- Every `flattenedPermCount n k` is bounded above by `n!`. -/
theorem flattenedPermCount_le_factorial (n k : ℕ) : flattenedPermCount n k ≤ n.factorial := by
  rw [flattenedPermCount_def]
  calc (flattenedPermsOfRuns n k).card
      ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ _
    _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-! ### First-run length and `Fin.append` run-index APIs -/

section FirstRun

variable {α : Type*} [LinearOrder α]

/-- The length of the first maximal weakly increasing run of a word `w : Fin n → α`. -/
def firstRunLen {n : ℕ} (w : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ runIndex w i = 1).card

/-- Definitional expansion of `firstRunLen`. -/
theorem firstRunLen_def {n : ℕ} (w : Fin n → α) :
    firstRunLen w = (Finset.univ.filter fun i : Fin n ↦ runIndex w i = 1).card := by rfl

/-- The first run of `w : Fin (m + 1) → α` has length at least `1`. -/
theorem one_le_firstRunLen {m : ℕ} (w : Fin (m + 1) → α) : 1 ≤ firstRunLen w := by
  rw [firstRunLen_def]
  exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, runIndex_zero w⟩⟩

/-- The first run of `w : Fin n → α` has length at most `n`. -/
theorem firstRunLen_le {n : ℕ} (w : Fin n → α) : firstRunLen w ≤ n := by
  rw [firstRunLen_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- When `2 ≤ runCount w`, the first run of `w : Fin (m + 1) → α` has length at most `m`. -/
theorem firstRunLen_le_of_two_le_runCount {m : ℕ} {w : Fin (m + 1) → α} (hk : 2 ≤ runCount w) :
    firstRunLen w ≤ m := by
  rw [firstRunLen_def]
  let S := Finset.univ.filter fun i : Fin (m + 1) ↦ runIndex w i = 1
  have hnot : Fin.last m ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, runIndex_last]
    omega
  have hlt : S.card < (Finset.univ : Finset (Fin (m + 1))).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ hnot (h ▸ Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  exact Nat.lt_succ_iff.mp hlt

/-- Position `i` lies in the first run of `w` if and only if `i.1 < firstRunLen w`. -/
theorem runIndex_eq_one_iff_lt_firstRunLen {n : ℕ} (w : Fin n → α) (i : Fin n) :
    runIndex w i = 1 ↔ i.1 < firstRunLen w := by
  rw [firstRunLen_def]
  let S := Finset.univ.filter fun j : Fin n ↦ runIndex w j = 1
  have hdown : ∀ ⦃a b : Fin n⦄, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb ↦ by
    have hb1 : runIndex w b = 1 := (Finset.mem_filter.mp hb).2
    have ha1 : 1 ≤ runIndex w a := one_le_runIndex w a
    have hale : runIndex w a ≤ runIndex w b := runIndex_monotone w hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hS_eq : S = Finset.univ.filter fun j : Fin n ↦ j.1 < S.card := by
    by_cases hfull : S = Finset.univ
    · rw [hfull]
      ext j
      simp only [Finset.mem_univ, Finset.mem_filter, true_and, Finset.card_univ, Fintype.card_fin,
        true_iff]
      exact j.isLt
    · have hne : (Finset.univ \ S).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (Finset.sdiff_eq_empty_iff_subset.not.mpr fun h ↦
          hfull (Finset.eq_univ_of_forall fun x ↦ h (Finset.mem_univ x)))
      let b := (Finset.univ \ S).min' hne
      have hb_not : b ∉ S := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
      have hS_lt : S = Finset.univ.filter (· < b) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hj ↦ lt_of_not_ge fun hbj ↦ hb_not (hdown hbj hj), fun hjb ↦ ?_⟩
        by_contra hjnot
        exact not_le_of_gt hjb
          (Finset.min'_le _ j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjnot⟩))
      have hcard : S.card = b.1 := by
        rw [hS_lt]
        have heq : (Finset.univ.filter fun j : Fin n ↦ j < b) =
            (Finset.range b.1).attach.map
              ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans b.isLt⟩,
               fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Fin.lt_def]
          exact ⟨fun h ↦ ⟨⟨j.1, Finset.mem_range.mpr h⟩, Fin.ext rfl⟩,
            fun ⟨x, hx⟩ ↦ hx ▸ Finset.mem_range.mp x.2⟩
        rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
      rw [hcard, hS_lt]
      rfl
  have hmem : i ∈ S ↔ i.1 < S.card := by
    conv_lhs => rw [hS_eq]
    simp
  simpa [S] using hmem

/-- In any flattened word of length `m + 2`, the first run has length at least `2`. -/
theorem two_le_firstRunLen_of_isFlattened {m : ℕ} {w : Fin (m + 2) → α} (hw : IsFlattened w) :
    2 ≤ firstRunLen w := by
  by_contra! hlt
  have h1 : firstRunLen w = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt) (one_le_firstRunLen w)
  have hnot1 : ¬ runIndex w 1 = 1 := by
    rw [runIndex_eq_one_iff_lt_firstRunLen, h1]; simp
  have hrs1 : IsRunStart w (0 : Fin (m + 1)).succ := by
    by_contra hnr
    have hstep := runIndex_succ w 0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnr] at hstep
    exact hnot1 (hstep.trans (runIndex_zero w))
  exact not_isRunStart_succ_of_isFlattened hw (j := 0) (isRunStart_zero w) hrs1

/-- Reindexing the domain by `Fin.cast` preserves `IsRunStart`. -/
@[simp]
theorem isRunStart_comp_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (w : Fin n₂ → α) (i : Fin n₁) :
    IsRunStart (w ∘ Fin.cast h) i ↔ IsRunStart w (Fin.cast h i) := by
  subst h; rfl

/-- Reindexing the domain by `Fin.cast` preserves `runCount`. -/
@[simp]
theorem runCount_comp_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (w : Fin n₂ → α) :
    runCount (w ∘ Fin.cast h) = runCount w := by
  subst h; rfl

/-- Reindexing the domain by `Fin.cast` preserves `runIndex`. -/
@[simp]
theorem runIndex_comp_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (w : Fin n₂ → α) (i : Fin n₁) :
    runIndex (w ∘ Fin.cast h) i = runIndex w (Fin.cast h i) := by
  subst h; rfl

/-- Reindexing the domain by `Fin.cast` preserves `IsFlattened`. -/
@[simp]
theorem isFlattened_comp_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (w : Fin n₂ → α) :
    IsFlattened (w ∘ Fin.cast h) ↔ IsFlattened w := by
  subst h; rfl

/-- Reindexing the domain by `Fin.cast` preserves `firstRunLen`. -/
@[simp]
theorem firstRunLen_comp_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (w : Fin n₂ → α) :
    firstRunLen (w ∘ Fin.cast h) = firstRunLen w := by
  subst h; rfl

/-- Postcomposing with a strictly monotone map on the range preserves `firstRunLen`. -/
theorem firstRunLen_comp_strictMonoOn {n : ℕ} {β : Type*} [LinearOrder β] {f : α → β}
    {w : Fin n → α} (hf : StrictMonoOn f (Set.range w)) :
    firstRunLen (f ∘ w) = firstRunLen w := by
  simp only [firstRunLen_def, runIndex_comp_strictMonoOn hf]

/-- Run index on the left part of `Fin.append u v` when `v 0 < u (Fin.last a)`. -/
theorem runIndex_append_castAdd_of_lt {a b : ℕ} {u : Fin (a + 1) → α} {v : Fin (b + 1) → α}
    (hlt : v 0 < u (Fin.last a)) (i : Fin (a + 1)) :
    runIndex (Fin.append u v) (Fin.castAdd (b + 1) i) = runIndex u i := by
  rw [runIndex_def, runIndex_def, runStartFinset_append_of_lt hlt]
  have hfilter : ((runStartFinset u).map (Fin.castAddEmb (b + 1)) ∪
      (runStartFinset v).map (Fin.natAddEmb (a + 1))).filter (· ≤ Fin.castAdd (b + 1) i) =
      ((runStartFinset u).filter (· ≤ i)).map (Fin.castAddEmb (b + 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
      Fin.natAddEmb_apply]
    constructor
    · rintro ⟨(⟨j, hj, rfl⟩ | ⟨k, _, rfl⟩), hle⟩
      · exact ⟨j, ⟨hj, Fin.le_def.mpr (Fin.le_def.mp hle)⟩, rfl⟩
      · have hle' := Fin.le_def.mp hle
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hle'
        exact False.elim (by have := i.isLt; omega)
    · rintro ⟨j, ⟨hj, hji⟩, rfl⟩
      exact ⟨Or.inl ⟨j, hj, rfl⟩, Fin.le_def.mpr (Fin.le_def.mp hji)⟩
  rw [hfilter, Finset.card_map]

/-- Run index on the right part of `Fin.append u v` when `v 0 < u (Fin.last a)`. -/
theorem runIndex_append_natAdd_of_lt {a b : ℕ} {u : Fin (a + 1) → α} {v : Fin (b + 1) → α}
    (hlt : v 0 < u (Fin.last a)) (j : Fin (b + 1)) :
    runIndex (Fin.append u v) (Fin.natAdd (a + 1) j) = runCount u + runIndex v j := by
  rw [runIndex_def, runIndex_def, runCount_def, runStartFinset_append_of_lt hlt]
  have hfilter : ((runStartFinset u).map (Fin.castAddEmb (b + 1)) ∪
      (runStartFinset v).map (Fin.natAddEmb (a + 1))).filter (· ≤ Fin.natAdd (a + 1) j) =
      (runStartFinset u).map (Fin.castAddEmb (b + 1)) ∪
        ((runStartFinset v).filter (· ≤ j)).map (Fin.natAddEmb (a + 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
      Fin.natAddEmb_apply]
    constructor
    · rintro ⟨(⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩), hle⟩
      · exact Or.inl ⟨i, hi, rfl⟩
      · have hle' := Fin.le_def.mp hle
        simp only [Fin.val_natAdd] at hle'
        exact Or.inr ⟨k, ⟨hk, Fin.le_def.mpr (by omega)⟩, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨k, ⟨hk, hkj⟩, rfl⟩)
      · exact ⟨Or.inl ⟨i, hi, rfl⟩, Fin.le_def.mpr (by have := i.isLt; simp; omega)⟩
      · exact ⟨Or.inr ⟨k, hk, rfl⟩, Fin.le_def.mpr (by have := Fin.le_def.mp hkj; simp; omega)⟩
  rw [hfilter, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx₁
  obtain ⟨k, _, heq⟩ := Finset.mem_map.mp hx₂
  have := congrArg Fin.val heq; simp at this; omega

/-- When `u : Fin (a + 1) → α` is monotone and `v 0 < u (Fin.last a)`, the first run of
`Fin.append u v` has length `a + 1`. -/
theorem firstRunLen_append_of_monotone_of_lt {a b : ℕ} {u : Fin (a + 1) → α}
    {v : Fin (b + 1) → α} (hu : Monotone u) (hlt : v 0 < u (Fin.last a)) :
    firstRunLen (Fin.append u v) = a + 1 := by
  have hru : runCount u = 1 := (runCount_eq_one_iff_monotone (Nat.succ_pos a) u).mpr hu
  rw [firstRunLen_def]
  have heq : (Finset.univ.filter fun i : Fin ((a + 1) + (b + 1)) ↦
      runIndex (Fin.append u v) i = 1) =
      Finset.univ.map (Fin.castAddEmb (b + 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castAddEmb_apply]
    cases x using Fin.addCases with
    | left i =>
      rw [runIndex_append_castAdd_of_lt hlt]
      have hi1 : runIndex u i = 1 :=
        le_antisymm ((runIndex_le_runCount u i).trans_eq hru) (one_le_runIndex u i)
      exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ hi1⟩
    | right j =>
      rw [runIndex_append_natAdd_of_lt hlt, hru]
      have hj1 : 1 ≤ runIndex v j := one_le_runIndex v j
      refine ⟨fun h ↦ by omega, fun ⟨i, heq⟩ ↦ ?_⟩
      have := congrArg Fin.val heq; simp at this; omega
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Decomposition of a word `Fin.append u v` whose `firstRunLen` equals `a + 1`. -/
theorem monotone_and_lt_of_firstRunLen_append_eq {a b : ℕ} {u : Fin (a + 1) → α}
    {v : Fin (b + 1) → α} (hlen : firstRunLen (Fin.append u v) = a + 1) :
    Monotone u ∧ v 0 < u (Fin.last a) := by
  have hleft : ∀ i : Fin (a + 1), runIndex (Fin.append u v) (Fin.castAdd (b + 1) i) = 1 := by
    intro i
    rw [runIndex_eq_one_iff_lt_firstRunLen, hlen]
    exact i.isLt
  have hmono : Monotone u := fun i j hij ↦ by
    have hle := le_of_runIndex_eq (w := Fin.append u v)
      (i := Fin.castAdd (b + 1) i) (j := Fin.castAdd (b + 1) j)
      (Fin.le_def.mpr (Fin.le_def.mp hij)) (by rw [hleft i, hleft j])
    simpa only [Fin.append_left] using hle
  have hnot1 : ¬ runIndex (Fin.append u v) (Fin.natAdd (a + 1) 0) = 1 := by
    rw [runIndex_eq_one_iff_lt_firstRunLen, hlen]
    simp
  have hrs : IsRunStart (Fin.append u v) (Fin.natAdd (a + 1) 0) := by
    let q : Fin (a + 1 + b) := ⟨a, by omega⟩
    have hsucc : Fin.natAdd (a + 1) (0 : Fin (b + 1)) = q.succ := Fin.ext (by simp [q])
    have hcs : q.castSucc = Fin.castAdd (b + 1) (Fin.last a) := Fin.ext (by simp [q])
    by_contra hnr
    have hstep := @runIndex_succ (a + 1 + b) α _ (@Fin.append (a + 1) (b + 1) α u v) q
    rw [← hsucc, ite_eq_right_iff.mpr fun h ↦ absurd h hnr, hcs, hleft (Fin.last a)] at hstep
    exact hnot1 hstep
  exact ⟨hmono, (isRunStart_append_natAdd_zero u v).mp hrs⟩

end FirstRun

/-! ### Master first-run bijection and first-run / binomial recurrences -/

section FirstRunRecurrences

private theorem card_insert_zero_eq {N a : ℕ} {S : Finset (Fin (N + 1))}
    (h0 : (0 : Fin (N + 1)) ∉ S) (hS : S.card = a) :
    (insert (0 : Fin (N + 1)) S).card = a + 1 := by
  rw [Finset.card_insert_of_notMem h0, hS]

private theorem card_compl_insert_zero_eq {N a b : ℕ} (hLM : (a + 1) + (b + 1) = N + 1)
    {S : Finset (Fin (N + 1))} (h0 : (0 : Fin (N + 1)) ∉ S) (hS : S.card = a) :
    (insert (0 : Fin (N + 1)) S)ᶜ.card = b + 1 := by
  rw [Finset.card_compl, Fintype.card_fin, card_insert_zero_eq h0 hS]
  omega

private noncomputable def glueFirstRunPerm {N a b : ℕ} (hLM : (a + 1) + (b + 1) = N + 1)
    (S : Finset (Fin (N + 1))) (h0 : (0 : Fin (N + 1)) ∉ S) (hS : S.card = a)
    (π : Equiv.Perm (Fin (b + 1))) : Equiv.Perm (Fin (N + 1)) :=
  let hA := card_insert_zero_eq h0 hS
  let hAc := card_compl_insert_zero_eq hLM h0 hS
  let u : Fin (a + 1) → Fin (N + 1) := (insert (0 : Fin (N + 1)) S).orderEmbOfFin hA
  let v : Fin (b + 1) → Fin (N + 1) := destandardizePerm (insert (0 : Fin (N + 1)) S)ᶜ hAc π
  have hinj : Function.Injective (Fin.append u v ∘ Fin.cast hLM.symm) := by
    refine Function.Injective.comp ?_ (Fin.cast_injective hLM.symm)
    intro x y hxy
    cases x using Fin.addCases with
    | left ix =>
      cases y using Fin.addCases with
      | left iy =>
        simp only [Fin.append_left] at hxy
        exact congrArg (Fin.castAdd (b + 1)) (((insert 0 S).orderEmbOfFin hA).injective hxy)
      | right jy =>
        simp only [Fin.append_left, Fin.append_right] at hxy
        have hmem1 : u ix ∈ insert (0 : Fin (N + 1)) S := Finset.orderEmbOfFin_mem _ hA ix
        have hmem2 : v jy ∈ (insert (0 : Fin (N + 1)) S)ᶜ := destandardizePerm_mem _ hAc π jy
        rw [← hxy] at hmem2
        exact False.elim ((Finset.mem_compl.mp hmem2) hmem1)
    | right jx =>
      cases y using Fin.addCases with
      | left iy =>
        simp only [Fin.append_left, Fin.append_right] at hxy
        have hmem1 : v jx ∈ (insert (0 : Fin (N + 1)) S)ᶜ := destandardizePerm_mem _ hAc π jx
        have hmem2 : u iy ∈ insert (0 : Fin (N + 1)) S := Finset.orderEmbOfFin_mem _ hA iy
        rw [← hxy] at hmem2
        exact False.elim ((Finset.mem_compl.mp hmem1) hmem2)
      | right jy =>
        simp only [Fin.append_right] at hxy
        exact congrArg (Fin.natAdd (a + 1)) (destandardizePerm_injective_word _ hAc π hxy)
  Equiv.ofBijective (Fin.append u v ∘ Fin.cast hLM.symm)
    (Finite.injective_iff_bijective.mp hinj)

private theorem glueFirstRunPerm_apply_cast {N a b : ℕ} (hLM : (a + 1) + (b + 1) = N + 1)
    (S : Finset (Fin (N + 1))) (h0 : (0 : Fin (N + 1)) ∉ S) (hS : S.card = a)
    (π : Equiv.Perm (Fin (b + 1))) (x : Fin ((a + 1) + (b + 1))) :
    glueFirstRunPerm hLM S h0 hS π (Fin.cast hLM x) =
      Fin.append ((insert (0 : Fin (N + 1)) S).orderEmbOfFin (card_insert_zero_eq h0 hS))
        (destandardizePerm (insert (0 : Fin (N + 1)) S)ᶜ
          (card_compl_insert_zero_eq hLM h0 hS) π) x := by
  change (Fin.append _ _) (Fin.cast hLM.symm (Fin.cast hLM x)) = _
  simp

private lemma orderEmbOfFin_insert_zero_zero {N a : ℕ} {S : Finset (Fin (N + 1))}
    (hA : (insert (0 : Fin (N + 1)) S).card = a + 1) :
    (insert (0 : Fin (N + 1)) S).orderEmbOfFin hA 0 = 0 := by
  have h0mem : (0 : Fin (N + 1)) ∈ Set.range ((insert (0 : Fin (N + 1)) S).orderEmbOfFin hA) := by
    rw [Finset.range_orderEmbOfFin]; simp
  obtain ⟨j, hj⟩ := h0mem
  have hle : (insert (0 : Fin (N + 1)) S).orderEmbOfFin hA 0 ≤
      (insert (0 : Fin (N + 1)) S).orderEmbOfFin hA j :=
    ((insert (0 : Fin (N + 1)) S).orderEmbOfFin hA).monotone (Fin.zero_le j)
  rw [hj] at hle
  exact le_antisymm hle (Fin.zero_le _)

private lemma exists_lt_iff_destandardize_zero_lt_last {N a b : ℕ}
    (hLM : (a + 1) + (b + 1) = N + 1) {S : Finset (Fin (N + 1))}
    (h0 : (0 : Fin (N + 1)) ∉ S) (hS : S.card = a)
    {π : Equiv.Perm (Fin (b + 1))} (hπ0 : π 0 = 0) :
    destandardizePerm (insert (0 : Fin (N + 1)) S)ᶜ (card_compl_insert_zero_eq hLM h0 hS) π 0 <
      (insert (0 : Fin (N + 1)) S).orderEmbOfFin (card_insert_zero_eq h0 hS) (Fin.last a) ↔
      ∃ x ∈ S, ∃ y ∈ (insert (0 : Fin (N + 1)) S)ᶜ, y < x := by
  let hA := card_insert_zero_eq h0 hS
  let hAc := card_compl_insert_zero_eq hLM h0 hS
  let u := (insert (0 : Fin (N + 1)) S).orderEmbOfFin hA
  let v0 := (insert (0 : Fin (N + 1)) S)ᶜ.orderEmbOfFin hAc 0
  have hv0 : destandardizePerm (insert (0 : Fin (N + 1)) S)ᶜ hAc π 0 = v0 := by
    rw [destandardizePerm_apply, hπ0]
  rw [hv0]
  change v0 < u (Fin.last a) ↔ _
  constructor
  · intro hlt
    have hu_mem : u (Fin.last a) ∈ insert (0 : Fin (N + 1)) S :=
      Finset.orderEmbOfFin_mem _ hA (Fin.last a)
    rcases Finset.mem_insert.mp hu_mem with hu0 | huS
    · rw [hu0] at hlt; exact False.elim (not_lt_of_ge (Fin.zero_le v0) hlt)
    · exact ⟨u (Fin.last a), huS, v0, Finset.orderEmbOfFin_mem _ hAc 0, hlt⟩
  · rintro ⟨x, hxS, y, hyAc, hyx⟩
    have hx_mem : x ∈ Set.range u := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem hxS
    obtain ⟨ix, rfl⟩ := hx_mem
    have hy_mem : y ∈ Set.range ((insert (0 : Fin (N + 1)) S)ᶜ.orderEmbOfFin hAc) := by
      rw [Finset.range_orderEmbOfFin]; exact hyAc
    obtain ⟨jy, rfl⟩ := hy_mem
    have h1 : v0 ≤ (insert (0 : Fin (N + 1)) S)ᶜ.orderEmbOfFin hAc jy :=
      ((insert (0 : Fin (N + 1)) S)ᶜ.orderEmbOfFin hAc).monotone (Fin.zero_le jy)
    have h2 : u ix ≤ u (Fin.last a) := u.monotone (Fin.le_last ix)
    exact (h1.trans_lt hyx).trans_le h2

private lemma glueFirstRunPerm_mem_iff {N a b k : ℕ} (hk : 2 ≤ k)
    (hLM : (a + 1) + (b + 1) = N + 1) {S : Finset (Fin (N + 1))}
    (h0 : (0 : Fin (N + 1)) ∉ S) (hS : S.card = a) {π : Equiv.Perm (Fin (b + 1))}
    (hπ : π ∈ flattenedPermsOfRuns (b + 1) (k - 1))
    (hlt_ex : ∃ x ∈ S, ∃ y ∈ (insert (0 : Fin (N + 1)) S)ᶜ, y < x) :
    glueFirstRunPerm hLM S h0 hS π ∈ flattenedPermsOfRuns (N + 1) k ∧
      firstRunLen (glueFirstRunPerm hLM S h0 hS π : Fin (N + 1) → Fin (N + 1)) = a + 1 := by
  obtain ⟨hπ_flat, hπ_run⟩ := mem_flattenedPermsOfRuns.mp hπ
  have hπ0 : π 0 = 0 :=
    apply_zero_eq_zero_of_mem_flattenedPerms (mem_flattenedPerms.mpr hπ_flat)
  have hlt := (exists_lt_iff_destandardize_zero_lt_last hLM h0 hS hπ0).mpr hlt_ex
  let hA := card_insert_zero_eq h0 hS
  let hAc := card_compl_insert_zero_eq hLM h0 hS
  let u := (insert (0 : Fin (N + 1)) S).orderEmbOfFin hA
  let v := destandardizePerm (insert (0 : Fin (N + 1)) S)ᶜ hAc π
  have hcomp : ((glueFirstRunPerm hLM S h0 hS π : Fin (N + 1) → Fin (N + 1)) ∘ Fin.cast hLM) =
      Fin.append u v := funext (glueFirstRunPerm_apply_cast hLM S h0 hS π)
  have hu_mono : Monotone u := u.monotone
  have huv : u 0 ≤ v 0 := by rw [orderEmbOfFin_insert_zero_zero hA]; exact Fin.zero_le _
  have hv_flat : IsFlattened v := (isFlattened_destandardizePerm _ hAc π).mpr hπ_flat
  have hv_run : runCount v = k - 1 := (runCount_destandardizePerm _ hAc π).trans hπ_run
  have hflat : IsFlattened (glueFirstRunPerm hLM S h0 hS π : Fin (N + 1) → Fin (N + 1)) := by
    rw [← isFlattened_comp_cast hLM, hcomp]
    exact isFlattened_append_of_monotone hu_mono huv hlt hv_flat
  have hrun : runCount (glueFirstRunPerm hLM S h0 hS π : Fin (N + 1) → Fin (N + 1)) = k := by
    rw [← runCount_comp_cast hLM, hcomp, runCount_append_of_lt hlt,
      (runCount_eq_one_iff_monotone (Nat.succ_pos a) u).mpr hu_mono, hv_run]
    omega
  have hlen : firstRunLen (glueFirstRunPerm hLM S h0 hS π : Fin (N + 1) → Fin (N + 1)) = a + 1 := by
    rw [← firstRunLen_comp_cast hLM, hcomp]
    exact firstRunLen_append_of_monotone_of_lt hu_mono hlt
  exact ⟨mem_flattenedPermsOfRuns.mpr ⟨hflat, hrun⟩, hlen⟩

private lemma card_flattenedPerms_firstRun_filter {N a b k : ℕ} (hk : 2 ≤ k)
    (hLM : (a + 1) + (b + 1) = N + 1)
    (P : Equiv.Perm (Fin (N + 1)) → Prop) [DecidablePred P]
    (Q : Finset (Fin (N + 1)) → Prop) [DecidablePred Q]
    (hPQ : ∀ (S : Finset (Fin (N + 1))) (h0 : (0 : Fin (N + 1)) ∉ S) (hS : S.card = a)
      (π : Equiv.Perm (Fin (b + 1))),
      π ∈ flattenedPermsOfRuns (b + 1) (k - 1) →
      (∃ x ∈ S, ∃ y ∈ (insert (0 : Fin (N + 1)) S)ᶜ, y < x) →
      (P (glueFirstRunPerm hLM S h0 hS π) ↔ Q S)) :
    ((flattenedPermsOfRuns (N + 1) k).filter fun (σ : Equiv.Perm (Fin (N + 1))) ↦
      firstRunLen (σ : Fin (N + 1) → Fin (N + 1)) = a + 1 ∧ P σ).card =
      (((Finset.univ.erase (0 : Fin (N + 1))).powersetCard a).filter fun S ↦
        (∃ x ∈ S, ∃ y ∈ (insert (0 : Fin (N + 1)) S)ᶜ, y < x) ∧ Q S).card *
        flattenedPermCount (b + 1) (k - 1) := by
  rw [flattenedPermCount_def, ← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun p hp ↦
      let hmemS := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
      let h0 : (0 : Fin (N + 1)) ∉ p.1 := fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hmemS).1 h)).1 rfl
      let hS : p.1.card = a := (Finset.mem_powersetCard.mp hmemS).2
      glueFirstRunPerm hLM p.1 h0 hS p.2)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun σ hσ ↦ ?_)
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hmemS, hlt_ex, hQ⟩ := Finset.mem_filter.mp hp1
    have h0 : (0 : Fin (N + 1)) ∉ p.1 := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hmemS).1 h)).1 rfl
    have hS : p.1.card = a := (Finset.mem_powersetCard.mp hmemS).2
    obtain ⟨hmem_runs, hlen⟩ := glueFirstRunPerm_mem_iff hk hLM h0 hS hp2 hlt_ex
    exact Finset.mem_filter.mpr ⟨hmem_runs, hlen, (hPQ p.1 h0 hS p.2 hp2 hlt_ex).mpr hQ⟩
  · dsimp only at heq
    obtain ⟨hp1_1, _⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hp2_1, _⟩ := Finset.mem_product.mp hp₂
    have h0_1 : (0 : Fin (N + 1)) ∉ p₁.1 := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp1_1).1).1 h)).1 rfl
    have hS_1 : p₁.1.card = a := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp1_1).1).2
    have h0_2 : (0 : Fin (N + 1)) ∉ p₂.1 := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp2_1).1).1 h)).1 rfl
    have hS_2 : p₂.1.card = a := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp2_1).1).2
    have hins_eq : insert (0 : Fin (N + 1)) p₁.1 = insert (0 : Fin (N + 1)) p₂.1 := by
      ext x
      have hx1 : x ∈ insert (0 : Fin (N + 1)) p₁.1 ↔
          ∃ i : Fin (a + 1), glueFirstRunPerm hLM p₁.1 h0_1 hS_1 p₁.2
            (Fin.cast hLM (Fin.castAdd (b + 1) i)) = x := by
        simp only [glueFirstRunPerm_apply_cast, Fin.append_left]
        change x ∈ insert (0 : Fin (N + 1)) p₁.1 ↔
          x ∈ Set.range ((insert (0 : Fin (N + 1)) p₁.1).orderEmbOfFin _)
        rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
      have hx2 : x ∈ insert (0 : Fin (N + 1)) p₂.1 ↔
          ∃ i : Fin (a + 1), glueFirstRunPerm hLM p₂.1 h0_2 hS_2 p₂.2
            (Fin.cast hLM (Fin.castAdd (b + 1) i)) = x := by
        simp only [glueFirstRunPerm_apply_cast, Fin.append_left]
        change x ∈ insert (0 : Fin (N + 1)) p₂.1 ↔
          x ∈ Set.range ((insert (0 : Fin (N + 1)) p₂.1).orderEmbOfFin _)
        rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
      rw [hx1, hx2, heq]
    have hp12 : p₁.1 = p₂.1 := by
      have herase := congrArg (fun T : Finset (Fin (N + 1)) ↦ T.erase 0) hins_eq
      simpa only [Finset.erase_insert h0_1, Finset.erase_insert h0_2] using herase
    rcases p₁ with ⟨S₁, π₁⟩
    rcases p₂ with ⟨S₂, π₂⟩
    dsimp only at hp12
    subst hp12
    refine Prod.ext rfl ?_
    have hdest : destandardizePerm (insert (0 : Fin (N + 1)) S₁)ᶜ
        (card_compl_insert_zero_eq hLM h0_1 hS_1) π₁ =
        destandardizePerm (insert (0 : Fin (N + 1)) S₁)ᶜ
        (card_compl_insert_zero_eq hLM h0_1 hS_1) π₂ := by
      funext j
      have hj := DFunLike.congr_fun heq (Fin.cast hLM (Fin.natAdd (a + 1) j))
      simpa only [glueFirstRunPerm_apply_cast, Fin.append_right] using hj
    exact destandardizePerm_injective _ _ hdest
  · obtain ⟨hσ_runs, hlen, hPσ⟩ := Finset.mem_filter.mp hσ
    obtain ⟨hflat, hrun⟩ := mem_flattenedPermsOfRuns.mp hσ_runs
    have hσ0 : σ 0 = 0 := apply_zero_eq_zero_of_mem_flattenedPerms (mem_flattenedPerms.mpr hflat)
    let u : Fin (a + 1) → Fin (N + 1) := fun i ↦ σ (Fin.cast hLM (Fin.castAdd (b + 1) i))
    let v : Fin (b + 1) → Fin (N + 1) := fun j ↦ σ (Fin.cast hLM (Fin.natAdd (a + 1) j))
    have happ : Fin.append u v = (σ : Fin (N + 1) → Fin (N + 1)) ∘ Fin.cast hLM := by
      funext x; cases x using Fin.addCases <;> simp [u, v]
    have hlen_app : firstRunLen (Fin.append u v) = a + 1 := by
      rw [happ, firstRunLen_comp_cast]; exact hlen
    obtain ⟨hu_mono, hlt_uv⟩ := monotone_and_lt_of_firstRunLen_append_eq hlen_app
    have hu_inj : Function.Injective u := fun i₁ i₂ h ↦
      Fin.ext (by simpa using congrArg Fin.val (σ.injective h))
    have hv_inj : Function.Injective v := fun j₁ j₂ h ↦ by
      have hv := congrArg Fin.val (σ.injective h)
      simp only [Fin.val_cast, Fin.val_natAdd] at hv
      exact Fin.ext (by omega)
    have hu0 : u 0 = 0 := by
      change σ (Fin.cast hLM (Fin.castAdd (b + 1) 0)) = 0
      have h0eq : Fin.cast hLM (Fin.castAdd (b + 1) (0 : Fin (a + 1))) = 0 := Fin.ext rfl
      rw [h0eq, hσ0]
    let A : Finset (Fin (N + 1)) := Finset.univ.image u
    let S : Finset (Fin (N + 1)) := A.erase 0
    have h0_mem_A : (0 : Fin (N + 1)) ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hu0⟩
    have hins_S : insert (0 : Fin (N + 1)) S = A := Finset.insert_erase h0_mem_A
    have hA_card : A.card = a + 1 := by
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
    have h0_not_S : (0 : Fin (N + 1)) ∉ S := Finset.notMem_erase 0 A
    have hS_card : S.card = a := by
      have hcardS : S.card = A.card - 1 := Finset.card_erase_of_mem h0_mem_A
      rw [hcardS, hA_card]; rfl
    have hu_strict : StrictMono u := hu_mono.strictMono_of_injective hu_inj
    have hu_eq_emb : u = (insert (0 : Fin (N + 1)) S).orderEmbOfFin
        (card_insert_zero_eq h0_not_S hS_card) := by
      have hrange : Set.range (OrderEmbedding.ofStrictMono u hu_strict) =
          Set.range ((insert (0 : Fin (N + 1)) S).orderEmbOfFin
            (card_insert_zero_eq h0_not_S hS_card)) := by
        rw [Finset.range_orderEmbOfFin, hins_S]
        ext x; simp [A]
      exact funext fun i ↦ DFunLike.congr_fun
        ((OrderEmbedding.ofStrictMono u hu_strict).eq_of_range_eq hrange) i
    have hv_mem : ∀ j : Fin (b + 1), v j ∈ (insert (0 : Fin (N + 1)) S)ᶜ := fun j ↦ by
      rw [hins_S, Finset.mem_compl]
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have heq_idx := Fin.cast_injective hLM (σ.injective (hi.trans rfl))
      have := congrArg Fin.val heq_idx; simp at this; omega
    let hAc := card_compl_insert_zero_eq hLM h0_not_S hS_card
    let π : Equiv.Perm (Fin (b + 1)) :=
      standardizePerm (insert (0 : Fin (N + 1)) S)ᶜ hAc v hv_inj hv_mem
    have hv_eq_dest : destandardizePerm (insert (0 : Fin (N + 1)) S)ᶜ hAc π = v :=
      destandardizePerm_standardizePerm _ hAc v hv_inj hv_mem
    have hflat_app : IsFlattened (Fin.append u v) := by
      rw [happ, isFlattened_comp_cast]; exact hflat
    have hv_flat : IsFlattened v := isFlattened_right_of_append_of_lt hlt_uv hflat_app
    have hv_run : runCount v = k - 1 := by
      have hrc := runCount_append_of_lt hlt_uv
      rw [happ, runCount_comp_cast, hrun,
        (runCount_eq_one_iff_monotone (Nat.succ_pos a) u).mpr hu_mono] at hrc
      omega
    have hπ_mem : π ∈ flattenedPermsOfRuns (b + 1) (k - 1) := by
      refine mem_flattenedPermsOfRuns.mpr ⟨?_, ?_⟩
      · exact (isFlattened_standardizePerm _ hAc v hv_inj hv_mem).mpr hv_flat
      · exact (runCount_standardizePerm _ hAc v hv_inj hv_mem).trans hv_run
    have hπ0 : π 0 = 0 :=
      apply_zero_eq_zero_of_mem_flattenedPerms (mem_flattenedPerms.mpr (mem_flattenedPermsOfRuns.mp
        hπ_mem).1)
    have hlt_ex : ∃ x ∈ S, ∃ y ∈ (insert (0 : Fin (N + 1)) S)ᶜ, y < x := by
      refine (exists_lt_iff_destandardize_zero_lt_last hLM h0_not_S hS_card hπ0).mp ?_
      rw [hv_eq_dest, ← hu_eq_emb]
      exact hlt_uv
    have hglue_eq : glueFirstRunPerm hLM S h0_not_S hS_card π = σ := by
      apply Equiv.ext
      intro idx
      have hidx : idx = Fin.cast hLM (Fin.cast hLM.symm idx) := Fin.ext rfl
      conv_lhs => rw [hidx]
      rw [glueFirstRunPerm_apply_cast, ← hu_eq_emb, hv_eq_dest, happ]
      simp
    have hQS : Q S := (hPQ S h0_not_S hS_card π hπ_mem hlt_ex).mp (hglue_eq.symm ▸ hPσ)
    have hS_pow : S ∈ (Finset.univ.erase (0 : Fin (N + 1))).powersetCard a :=
      Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ by subst h; exact h0_not_S hx, Finset.mem_univ x⟩,
         hS_card⟩
    exact ⟨(S, π), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hS_pow, hlt_ex, hQS⟩, hπ_mem⟩,
      hglue_eq⟩

/-- **First-run recurrence for flattened permutations**: for `2 ≤ k < n`, splitting a flattened
permutation of `Fin n` with `k` runs after its first run yields
$f_{n, k} = \sum_{m = 1}^{n - 2} \bigl(\binom{n - 1}{m} - 1\bigr) f_{m, k - 1}$. -/
theorem flattenedPermCount_rec_firstRun {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    flattenedPermCount n k =
      ∑ m ∈ Finset.Icc 1 (n - 2),
        (Nat.choose (n - 1) m - 1) * flattenedPermCount m (k - 1) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN : 2 ≤ N := by omega
  rw [flattenedPermCount_def]
  have hpart : (flattenedPermsOfRuns (N + 1) k).card =
      ∑ m ∈ Finset.Icc 1 (N - 1),
        ((flattenedPermsOfRuns (N + 1) k).filter fun (σ : Equiv.Perm (Fin (N + 1))) ↦
          firstRunLen (σ : Fin (N + 1) → Fin (N + 1)) = N + 1 - m).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin (N + 1)) ↦
        N + 1 - firstRunLen (σ : Fin (N + 1) → Fin (N + 1)))
      (s := flattenedPermsOfRuns (N + 1) k)
      (t := Finset.Icc 1 (N - 1))
      (fun σ hσ ↦ by
        obtain ⟨hflat, hrun⟩ := mem_flattenedPermsOfRuns.mp hσ
        obtain ⟨M, hNM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        have hle : firstRunLen (σ : Fin (N + 1) → Fin (N + 1)) ≤ N :=
          firstRunLen_le_of_two_le_runCount (hrun ▸ hk)
        have hge : 2 ≤ firstRunLen (σ : Fin (N + 1) → Fin (N + 1)) := by
          subst hNM; exact two_le_firstRunLen_of_isFlattened hflat
        rw [Finset.mem_coe, Finset.mem_Icc]
        dsimp only
        omega)
    rw [hfib]
    refine Finset.sum_congr rfl fun m hm ↦ congrArg Finset.card ?_
    ext σ
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    have hle := firstRunLen_le (σ : Fin (N + 1) → Fin (N + 1))
    have hm_mem := Finset.mem_Icc.mp hm
    omega
  rw [hpart]
  have hIcc : N + 1 - 2 = N - 1 := by omega
  rw [hIcc, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  let a := N - m
  let b := m - 1
  have ha : 1 ≤ a := by omega
  have hLM : (a + 1) + (b + 1) = N + 1 := by omega
  have ha1 : N + 1 - m = a + 1 := by omega
  have hb1 : b + 1 = m := by omega
  have hfilter_true : ((flattenedPermsOfRuns (N + 1) k).filter fun (σ : Equiv.Perm (Fin (N + 1))) ↦
      firstRunLen (σ : Fin (N + 1) → Fin (N + 1)) = N + 1 - m) =
      ((flattenedPermsOfRuns (N + 1) k).filter fun (σ : Equiv.Perm (Fin (N + 1))) ↦
        firstRunLen (σ : Fin (N + 1) → Fin (N + 1)) = a + 1 ∧ True) := by
    ext σ; simp [ha1]
  rw [hfilter_true,
    card_flattenedPerms_firstRun_filter hk hLM (fun _ ↦ True) (fun _ ↦ True)
      (fun _ _ _ _ _ _ ↦ Iff.rfl),
    hb1]
  congr 1
  let S₀ : Finset (Fin (N + 1)) := Finset.univ.filter fun x : Fin (N + 1) ↦ 1 ≤ x.1 ∧ x.1 < a + 1
  have hS₀_card : S₀.card = a := by
    let f : Fin a → Fin (N + 1) := fun i ↦ ⟨i.1 + 1, by have := i.isLt; omega⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
      Fin.ext (Nat.succ.inj (congrArg Fin.val h))
    have heq : S₀ = Finset.univ.image f := by
      ext z
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      refine ⟨fun ⟨hz1, hza⟩ ↦ ⟨⟨z.1 - 1, by omega⟩, Fin.ext (by dsimp only; omega)⟩,
        fun ⟨i, hi⟩ ↦ ?_⟩
      rw [← hi]
      have := i.isLt
      dsimp only
      omega
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hS₀_mem : S₀ ∈ (Finset.univ.erase (0 : Fin (N + 1))).powersetCard a := by
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hS₀_card⟩
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_erase.mpr ⟨fun h ↦ by subst h; simp at hx', Finset.mem_univ x⟩
  have herase_eq : (((Finset.univ.erase (0 : Fin (N + 1))).powersetCard a).filter fun S ↦
      (∃ x ∈ S, ∃ y ∈ (insert (0 : Fin (N + 1)) S)ᶜ, y < x) ∧ True) =
      ((Finset.univ.erase (0 : Fin (N + 1))).powersetCard a).erase S₀ := by
    ext S
    simp only [and_true, Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun ⟨hS, x, hxS, y, hyAc, hyx⟩ ↦ ⟨?_, hS⟩, fun ⟨hne, hS⟩ ↦ ⟨hS, ?_⟩⟩
    · intro hSS₀
      subst hSS₀
      have hx' := (Finset.mem_filter.mp hxS).2
      have hy_not := Finset.mem_compl.mp hyAc
      have hy0 : y ≠ 0 := fun h ↦ hy_not (by subst h; simp)
      have hy_ge : a + 1 ≤ y.1 := by
        by_contra hlt
        exact hy_not (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ y, Nat.pos_of_ne_zero (Fin.val_ne_of_ne hy0), not_le.mp hlt⟩))
      have := Fin.lt_def.mp hyx
      omega
    · by_contra! hall
      apply hne
      have h0_not : (0 : Fin (N + 1)) ∉ S := fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 h)).1 rfl
      have hScard : S.card = a := (Finset.mem_powersetCard.mp hS).2
      refine Finset.eq_of_subset_of_card_le (fun x hxS ↦ ?_) (by rw [hS₀_card, hScard])
      have hx_ne0 : x ≠ (0 : Fin (N + 1)) := fun h ↦ h0_not (h ▸ hxS)
      have hx0 : 1 ≤ x.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx_ne0)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, ?_⟩
      by_contra hge
      have hsub : insert (0 : Fin (N + 1)) S₀ ⊆ insert (0 : Fin (N + 1)) S := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyS₀
        · exact Finset.mem_insert_self 0 S
        · by_contra hynot
          have hle := hall x hxS y (Finset.mem_compl.mpr hynot)
          have hy_lt := (Finset.mem_filter.mp hyS₀).2.2
          have := Fin.le_def.mp hle
          omega
      have hx_not_S₀ : x ∉ insert (0 : Fin (N + 1)) S₀ := by
        simp only [Finset.mem_insert, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro (rfl | ⟨_, hlt⟩) <;> omega
      have hssub : insert (0 : Fin (N + 1)) S₀ ⊂ insert (0 : Fin (N + 1)) S :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq ↦ hx_not_S₀ (heq ▸ Finset.mem_insert_of_mem hxS)⟩
      have hcard_lt := Finset.card_lt_card hssub
      have h0_not_S₀ : (0 : Fin (N + 1)) ∉ S₀ := by simp [S₀]
      rw [Finset.card_insert_of_notMem h0_not_S₀, Finset.card_insert_of_notMem h0_not,
        hS₀_card, hScard] at hcard_lt
      exact Nat.lt_irrefl _ hcard_lt
  rw [herase_eq, Finset.card_erase_of_mem hS₀_mem, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsymm : (N + 1 - 1).choose a = N.choose m := by
    rw [Nat.add_sub_cancel]
    exact Nat.choose_symm (by omega)
  rw [hsymm]

/-- General binomial recurrence for flattened permutations: for all `1 ≤ n` and `1 ≤ k`,
$f_{n + 2, k} = f_{n + 1, k} + \sum_{i = 1}^{n} \binom{n}{i} f_{n + 1 - i, k - 1}$. -/
theorem flattenedPermCount_succ_succ {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    flattenedPermCount (n + 2) k =
      flattenedPermCount (n + 1) k +
        ∑ i ∈ Finset.Icc 1 n, Nat.choose n i * flattenedPermCount (n + 1 - i) (k - 1) := by
  rw [flattenedPermCount_def (n + 2) k]
  have hsplit : (flattenedPermsOfRuns (n + 2) k).card =
      ((flattenedPermsOfRuns (n + 2) k).filter fun (σ : Equiv.Perm (Fin (n + 2))) ↦ σ 1 = 1).card +
        ((flattenedPermsOfRuns (n + 2) k).filter fun (σ : Equiv.Perm (Fin (n + 2))) ↦
          ¬ σ 1 = 1).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  rw [hsplit]
  congr 1
  · rw [flattenedPermCount_def]
    symm
    refine Finset.card_bij
      (fun (τ : Equiv.Perm (Fin (n + 1))) _ ↦
        have hinj : Function.Injective (insertAt 0 (0 : Fin (n + 2)) (Fin.succ ∘ τ)) :=
          insertAt_injective 0 (Fin.succ_injective _ |>.comp τ.injective)
            (fun _ ↦ Fin.succ_ne_zero _)
        Equiv.ofBijective (insertAt 0 (0 : Fin (n + 2)) (Fin.succ ∘ τ))
          (Finite.injective_iff_bijective.mp hinj))
      (fun τ hτ ↦ ?_) (fun τ₁ _ τ₂ _ heq ↦ ?_) (fun σ hσ ↦ ?_)
    · obtain ⟨hflat, hrun⟩ := mem_flattenedPermsOfRuns.mp hτ
      have hτ0 : τ 0 = 0 := apply_zero_eq_zero_of_mem_flattenedPerms (mem_flattenedPerms.mpr hflat)
      have hflat' : IsFlattened (Fin.succ ∘ (τ : Fin (n + 1) → Fin (n + 1))) :=
        (isFlattened_comp_strictMono Fin.strictMono_succ _).mpr hflat
      have hrun' : runCount (Fin.succ ∘ (τ : Fin (n + 1) → Fin (n + 1))) = k :=
        (runCount_comp_strictMono Fin.strictMono_succ _).trans hrun
      have hle0 : (0 : Fin (n + 2)) ≤ (Fin.succ ∘ τ) 0 := Fin.zero_le _
      refine Finset.mem_filter.mpr ⟨mem_flattenedPermsOfRuns.mpr
        ⟨isFlattened_insertAt_zero_of_le hle0 hflat',
         (runCount_insertAt_zero_of_le hle0).trans hrun'⟩, ?_⟩
      change insertAt 0 (0 : Fin (n + 2)) (Fin.succ ∘ τ) 1 = 1
      have h01 : (0 : Fin (n + 2)) < 1 := Fin.mk_lt_mk.mpr Nat.one_pos
      rw [insertAt_apply_of_gt h01]
      change Fin.succ (τ 0) = 1
      rw [hτ0]; rfl
    · apply Equiv.ext
      intro j
      have hj := DFunLike.congr_fun heq j.succ
      change insertAt 0 (0 : Fin (n + 2)) (Fin.succ ∘ τ₁) j.succ =
        insertAt 0 (0 : Fin (n + 2)) (Fin.succ ∘ τ₂) j.succ at hj
      rw [insertAt_apply_of_gt (Fin.succ_pos j), insertAt_apply_of_gt (Fin.succ_pos j)] at hj
      exact Fin.succ_injective _ hj
    · obtain ⟨hσ_runs, hσ1⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hflat, hrun⟩ := mem_flattenedPermsOfRuns.mp hσ_runs
      have hσ0 : σ 0 = 0 := apply_zero_eq_zero_of_mem_flattenedPerms (mem_flattenedPerms.mpr hflat)
      have hne0 : ∀ j : Fin (n + 1), σ j.succ ≠ 0 := fun j h ↦
        Fin.succ_ne_zero j (σ.injective (h.trans hσ0.symm))
      let g : Fin (n + 1) → Fin (n + 1) := fun j ↦ (σ j.succ).pred (hne0 j)
      have hg_succ : ∀ j : Fin (n + 1), (g j).succ = σ j.succ := fun j ↦
        Fin.succ_pred (σ j.succ) (hne0 j)
      have hg_inj : Function.Injective g := fun j₁ j₂ h ↦
        Fin.succ_injective _ (σ.injective (by rw [← hg_succ j₁, ← hg_succ j₂, h]))
      let τ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective g
        (Finite.injective_iff_bijective.mp hg_inj)
      have hins_eq : insertAt 0 (0 : Fin (n + 2)) (Fin.succ ∘ τ) =
          (σ : Fin (n + 2) → Fin (n + 2)) := by
        funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rw [insertAt_apply_same, hσ0]
        · rw [insertAt_apply_of_gt (Fin.succ_pos j)]
          exact hg_succ j
      have hrun_τ : runCount (τ : Fin (n + 1) → Fin (n + 1)) = k := by
        have hrc := runCount_insertAt_zero_of_le (w := Fin.succ ∘ (τ : Fin (n + 1) → Fin (n + 1)))
          (Fin.zero_le _)
        rw [hins_eq, hrun, runCount_comp_strictMono Fin.strictMono_succ] at hrc
        exact hrc.symm
      have hflat_τ : IsFlattened (τ : Fin (n + 1) → Fin (n + 1)) := by
        intro a b ha hb hab
        have hmem_a : (1 : Fin (n + 2)).succAbove a ∈ runStartFinset σ := by
          rw [← hins_eq, runStartFinset_insertAt_zero_of_le (Fin.zero_le _)]
          exact Finset.mem_map.mpr ⟨a, mem_runStartFinset.mpr
            ((isRunStart_comp_strictMono Fin.strictMono_succ _ a).mpr ha), rfl⟩
        have hmem_b : (1 : Fin (n + 2)).succAbove b ∈ runStartFinset σ := by
          rw [← hins_eq, runStartFinset_insertAt_zero_of_le (Fin.zero_le _)]
          exact Finset.mem_map.mpr ⟨b, mem_runStartFinset.mpr
            ((isRunStart_comp_strictMono Fin.strictMono_succ _ b).mpr hb), rfl⟩
        have hle := hflat (mem_runStartFinset.mp hmem_a) (mem_runStartFinset.mp hmem_b)
          ((Fin.strictMono_succAbove 1).monotone hab)
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨ta, rfl⟩
        · have hτ0 : τ 0 = 0 := by
            change g 0 = 0
            apply Fin.succ_injective
            rw [hg_succ 0]
            exact hσ1
          rw [hτ0]; exact Fin.zero_le _
        · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨tb, rfl⟩
          · exact False.elim (not_lt_of_ge hab (Fin.succ_pos ta))
          · have hsa : (1 : Fin (n + 2)).succAbove ta.succ = ta.succ.succ :=
              Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp))
            have hsb : (1 : Fin (n + 2)).succAbove tb.succ = tb.succ.succ :=
              Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp))
            rw [hsa, hsb, ← hg_succ ta.succ, ← hg_succ tb.succ] at hle
            exact Fin.strictMono_succ.le_iff_le.mp hle
      refine ⟨τ, mem_flattenedPermsOfRuns.mpr ⟨hflat_τ, hrun_τ⟩, ?_⟩
      apply Equiv.ext
      intro i
      exact congrFun hins_eq i
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · have hempty : ((flattenedPermsOfRuns (n + 2) 1).filter
          fun (σ : Equiv.Perm (Fin (n + 2))) ↦ ¬ σ 1 = 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ
        obtain ⟨hruns, hne1⟩ := Finset.mem_filter.mp hσ
        obtain ⟨_, hrun1⟩ := mem_flattenedPermsOfRuns.mp hruns
        have hmono : Monotone (σ : Fin (n + 2) → Fin (n + 2)) :=
          (runCount_eq_one_iff_monotone (Nat.succ_pos _) _).mp hrun1
        have hstrict : StrictMono (σ : Fin (n + 2) → Fin (n + 2)) :=
          hmono.strictMono_of_injective σ.injective
        have hinv : StrictMono (σ.symm : Fin (n + 2) → Fin (n + 2)) := fun x y hxy ↦ by
          by_contra! hge
          exact not_le_of_gt hxy (by simpa using hstrict.monotone hge)
        have hstep : ∀ (ρ : Equiv.Perm (Fin (n + 2))),
            StrictMono (ρ : Fin (n + 2) → Fin (n + 2)) → ∀ j : Fin (n + 2), j ≤ ρ j := by
          intro ρ hρ ⟨m, hm⟩
          induction m with
          | zero => exact Fin.zero_le _
          | succ m ih =>
            have hm' : m < n + 2 := Nat.lt_of_succ_lt hm
            exact Fin.le_def.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt (Fin.le_def.mp (ih hm'))
              (hρ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)))))
        have h1 : σ 1 = 1 := le_antisymm
          (by simpa using hstep σ.symm hinv (σ 1)) (hstep σ hstrict 1)
        exact hne1 h1
      rw [hempty, Finset.card_empty]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_le : i ≤ n := (Finset.mem_Icc.mp hi).2
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [Nat.sub_self, hsub, flattenedPermCount_succ_zero, mul_zero]
    · have hk' : 2 ≤ k := hk2
      have hval1 : ((1 : Fin (n + 2)) : ℕ) = 1 := rfl
      have hval0 : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
      have hne10 : (1 : Fin (n + 2)) ≠ 0 := fun h ↦ by
        have hv := congrArg Fin.val h; rw [hval1, hval0] at hv; exact Nat.one_ne_zero hv
      have hpart : ((flattenedPermsOfRuns (n + 2) k).filter
          fun (σ : Equiv.Perm (Fin (n + 2))) ↦ ¬ σ 1 = 1).card =
          ∑ i ∈ Finset.Icc 1 n,
            ((flattenedPermsOfRuns (n + 2) k).filter fun (σ : Equiv.Perm (Fin (n + 2))) ↦
              firstRunLen (σ : Fin (n + 2) → Fin (n + 2)) = i + 1 ∧ ¬ σ 1 = 1).card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := fun σ : Equiv.Perm (Fin (n + 2)) ↦
            firstRunLen (σ : Fin (n + 2) → Fin (n + 2)) - 1)
          (s := (flattenedPermsOfRuns (n + 2) k).filter
            fun (σ : Equiv.Perm (Fin (n + 2))) ↦ ¬ σ 1 = 1)
          (t := Finset.Icc 1 n)
          (fun σ hσ ↦ by
            obtain ⟨hruns, _⟩ := Finset.mem_filter.mp hσ
            obtain ⟨hflat, hrun⟩ := mem_flattenedPermsOfRuns.mp hruns
            have hge := two_le_firstRunLen_of_isFlattened hflat
            have hle := firstRunLen_le_of_two_le_runCount (hrun ▸ hk')
            rw [Finset.mem_coe, Finset.mem_Icc]
            dsimp only
            omega)
        rw [hfib]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg Finset.card ?_
        ext σ
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨⟨hr, hne⟩, hlen⟩ ↦ ⟨hr, ?_, hne⟩, fun ⟨hr, hlen, hne⟩ ↦ ⟨⟨hr, hne⟩, ?_⟩⟩
        · have hge := two_le_firstRunLen_of_isFlattened (mem_flattenedPermsOfRuns.mp hr).1
          omega
        · omega
      rw [hpart]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
      let b := n - i
      have hLM : (i + 1) + (b + 1) = (n + 1) + 1 := by omega
      have hb1 : b + 1 = n + 1 - i := by omega
      rw [card_flattenedPerms_firstRun_filter hk' hLM (fun σ ↦ ¬ σ 1 = 1)
        (fun S ↦ (1 : Fin (n + 2)) ∉ S) (fun S h0 hS π _ _ ↦ ?_), hb1]
      · congr 1
        let U : Finset (Fin (n + 2)) := (Finset.univ.erase (0 : Fin (n + 2))).erase 1
        have hU_eq : (((Finset.univ.erase (0 : Fin (n + 2))).powersetCard i).filter fun S ↦
            (∃ x ∈ S, ∃ y ∈ (insert (0 : Fin (n + 2)) S)ᶜ, y < x) ∧ (1 : Fin (n + 2)) ∉ S) =
            U.powersetCard i := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_powersetCard, U]
          constructor
          · rintro ⟨⟨hsub0, hScard⟩, _, h1not⟩
            exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ by subst h; exact h1not hx, hsub0 hx⟩,
              hScard⟩
          · rintro ⟨hsubU, hScard⟩
            have hsub0 : S ⊆ Finset.univ.erase 0 := fun x hx ↦ (Finset.mem_erase.mp (hsubU hx)).2
            have h1not : (1 : Fin (n + 2)) ∉ S := fun h1 ↦ (Finset.mem_erase.mp (hsubU h1)).1 rfl
            have hne : S.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨x, hxS⟩ := hne
            have hx1 : x.1 ≠ 1 := by
              have h := Fin.val_ne_of_ne ((Finset.mem_erase.mp (hsubU hxS)).1)
              rwa [hval1] at h
            have hx0 : x.1 ≠ 0 := Fin.val_ne_of_ne ((Finset.mem_erase.mp (hsub0 hxS)).1)
            have hxgt1 : (1 : Fin (n + 2)) < x := Fin.lt_def.mpr (by rw [hval1]; omega)
            have h1Ac : (1 : Fin (n + 2)) ∈ (insert (0 : Fin (n + 2)) S)ᶜ := by
              rw [Finset.mem_compl, Finset.mem_insert, not_or]
              exact ⟨hne10, h1not⟩
            exact ⟨⟨hsub0, hScard⟩, ⟨x, hxS, 1, h1Ac, hxgt1⟩, h1not⟩
        have hU_card : U.card = n := by
          have h1mem : (1 : Fin (n + 2)) ∈ Finset.univ.erase (0 : Fin (n + 2)) :=
            Finset.mem_erase.mpr ⟨hne10, Finset.mem_univ 1⟩
          rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
          omega
        rw [hU_eq, Finset.card_powersetCard, hU_card]
      · let emb := (insert (0 : Fin (n + 2)) S).orderEmbOfFin (card_insert_zero_eq h0 hS)
        have h1_cast : (1 : Fin (n + 2)) = Fin.cast hLM (Fin.castAdd (b + 1) ⟨1, by omega⟩) :=
          Fin.ext hval1
        have happ1 : glueFirstRunPerm hLM S h0 hS π 1 = emb ⟨1, by omega⟩ := by
          conv_lhs => rw [h1_cast, glueFirstRunPerm_apply_cast, Fin.append_left]
        rw [happ1]
        have hemb0 : emb 0 = 0 := orderEmbOfFin_insert_zero_zero _
        refine not_congr ⟨fun hemb1 ↦ ?_, fun h1S ↦ ?_⟩
        · have hmem : emb ⟨1, by omega⟩ ∈ insert (0 : Fin (n + 2)) S :=
            Finset.orderEmbOfFin_mem _ _ _
          rw [hemb1] at hmem
          exact (Finset.mem_insert.mp hmem).resolve_left hne10
        · have h1_range : (1 : Fin (n + 2)) ∈ Set.range emb := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem h1S
          obtain ⟨j, hj⟩ := h1_range
          have hj_ne0 : j ≠ 0 := fun h ↦ by
            rw [h, hemb0] at hj
            exact hne10 hj.symm
          have hj_ge1 : (⟨1, by omega⟩ : Fin (i + 1)) ≤ j :=
            Fin.le_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj_ne0))
          have hgt0 : (0 : Fin (n + 2)) < emb ⟨1, by omega⟩ := by
            rw [← hemb0]; exact emb.strictMono (Fin.mk_lt_mk.mpr Nat.one_pos)
          have hle1 : emb ⟨1, by omega⟩ ≤ 1 := hj ▸ emb.monotone hj_ge1
          exact le_antisymm hle1
            (Fin.le_def.mpr (by rw [hval1]; exact Nat.succ_le_of_lt (Fin.lt_def.mp hgt0)))

/-- **Binomial recurrence for flattened permutations**: for all `1 ≤ k ≤ n`,
$f_{n + 2, k} = f_{n + 1, k} + \sum_{i = 1}^{n} \binom{n}{i} f_{n + 1 - i, k - 1}$. -/
theorem flattenedPermCount_rec_binom {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    flattenedPermCount (n + 2) k =
      flattenedPermCount (n + 1) k +
        ∑ i ∈ Finset.Icc 1 n, Nat.choose n i * flattenedPermCount (n + 1 - i) (k - 1) :=
  flattenedPermCount_succ_succ (hk.trans hkn) hk

end FirstRunRecurrences

end

end Papers.arxiv_2210_14206
