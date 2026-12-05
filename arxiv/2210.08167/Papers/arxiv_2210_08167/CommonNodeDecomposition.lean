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

public import Papers.arxiv_2210_08167.CommonNodePaths

/-!
# First-Return Walk Decomposition at a Common Node (`arXiv:2210.08167`)

Formalizes the first-return walk decomposition bijection `firstReturnWalkEquivCommonNode` at a
common node `v` of the metatile generating digraph, together with well-founded invariant and
measure criteria for establishing common nodes.

## Main declarations

- **Walk decomposition bijection**: `exists_isCycleWalk_of_repeat`,
  `firstReturnWalkEquivCommonNode`, `firstReturnWalkEquivCommonNode_symm_inl_val`,
  `firstReturnWalkEquivCommonNode_symm_inr_val`,
  `walkLength_firstReturnWalkEquivCommonNode_symm_inl`,
  `walkCombs_firstReturnWalkEquivCommonNode_symm_inl`,
  `walkLength_firstReturnWalkEquivCommonNode_symm_inr`,
  `walkCombs_firstReturnWalkEquivCommonNode_symm_inr`,
  `walkLength_eq_of_firstReturnWalkEquivCommonNode_eq_inl`,
  `walkCombs_eq_of_firstReturnWalkEquivCommonNode_eq_inl`,
  `walkLength_eq_of_firstReturnWalkEquivCommonNode_eq_inr`,
  `walkCombs_eq_of_firstReturnWalkEquivCommonNode_eq_inr`.
- **Common-node criteria**: `isCommonNode_of_invariant`,
  `isCommonNode_of_reachable_zero_or_node`, `isCommonNode_of_measure`,
  `isCommonNode_of_finset_measure`.

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 4, lines 530–550 (first-return walk decomposition at a common node in the proof of
  Theorem 4.3 `T:CN`): `firstReturnWalkEquivCommonNode`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### First-Return Walk Decomposition Bijection -/

section WalkDecomposition

/-- Extracting a minimal-span cycle walk from any repeat along `walkTrace C s steps`. -/
theorem exists_isCycleWalk_of_repeat {C : Comb} {s : MetatileState} {steps : List TileStep}
    {i j : ℕ} (hij : i < j) (hj : j ≤ steps.length)
    (heq : (walkTrace C s steps)[i]'(by rw [length_walkTrace]; omega) =
      (walkTrace C s steps)[j]'(by rw [length_walkTrace]; omega)) :
    ∃ i' j' : ℕ, i ≤ i' ∧ i' < j' ∧ j' ≤ j ∧
      let u := walkState C s (steps.take i')
      let sub := (steps.drop i').take (j' - i')
      IsCycleWalk C u sub ∧
        ∀ t ∈ walkTrace C u sub, ∃ (k : ℕ) (hk : k ≤ steps.length), i' ≤ k ∧ k ≤ j' ∧
          t = (walkTrace C s steps)[k]'(by rw [length_walkTrace]; omega) := by
  induction hd : j - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    let u := walkState C s (steps.take i)
    let sub := (steps.drop i).take (j - i)
    have hsub_len : sub.length = j - i := by
      simp only [sub, List.length_take, List.length_drop]; omega
    have hsub_take : ∀ m ≤ j - i, steps.take i ++ sub.take m = steps.take (i + m) := fun m hm ↦ by
      rw [show sub.take m = (steps.drop i).take m by
        simp only [sub, List.take_take, Nat.min_eq_left hm]]
      exact List.take_add.symm
    have htrace_sub : ∀ m (hm : m ≤ j - i),
        (walkTrace C u sub)[m]'(by rw [length_walkTrace, hsub_len]; omega) =
          (walkTrace C s steps)[i + m]'(by rw [length_walkTrace]; omega) := fun m hm ↦ by
      rw [getElem_walkTrace, getElem_walkTrace, ← hsub_take m hm, walkState_append]
    have hsub_ne : sub ≠ [] := fun hnil ↦ by
      have : sub.length = 0 := by simp [hnil]
      omega
    have hsub_end : walkState C u sub = u := by
      have heq' := heq
      rw [getElem_walkTrace, getElem_walkTrace] at heq'
      have hij_eq : i + (j - i) = j := by omega
      rw [show u = walkState C s (steps.take i) from rfl, ← walkState_append,
        show sub = sub.take (j - i) from (List.take_of_length_le hsub_len.le).symm,
        hsub_take (j - i) le_rfl, hij_eq, ← heq']
    by_cases hnd : (walkTrace C u sub).dropLast.Nodup
    · refine ⟨i, j, le_rfl, hij, le_rfl,
          isCycleWalk_iff.mpr ⟨hsub_ne, hsub_end, hnd⟩, fun t ht ↦ ?_⟩
      rcases mem_walkTrace_iff.mp ht with ⟨m, hm, rfl⟩; rw [hsub_len] at hm
      refine ⟨i + m, by omega, by omega, by omega, ?_⟩
      rw [← htrace_sub m hm, getElem_walkTrace]
    · rcases exists_lt_getElem_eq_of_not_nodup hnd with ⟨a, b, ha, hb, hab, heq_ab⟩
      rw [List.length_dropLast, length_walkTrace, hsub_len] at ha hb
      rw [List.getElem_dropLast, List.getElem_dropLast] at heq_ab
      rw [htrace_sub a (by omega), htrace_sub b (by omega)] at heq_ab
      rcases ih ((i + b) - (i + a)) (by omega) (i := i + a) (j := i + b)
        (by omega) (by omega) heq_ab rfl with ⟨i', j', hi', hij', hj', hres⟩
      exact ⟨i', j', by omega, hij', by omega, hres⟩

private lemma false_of_repeat_avoiding {C : Comb} {v s : MetatileState} (hv : IsCommonNode C v)
    (hs : ReachableFromZero C s) {steps : List TileStep} {i j : ℕ} (hij : i < j)
    (hj : j ≤ steps.length)
    (heq : (walkTrace C s steps)[i]'(by rw [length_walkTrace]; omega) =
      (walkTrace C s steps)[j]'(by rw [length_walkTrace]; omega))
    (havoid : ∀ (k : ℕ) (_hk : k ≤ steps.length), i ≤ k → k ≤ j →
      (walkTrace C s steps)[k]'(by rw [length_walkTrace]; omega) ≠ .zero ∧
        (walkTrace C s steps)[k]'(by rw [length_walkTrace]; omega) ≠ v) : False := by
  rcases exists_isCycleWalk_of_repeat hij hj heq with ⟨i', j', _, _, _, hcyc, hslice⟩
  have hnz : MetatileState.zero ∉ walkTrace C (walkState C s (steps.take i'))
      ((steps.drop i').take (j' - i')) := by
    intro hm; rcases hslice _ hm with ⟨k, hk, hk1, hk2, htk⟩
    exact (havoid k hk (by omega) (by omega)).1 htk.symm
  have hv_mem := (isCommonNode_iff.mp hv).2.2 _ (hs.walkState _) _ hcyc hnz
  rcases hslice _ hv_mem with ⟨k, hk, hk1, hk2, htk⟩
  exact (havoid k hk (by omega) (by omega)).2 htk.symm

private lemma isSimpleWalk_of_avoiding {C : Comb} {v s : MetatileState} (hv : IsCommonNode C v)
    (hs : ReachableFromZero C s) {steps : List TileStep} (hs_end : s = .zero ∨ s = v)
    (he_end : walkState C s steps = .zero ∨ walkState C s steps = v)
    (h0_ne_end : s ≠ walkState C s steps)
    (hmid : ∀ m, 1 ≤ m → m < steps.length →
      walkState C s (steps.take m) ≠ .zero ∧ walkState C s (steps.take m) ≠ v) :
    IsSimpleWalk C s steps := by
  by_contra hnd
  rw [isSimpleWalk_iff] at hnd
  rcases exists_lt_getElem_eq_of_not_nodup hnd with ⟨i, j, hi, hj, hij, heq⟩
  rw [length_walkTrace] at hi hj
  have hi0 : i ≠ 0 := by
    intro rfl
    have h0 : (walkTrace C s steps)[0]'(by rw [length_walkTrace]; omega) = s := by
      rw [getElem_walkTrace]; simp
    have hj_eq : walkState C s (steps.take j) = s := by
      rw [← getElem_walkTrace C s steps (by rw [length_walkTrace]; omega), ← heq, h0]
    by_cases hj_end : j = steps.length
    · subst hj_end; rw [List.take_length] at hj_eq; exact h0_ne_end hj_eq.symm
    · rcases hs_end with rfl | rfl
      · exact (hmid j (by omega) (by omega)).1 hj_eq
      · exact (hmid j (by omega) (by omega)).2 hj_eq
  have hj_lt : j < steps.length := by
    by_contra hge; have hj_end : j = steps.length := by omega
    subst hj_end
    have hlast : (walkTrace C s steps)[steps.length]'(by rw [length_walkTrace]; omega) =
        walkState C s steps := by
      rw [getElem_walkTrace, List.take_length]
    have hi_eq : walkState C s (steps.take i) = walkState C s steps := by
      rw [← getElem_walkTrace C s steps (by rw [length_walkTrace]; omega), heq, hlast]
    rcases he_end with hend0 | hendv
    · exact (hmid i (by omega) (by omega)).1 (hi_eq.trans hend0)
    · exact (hmid i (by omega) (by omega)).2 (hi_eq.trans hendv)
  refine false_of_repeat_avoiding hv hs hij (by omega) heq fun m _ hmi hmj ↦ ?_
  rw [getElem_walkTrace]; exact hmid m (by omega) (by omega)

private lemma dropLast_nodup_of_avoiding {C : Comb} {v s : MetatileState} (hv : IsCommonNode C v)
    (hs : ReachableFromZero C s) {steps : List TileStep} (hs_end : s = .zero ∨ s = v)
    (hmid : ∀ m, 1 ≤ m → m < steps.length →
      walkState C s (steps.take m) ≠ .zero ∧ walkState C s (steps.take m) ≠ v) :
    (walkTrace C s steps).dropLast.Nodup := by
  by_contra hnd
  rcases exists_lt_getElem_eq_of_not_nodup hnd with ⟨i, j, hi, hj, hij, heq⟩
  rw [List.length_dropLast, length_walkTrace] at hi hj
  rw [List.getElem_dropLast, List.getElem_dropLast] at heq
  have hi0 : i ≠ 0 := by
    intro rfl
    have h0 : (walkTrace C s steps)[0]'(by rw [length_walkTrace]; omega) = s := by
      rw [getElem_walkTrace]; simp
    have hj_eq : walkState C s (steps.take j) = s := by
      rw [← getElem_walkTrace C s steps (by rw [length_walkTrace]; omega), ← heq, h0]
    rcases hs_end with rfl | rfl
    · exact (hmid j (by omega) (by omega)).1 hj_eq
    · exact (hmid j (by omega) (by omega)).2 hj_eq
  refine false_of_repeat_avoiding hv hs hij (by omega) heq fun m _ hmi hmj ↦ ?_
  rw [getElem_walkTrace]; exact hmid m (by omega) (by omega)

private lemma isFirstReturnWalk_drop {C : Comb} {s v : MetatileState} {steps : List TileStep}
    {k : ℕ} (hfr : IsFirstReturnWalk C s steps) (hk_lt : k < steps.length)
    (hk_eq : walkState C s (steps.take k) = v) :
    IsFirstReturnWalk C v (steps.drop k) := by
  have hprops := isFirstReturnWalk_iff_walkState.mp hfr
  rw [isFirstReturnWalk_iff_walkState]
  refine ⟨fun hnil ↦ ?_, ?_, fun m hm1 hm2 ↦ ?_⟩
  · have : (steps.drop k).length = 0 := by simp [hnil]
    simp only [List.length_drop] at this; omega
  · rw [← hk_eq, ← walkState_append, List.take_append_drop, hprops.2.1]
  · have hm_lt : k + m < steps.length := by simp only [List.length_drop] at hm2; omega
    rw [← hk_eq]
    change walkState C (walkState C s (steps.take k)) ((steps.drop k).take m) ≠ .zero
    rw [← walkState_append, ← List.take_add]
    exact hprops.2.2 (k + m) (by omega) hm_lt

theorem isOuterCycle_iff_isFirstReturnWalk {C : Comb} {v : MetatileState} (hv : IsCommonNode C v)
    {w : List TileStep} :
    IsOuterCycle C v w ↔ IsFirstReturnWalk C .zero w ∧ v ∉ walkTrace C .zero w := by
  refine ⟨fun h ↦ ⟨h.isFirstReturnWalk, (isOuterCycle_iff.mp h).2⟩, fun ⟨hfr, hnotv⟩ ↦
      isOuterCycle_iff.mpr ⟨isCycleWalk_iff.mpr ⟨?_, ?_, ?_⟩, hnotv⟩⟩
  · exact (isFirstReturnWalk_iff_walkState.mp hfr).1
  · exact (isFirstReturnWalk_iff_walkState.mp hfr).2.1
  · refine dropLast_nodup_of_avoiding hv (reachableFromZero_zero C) (Or.inl rfl) fun m hm1 hm2 ↦
      ⟨walkState_take_ne_zero_of_isFirstReturnWalk hfr hm1 hm2, fun hmv ↦ hnotv ?_⟩
    exact mem_walkTrace_iff.mpr ⟨m, hm2.le, hmv⟩

private def splitInnerCycles (C : Comb) (v : MetatileState) (hv : IsCommonNode C v)
    (rem : List TileStep) (hrem : IsFirstReturnWalk C v rem) :
    List {c : List TileStep // IsInnerCycle C v c} ×
      {p₂ : List TileStep // p₂ ≠ [] ∧ walkState C v p₂ = .zero ∧ IsSimpleWalk C v p₂} :=
  let hprops := isFirstReturnWalk_iff_walkState.mp hrem
  if hhit : ∃ k : ℕ, k < rem.length ∧ 1 ≤ k ∧ walkState C v (rem.take k) = v then
    let k₂ := Nat.find hhit
    have hk₂_spec : k₂ < rem.length ∧ 1 ≤ k₂ ∧ walkState C v (rem.take k₂) = v := Nat.find_spec hhit
    have hk₂_min : ∀ m < k₂, ¬ (m < rem.length ∧ 1 ≤ m ∧ walkState C v (rem.take m) = v) :=
      fun m hm ↦ Nat.find_min hhit hm
    let c := rem.take k₂
    have hc_len : c.length = k₂ := List.length_take_of_le hk₂_spec.1.le
    have hc_ne : c ≠ [] := fun hnil ↦ by
      have : c.length = 0 := (by simp [hnil])
      omega
    have hmid : ∀ m, 1 ≤ m → m < c.length →
        walkState C v (c.take m) ≠ .zero ∧ walkState C v (c.take m) ≠ v := fun m hm1 hm2 ↦ by
      rw [hc_len] at hm2
      rw [show c.take m = rem.take m by simp only [c, List.take_take, Nat.min_eq_left hm2.le]]
      exact ⟨hprops.2.2 m hm1 (by omega), fun hmv ↦ hk₂_min m hm2 ⟨by omega, hm1, hmv⟩⟩
    have hc_nd := dropLast_nodup_of_avoiding hv hv.reachableFromZero (Or.inr rfl) hmid
    have hc_nz : MetatileState.zero ∉ walkTrace C v c := by
      intro hmem; rcases mem_walkTrace_iff.mp hmem with ⟨m, hm, hm0⟩
      rw [hc_len] at hm
      rw [show c.take m = rem.take m by simp only [c, List.take_take, Nat.min_eq_left hm]] at hm0
      cases m with
      | zero => exact hv.ne_zero (by simpa using hm0)
      | succ m' => exact hprops.2.2 (m' + 1) (by omega) (by omega) hm0
    have hrem' := isFirstReturnWalk_drop hrem hk₂_spec.1 hk₂_spec.2.2
    have hterm : (rem.drop k₂).length < rem.length := by simp; omega
    let res := splitInnerCycles C v hv (rem.drop k₂) hrem'
    (⟨c, isInnerCycle_iff.mpr
      ⟨hv.reachableFromZero, isCycleWalk_iff.mpr ⟨hc_ne, hk₂_spec.2.2, hc_nd⟩, hc_nz⟩⟩ :: res.1,
      res.2)
  else
    have hmid : ∀ m, 1 ≤ m → m < rem.length →
        walkState C v (rem.take m) ≠ .zero ∧ walkState C v (rem.take m) ≠ v := fun m hm1 hm2 ↦
      ⟨hprops.2.2 m hm1 hm2, fun hmv ↦ hhit ⟨m, hm2, hm1, hmv⟩⟩
    have hsimp := isSimpleWalk_of_avoiding hv hv.reachableFromZero (Or.inr rfl)
      (Or.inl hprops.2.1) (by rw [hprops.2.1]; exact hv.ne_zero) hmid
    ([], ⟨rem, hprops.1, hprops.2.1, hsimp⟩)
termination_by rem.length

private lemma splitInnerCycles_spec (C : Comb) (v : MetatileState) (hv : IsCommonNode C v)
    (rem : List TileStep) (hrem : IsFirstReturnWalk C v rem) :
    ((splitInnerCycles C v hv rem hrem).1.map Subtype.val).flatten ++
        (splitInnerCycles C v hv rem hrem).2.1 = rem := by
  induction hlen : rem.length using Nat.strong_induction_on generalizing rem with
  | ind n ih =>
    rw [splitInnerCycles]
    split_ifs with hhit
    · simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      have hspec := Nat.find_spec hhit
      have hsub := ih (rem.drop (Nat.find hhit)).length (by simp; omega)
        (rem.drop (Nat.find hhit)) (isFirstReturnWalk_drop hrem hspec.1 hspec.2.2) rfl
      rw [hsub, List.take_append_drop]
    · simp

private lemma isFirstReturnWalk_flatten_append {C : Comb} {v : MetatileState}
    (_hv0 : v ≠ .zero) (cs : List {c : List TileStep // IsInnerCycle C v c})
    (p₂ : {p₂ : List TileStep // p₂ ≠ [] ∧ walkState C v p₂ = .zero ∧ IsSimpleWalk C v p₂}) :
    IsFirstReturnWalk C v ((cs.map Subtype.val).flatten ++ p₂.1) := by
  rw [isFirstReturnWalk_iff_walkState]
  refine ⟨fun hnil ↦ ?_, ?_, ?_⟩
  · have hlen := congrArg List.length hnil
    simp only [List.length_append, List.length_nil] at hlen
    exact p₂.2.1 (List.eq_nil_of_length_eq_zero (by omega))
  · rw [walkState_append, walkState_flatten_of_isInnerCycle, p₂.2.2.1]
  · induction cs with
    | nil =>
      intro k hk1 hk2 h0
      simp only [List.map_nil, List.flatten_nil, List.nil_append] at hk2 h0
      have hlen : (walkTrace C v p₂.1)[p₂.1.length]'(by rw [length_walkTrace]; omega) = .zero := by
        rw [getElem_walkTrace, List.take_length, p₂.2.2.1]
      have hk : (walkTrace C v p₂.1)[k]'(by rw [length_walkTrace]; omega) = .zero := by
        rw [getElem_walkTrace]; simpa using h0
      have heq : k = p₂.1.length :=
        (List.Nodup.getElem_inj_iff (isSimpleWalk_iff.mp p₂.2.2.2)).mp (hk.trans hlen.symm)
      omega
    | cons c cs ih =>
      intro k hk1 hk2 h0
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hk2 h0
      by_cases hkc : k ≤ c.1.length
      · rw [List.take_append_of_le_length hkc] at h0
        exact c.2.zero_notMem (h0 ▸ mem_walkTrace_iff.mpr ⟨k, hkc, rfl⟩)
      · rw [List.take_append, List.take_of_length_le (by omega), walkState_append,
          c.2.isCycleWalk.walkState_eq] at h0
        have hk2' : k < c.1.length + ((cs.map Subtype.val).flatten ++ p₂.1).length := by
          simpa only [List.length_append] using hk2
        exact ih (k - c.1.length) (by omega) (by omega) h0

private lemma splitInnerCycles_flatten_append (C : Comb) (v : MetatileState) (hv : IsCommonNode C v)
    (cs : List {c : List TileStep // IsInnerCycle C v c})
    (p₂ : {p₂ : List TileStep // p₂ ≠ [] ∧ walkState C v p₂ = .zero ∧ IsSimpleWalk C v p₂}) :
    splitInnerCycles C v hv ((cs.map Subtype.val).flatten ++ p₂.1)
      (isFirstReturnWalk_flatten_append hv.ne_zero cs p₂) = (cs, p₂) := by
  induction cs with
  | nil =>
    rw [splitInnerCycles]
    have hnot : ¬ ∃ k : ℕ, k < p₂.1.length ∧ 1 ≤ k ∧ walkState C v (p₂.1.take k) = v := by
      rintro ⟨k, hk1, hk2, hkv⟩
      have h0 : (walkTrace C v p₂.1)[0]'(by rw [length_walkTrace]; omega) = v := by
        rw [getElem_walkTrace]; simp
      have hk : (walkTrace C v p₂.1)[k]'(by rw [length_walkTrace]; omega) = v := by
        rw [getElem_walkTrace]; simpa using hkv
      have heq : 0 = k :=
        (List.Nodup.getElem_inj_iff (isSimpleWalk_iff.mp p₂.2.2.2)).mp (h0.trans hk.symm)
      omega
    simp only [List.map_nil, List.flatten_nil, List.nil_append, hnot, ↓reduceDIte]
  | cons c cs ih =>
    rw [splitInnerCycles]
    have hp2_pos : 1 ≤ ((cs.map Subtype.val).flatten ++ p₂.1).length := by
      have := List.length_pos_of_ne_nil p₂.2.1; rw [List.length_append]; omega
    have hlen_lt : c.1.length < (c.1 ++ ((cs.map Subtype.val).flatten ++ p₂.1)).length := by
      rw [List.length_append]; omega
    have hhit : ∃ k : ℕ, k < (c.1 ++ ((cs.map Subtype.val).flatten ++ p₂.1)).length ∧
        1 ≤ k ∧ walkState C v ((c.1 ++ ((cs.map Subtype.val).flatten ++ p₂.1)).take k) = v :=
      ⟨c.1.length, hlen_lt, List.length_pos_of_ne_nil c.2.isCycleWalk.ne_nil, by
        rw [List.take_left, c.2.isCycleWalk.walkState_eq]⟩
    have hfind : Nat.find hhit = c.1.length := by
      rw [Nat.find_eq_iff]
      refine ⟨⟨hlen_lt, List.length_pos_of_ne_nil c.2.isCycleWalk.ne_nil,
        by rw [List.take_left, c.2.isCycleWalk.walkState_eq]⟩, fun m hm ⟨_, hm1, hmv⟩ ↦ ?_⟩
      rw [List.take_append_of_le_length hm.le] at hmv
      have h0 : (walkTrace C v c.1).dropLast[0]'(by
          simp only [List.length_dropLast, length_walkTrace, Nat.add_sub_cancel]
          exact List.length_pos_of_ne_nil c.2.isCycleWalk.ne_nil) = v := by
        rw [List.getElem_dropLast, getElem_walkTrace]; simp
      have hm' : (walkTrace C v c.1).dropLast[m]'(by
          simp only [List.length_dropLast, length_walkTrace, Nat.add_sub_cancel]; omega) = v := by
        rw [List.getElem_dropLast, getElem_walkTrace]; exact hmv
      have heq : 0 = m := (List.Nodup.getElem_inj_iff c.2.isCycleWalk.dropLast_nodup).mp
        (h0.trans hm'.symm)
      omega
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, hhit, ↓reduceDIte]
    have htake_c : (c.1 ++ ((cs.map Subtype.val).flatten ++ p₂.1)).take (Nat.find hhit) = c.1 := by
      rw [hfind, List.take_left]
    have hdrop_c : (c.1 ++ ((cs.map Subtype.val).flatten ++ p₂.1)).drop (Nat.find hhit) =
        (cs.map Subtype.val).flatten ++ p₂.1 := by rw [hfind, List.drop_left]
    have hrec_eq : splitInnerCycles C v hv
        ((c.1 ++ ((cs.map Subtype.val).flatten ++ p₂.1)).drop (Nat.find hhit))
        (by rw [hdrop_c]; exact isFirstReturnWalk_flatten_append hv.ne_zero cs p₂) = (cs, p₂) := by
      simp only [hdrop_c]; exact ih
    rw [Prod.mk.injEq, List.cons.injEq]
    exact ⟨⟨Subtype.ext htake_c, congrArg Prod.fst hrec_eq⟩, congrArg Prod.snd hrec_eq⟩

private def decomposeCommonNode (C : Comb) (v : MetatileState) (hv : IsCommonNode C v)
    (w : MetatileWalk C) :
    ({w₀ : List TileStep // IsOuterCycle C v w₀}) ⊕
      ({p : List TileStep × List TileStep // IsCommonCircuit C v p} ×
        List {c : List TileStep // IsInnerCycle C v c}) :=
  if hmem : v ∈ walkTrace C .zero w.1 then
    have hex : ∃ k : ℕ, k ≤ w.1.length ∧ walkState C .zero (w.1.take k) = v :=
      mem_walkTrace_iff.mp hmem
    let k₁ := Nat.find hex
    have hk₁_spec : k₁ ≤ w.1.length ∧ walkState C .zero (w.1.take k₁) = v := Nat.find_spec hex
    have hk₁_min : ∀ m < k₁, ¬ (m ≤ w.1.length ∧ walkState C .zero (w.1.take m) = v) :=
      fun m hm ↦ Nat.find_min hex hm
    have hfr := isFirstReturnWalk_iff_walkState.mp w.2
    have hk₁_pos : 1 ≤ k₁ := by
      by_contra h0
      have hv0 : .zero = v := by simpa [show k₁ = 0 by omega] using hk₁_spec.2
      exact hv.ne_zero hv0.symm
    have hk₁_lt : k₁ < w.1.length := by
      by_contra hge
      have hv0 : .zero = v := by
        simpa [show k₁ = w.1.length by omega, hfr.2.1] using hk₁_spec.2
      exact hv.ne_zero hv0.symm
    let p₁ := w.1.take k₁
    have hp₁_len : p₁.length = k₁ := List.length_take_of_le hk₁_lt.le
    have hp₁_ne : p₁ ≠ [] := fun hnil ↦ by
      have : p₁.length = 0 := (by simp [hnil])
      omega
    have hmid : ∀ m, 1 ≤ m → m < p₁.length →
        walkState C .zero (p₁.take m) ≠ .zero ∧ walkState C .zero (p₁.take m) ≠ v :=
      fun m hm1 hm2 ↦ by
        rw [hp₁_len] at hm2
        rw [show p₁.take m = w.1.take m by simp only [p₁, List.take_take, Nat.min_eq_left hm2.le]]
        exact ⟨hfr.2.2 m hm1 (by omega), fun hmv ↦ hk₁_min m hm2 ⟨by omega, hmv⟩⟩
    have hp₁_simple := isSimpleWalk_of_avoiding hv (reachableFromZero_zero C) (Or.inl rfl)
      (Or.inr hk₁_spec.2) (by rw [hk₁_spec.2]; exact hv.ne_zero.symm) hmid
    have hrem := isFirstReturnWalk_drop w.2 hk₁_lt hk₁_spec.2
    let res := splitInnerCycles C v hv (w.1.drop k₁) hrem
    Sum.inr (⟨(p₁, res.2.1), isCommonCircuit_iff.mpr ⟨hp₁_ne, hk₁_spec.2, hp₁_simple,
      res.2.2.1, res.2.2.2.1, res.2.2.2.2⟩⟩, res.1)
  else
    Sum.inl ⟨w.1, (isOuterCycle_iff_isFirstReturnWalk hv).mpr ⟨w.2, hmem⟩⟩

private lemma isFirstReturnWalk_commonCircuit_flatten {C : Comb} {v : MetatileState}
    (p : {p : List TileStep × List TileStep // IsCommonCircuit C v p})
    (cs : List {c : List TileStep // IsInnerCycle C v c}) :
    IsFirstReturnWalk C .zero (p.1.1 ++ (cs.map Subtype.val).flatten ++ p.1.2) := by
  rcases p with ⟨⟨p₁, p₂⟩, hp⟩
  rw [isCommonCircuit_iff] at hp
  rcases hp with ⟨hp₁, hp₁_end, hp₁_s, hp₂, hp₂_end, hp₂_s⟩
  dsimp only at hp₁ hp₁_end hp₁_s hp₂ hp₂_end hp₂_s ⊢
  have hv0 : v ≠ .zero := by
    intro hv; rw [hv] at hp₁_end
    have h0 : (walkTrace C .zero p₁)[0]'(by rw [length_walkTrace]; omega) = .zero := by
      rw [getElem_walkTrace]; simp
    have hlen : (walkTrace C .zero p₁)[p₁.length]'(by rw [length_walkTrace]; omega) = .zero := by
      rw [getElem_walkTrace, List.take_length, hp₁_end]
    have heq : 0 = p₁.length :=
      (List.Nodup.getElem_inj_iff (isSimpleWalk_iff.mp hp₁_s)).mp (h0.trans hlen.symm)
    exact (List.length_pos_of_ne_nil hp₁).ne heq
  rw [isFirstReturnWalk_iff_walkState]
  refine ⟨fun hnil ↦ ?_, ?_, fun k hk1 hk2 h0 ↦ ?_⟩
  · have hlen := congrArg List.length hnil
    simp only [List.length_append, List.length_nil] at hlen
    exact hp₁ (List.eq_nil_of_length_eq_zero (by omega))
  · rw [walkState_append, walkState_append, hp₁_end, walkState_flatten_of_isInnerCycle, hp₂_end]
  · by_cases hkp : k ≤ p₁.length
    · rw [List.append_assoc, List.take_append_of_le_length hkp] at h0
      by_cases hkeq : k = p₁.length
      · subst hkeq; rw [List.take_length, hp₁_end] at h0; exact hv0 h0
      · have h0' : (walkTrace C .zero p₁)[0]'(by rw [length_walkTrace]; omega) = .zero := by
          rw [getElem_walkTrace]; simp
        have hk' : (walkTrace C .zero p₁)[k]'(by rw [length_walkTrace]; omega) = .zero := by
          rw [getElem_walkTrace]; exact h0
        have heq : 0 = k :=
          (List.Nodup.getElem_inj_iff (isSimpleWalk_iff.mp hp₁_s)).mp (h0'.trans hk'.symm)
        omega
    · rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega), walkState_append,
        hp₁_end] at h0
      have hk2' : k - p₁.length < ((cs.map Subtype.val).flatten ++ p₂).length := by
        rw [List.length_append, List.length_append] at hk2
        rw [List.length_append]; omega
      exact walkState_take_ne_zero_of_isFirstReturnWalk
        (isFirstReturnWalk_flatten_append hv0 cs ⟨p₂, hp₂, hp₂_end, hp₂_s⟩)
        (by omega) hk2' h0

private def recomposeCommonNode (C : Comb) (v : MetatileState) :
    ({w₀ : List TileStep // IsOuterCycle C v w₀}) ⊕
      ({p : List TileStep × List TileStep // IsCommonCircuit C v p} ×
        List {c : List TileStep // IsInnerCycle C v c}) → MetatileWalk C
  | Sum.inl w₀ => ⟨w₀.1, w₀.2.isFirstReturnWalk⟩
  | Sum.inr (p, cs) =>
    ⟨p.1.1 ++ (cs.map Subtype.val).flatten ++ p.1.2,
      isFirstReturnWalk_commonCircuit_flatten p cs⟩

/-- First-return walk decomposition bijection at a common node `v`: every first-return walk from
`.zero` in the metatile digraph of `C` is either an outer cycle avoiding `v`, or uniquely a
common circuit `(p₁, p₂)` through `v` interleaved with an arbitrary finite sequence of inner cycles
at `v`. -/
def firstReturnWalkEquivCommonNode (C : Comb) (v : MetatileState) (hv : IsCommonNode C v) :
    MetatileWalk C ≃
      ({w : List TileStep // IsOuterCycle C v w}) ⊕
        ({p : List TileStep × List TileStep // IsCommonCircuit C v p} ×
          List {c : List TileStep // IsInnerCycle C v c}) where
  toFun := decomposeCommonNode C v hv
  invFun := recomposeCommonNode C v
  left_inv w := by
    dsimp only [decomposeCommonNode]
    split_ifs with hmem
    · dsimp only [recomposeCommonNode]
      apply Subtype.ext
      dsimp only
      rw [List.append_assoc, splitInnerCycles_spec, List.take_append_drop]
    · rfl
  right_inv x := by
    rcases x with w₀ | ⟨⟨⟨p₁, p₂⟩, hp⟩, cs⟩
    · dsimp only [decomposeCommonNode, recomposeCommonNode]
      simp only [(isOuterCycle_iff.mp w₀.2).2, ↓reduceDIte]
    · rw [isCommonCircuit_iff] at hp
      rcases hp with ⟨hp₁, hp₁_end, hp₁_s, hp₂, hp₂_end, hp₂_s⟩
      dsimp only [recomposeCommonNode, decomposeCommonNode]
      have hmem : v ∈ walkTrace C .zero (p₁ ++ (cs.map Subtype.val).flatten ++ p₂) :=
        mem_walkTrace_iff.mpr ⟨p₁.length, by rw [List.length_append, List.length_append]; omega,
          by rw [List.append_assoc, List.take_left, hp₁_end]⟩
      simp only [hmem, ↓reduceDIte]
      have hex : ∃ k : ℕ, k ≤ (p₁ ++ (cs.map Subtype.val).flatten ++ p₂).length ∧
          walkState C .zero ((p₁ ++ (cs.map Subtype.val).flatten ++ p₂).take k) = v :=
        mem_walkTrace_iff.mp hmem
      have hfind : Nat.find hex = p₁.length := by
        rw [Nat.find_eq_iff]
        refine ⟨⟨by rw [List.length_append, List.length_append]; omega,
          by rw [List.append_assoc, List.take_left, hp₁_end]⟩, fun m hm' ⟨_, hmv⟩ ↦ ?_⟩
        rw [List.append_assoc, List.take_append_of_le_length hm'.le] at hmv
        have hlen : (walkTrace C .zero p₁)[p₁.length]'(by rw [length_walkTrace]; omega) = v := by
          rw [getElem_walkTrace, List.take_length, hp₁_end]
        have hm'' : (walkTrace C .zero p₁)[m]'(by rw [length_walkTrace]; omega) = v := by
          rw [getElem_walkTrace]; exact hmv
        have heq : m = p₁.length :=
          (List.Nodup.getElem_inj_iff (isSimpleWalk_iff.mp hp₁_s)).mp (hm''.trans hlen.symm)
        omega
      have htake : (p₁ ++ (cs.map Subtype.val).flatten ++ p₂).take (Nat.find hex) = p₁ := by
        rw [hfind, List.append_assoc, List.take_left]
      have hdrop : (p₁ ++ (cs.map Subtype.val).flatten ++ p₂).drop (Nat.find hex) =
          (cs.map Subtype.val).flatten ++ p₂ := by
        rw [hfind, List.append_assoc, List.drop_left]
      let p₂sub : {q : List TileStep // q ≠ [] ∧ walkState C v q = .zero ∧ IsSimpleWalk C v q} :=
        ⟨p₂, hp₂, hp₂_end, hp₂_s⟩
      have hsplit : splitInnerCycles C v hv
          ((p₁ ++ (cs.map Subtype.val).flatten ++ p₂).drop (Nat.find hex))
          (by rw [hdrop]; exact isFirstReturnWalk_flatten_append hv.ne_zero cs p₂sub) =
          (cs, p₂sub) := by
        simp only [hdrop]; exact splitInnerCycles_flatten_append C v hv cs p₂sub
      congr 1; ext1
      · apply Subtype.ext; ext1
        · exact htake
        · exact congrArg (fun z ↦ z.2.1) hsplit
      · exact congrArg Prod.fst hsplit

@[simp] theorem firstReturnWalkEquivCommonNode_symm_inl_val (C : Comb) (v : MetatileState)
    (hv : IsCommonNode C v) (w₀ : {w : List TileStep // IsOuterCycle C v w}) :
    ((firstReturnWalkEquivCommonNode C v hv).symm (Sum.inl w₀)).1 = w₀.1 := by
  dsimp [firstReturnWalkEquivCommonNode, recomposeCommonNode]

@[simp] theorem firstReturnWalkEquivCommonNode_symm_inr_val (C : Comb) (v : MetatileState)
    (hv : IsCommonNode C v) (p : {p : List TileStep × List TileStep // IsCommonCircuit C v p})
    (cs : List {c : List TileStep // IsInnerCycle C v c}) :
    ((firstReturnWalkEquivCommonNode C v hv).symm (Sum.inr (p, cs))).1 =
      p.1.1 ++ (cs.map Subtype.val).flatten ++ p.1.2 := by
  dsimp [firstReturnWalkEquivCommonNode, recomposeCommonNode]

theorem walkLength_firstReturnWalkEquivCommonNode_symm_inl (C : Comb) (v : MetatileState)
    (hv : IsCommonNode C v) (w₀ : {w : List TileStep // IsOuterCycle C v w}) :
    walkLength C ((firstReturnWalkEquivCommonNode C v hv).symm (Sum.inl w₀)).1 =
      walkLength C w₀.1 := by
  rw [firstReturnWalkEquivCommonNode_symm_inl_val]

theorem walkCombs_firstReturnWalkEquivCommonNode_symm_inl (C : Comb) (v : MetatileState)
    (hv : IsCommonNode C v) (w₀ : {w : List TileStep // IsOuterCycle C v w}) :
    walkCombs ((firstReturnWalkEquivCommonNode C v hv).symm (Sum.inl w₀)).1 =
      walkCombs w₀.1 := by
  rw [firstReturnWalkEquivCommonNode_symm_inl_val]

theorem walkLength_firstReturnWalkEquivCommonNode_symm_inr (C : Comb) (v : MetatileState)
    (hv : IsCommonNode C v) (p : {p : List TileStep × List TileStep // IsCommonCircuit C v p})
    (cs : List {c : List TileStep // IsInnerCycle C v c}) :
    walkLength C ((firstReturnWalkEquivCommonNode C v hv).symm (Sum.inr (p, cs))).1 =
      walkLength C (p.1.1 ++ p.1.2) + (cs.map (fun c ↦ walkLengthFrom C v c.1)).sum := by
  rw [firstReturnWalkEquivCommonNode_symm_inr_val, walkLength_commonCircuit_flatten]

theorem walkCombs_firstReturnWalkEquivCommonNode_symm_inr (C : Comb) (v : MetatileState)
    (hv : IsCommonNode C v) (p : {p : List TileStep × List TileStep // IsCommonCircuit C v p})
    (cs : List {c : List TileStep // IsInnerCycle C v c}) :
    walkCombs ((firstReturnWalkEquivCommonNode C v hv).symm (Sum.inr (p, cs))).1 =
      walkCombs (p.1.1 ++ p.1.2) + (cs.map (fun c ↦ walkCombs c.1)).sum := by
  rw [firstReturnWalkEquivCommonNode_symm_inr_val, walkCombs_commonCircuit_flatten]

theorem walkLength_eq_of_firstReturnWalkEquivCommonNode_eq_inl {C : Comb} {v : MetatileState}
    {hv : IsCommonNode C v} {w : MetatileWalk C}
    {w₀ : {w : List TileStep // IsOuterCycle C v w}}
    (h : firstReturnWalkEquivCommonNode C v hv w = Sum.inl w₀) :
    walkLength C w.1 = walkLength C w₀.1 := by
  have hw : w = (firstReturnWalkEquivCommonNode C v hv).symm (Sum.inl w₀) :=
    (Equiv.eq_symm_apply _).mpr h
  rw [hw, walkLength_firstReturnWalkEquivCommonNode_symm_inl]

theorem walkCombs_eq_of_firstReturnWalkEquivCommonNode_eq_inl {C : Comb} {v : MetatileState}
    {hv : IsCommonNode C v} {w : MetatileWalk C}
    {w₀ : {w : List TileStep // IsOuterCycle C v w}}
    (h : firstReturnWalkEquivCommonNode C v hv w = Sum.inl w₀) :
    walkCombs w.1 = walkCombs w₀.1 := by
  have hw : w = (firstReturnWalkEquivCommonNode C v hv).symm (Sum.inl w₀) :=
    (Equiv.eq_symm_apply _).mpr h
  rw [hw, walkCombs_firstReturnWalkEquivCommonNode_symm_inl]

theorem walkLength_eq_of_firstReturnWalkEquivCommonNode_eq_inr {C : Comb} {v : MetatileState}
    {hv : IsCommonNode C v} {w : MetatileWalk C}
    {p : {p : List TileStep × List TileStep // IsCommonCircuit C v p}}
    {cs : List {c : List TileStep // IsInnerCycle C v c}}
    (h : firstReturnWalkEquivCommonNode C v hv w = Sum.inr (p, cs)) :
    walkLength C w.1 =
      walkLength C (p.1.1 ++ p.1.2) + (cs.map (fun c ↦ walkLengthFrom C v c.1)).sum := by
  have hw : w = (firstReturnWalkEquivCommonNode C v hv).symm (Sum.inr (p, cs)) :=
    (Equiv.eq_symm_apply _).mpr h
  rw [hw, walkLength_firstReturnWalkEquivCommonNode_symm_inr]

theorem walkCombs_eq_of_firstReturnWalkEquivCommonNode_eq_inr {C : Comb} {v : MetatileState}
    {hv : IsCommonNode C v} {w : MetatileWalk C}
    {p : {p : List TileStep × List TileStep // IsCommonCircuit C v p}}
    {cs : List {c : List TileStep // IsInnerCycle C v c}}
    (h : firstReturnWalkEquivCommonNode C v hv w = Sum.inr (p, cs)) :
    walkCombs w.1 = walkCombs (p.1.1 ++ p.1.2) + (cs.map (fun c ↦ walkCombs c.1)).sum := by
  have hw : w = (firstReturnWalkEquivCommonNode C v hv).symm (Sum.inr (p, cs)) :=
    (Equiv.eq_symm_apply _).mpr h
  rw [hw, walkCombs_firstReturnWalkEquivCommonNode_symm_inr]

end WalkDecomposition

/-! ### Sufficient Criteria for Common Nodes -/

section CommonNodeCriteria

/-- Sufficient invariant criterion for `IsCommonNode C v`: any closed predicate `R` containing
`.zero` and preserved by `nextState C` captures all reachable states, so it suffices to check
inner cycles starting at states satisfying `R`. -/
theorem isCommonNode_of_invariant {C : Comb} {v : MetatileState} (R : MetatileState → Prop)
    (hR0 : R .zero) (hRstep : ∀ s a, R s → R (nextState C s a)) (hv0 : v ≠ .zero)
    (hv_reach : ReachableFromZero C v)
    (hcyc : ∀ u : MetatileState, R u → ∀ steps : List TileStep, IsCycleWalk C u steps →
      MetatileState.zero ∉ walkTrace C u steps → v ∈ walkTrace C u steps) :
    IsCommonNode C v :=
  isCommonNode_iff.mpr ⟨hv0, hv_reach, fun u hu steps hwalk hnz ↦
    hcyc u (reachableFromZero_imp_of_closed R hR0 hRstep hu) steps hwalk hnz⟩

/-- Finite-set invariant criterion for `IsCommonNode C v`. -/
theorem isCommonNode_of_reachable_zero_or_node {C : Comb} {v : MetatileState}
    (S : Finset MetatileState) (hS0 : .zero ∈ S) (hv_reach : ReachableFromZero C v)
    (hv0 : v ≠ .zero) (hclosed : ∀ s ∈ S, ∀ a : TileStep, nextState C s a ∈ S)
    (hcyc : ∀ u ∈ S, ∀ steps : List TileStep, IsCycleWalk C u steps →
      MetatileState.zero ∉ walkTrace C u steps → v ∈ walkTrace C u steps) :
    IsCommonNode C v :=
  isCommonNode_of_invariant (fun s ↦ s ∈ S) hS0 (fun s a hs ↦ hclosed s hs a) hv0 hv_reach hcyc

private lemma measure_lt_of_walk_avoiding {C : Comb} {v : MetatileState} (R : MetatileState → Prop)
    (hRstep : ∀ s a, R s → R (nextState C s a)) (μ : MetatileState → ℕ)
    (hdec : ∀ s, R s → s ≠ .zero → s ≠ v → ∀ a : TileStep,
      nextState C s a = .zero ∨ nextState C s a = v ∨ μ (nextState C s a) < μ s) :
    ∀ (steps : List TileStep) (u : MetatileState),
      R u → steps ≠ [] → MetatileState.zero ∉ walkTrace C u steps → v ∉ walkTrace C u steps →
        μ (walkState C u steps) < μ u := by
  intro steps
  induction steps with
  | nil => intro _ _ hne _ _; exact (hne rfl).elim
  | cons a rest ih =>
    intro u hRu _ hnz hnv
    rw [walkTrace_cons, List.mem_cons, not_or] at hnz hnv
    have hu0 : u ≠ .zero := fun h ↦ hnz.1 h.symm
    have huv : u ≠ v := fun h ↦ hnv.1 h.symm
    have hstep_lt : μ (nextState C u a) < μ u := by
      rcases hdec u hRu hu0 huv a with h0 | hv' | hlt
      · exact (hnz.2 (by rw [h0]; cases rest <;> simp)).elim
      · exact (hnv.2 (by rw [hv']; cases rest <;> simp)).elim
      · exact hlt
    cases rest with
    | nil => simpa [walkState_cons, walkState_nil] using hstep_lt
    | cons b rest' =>
      have hih := ih (nextState C u a) (hRstep u a hRu) (List.cons_ne_nil _ _) hnz.2 hnv.2
      rw [walkState_cons]; exact lt_trans hih hstep_lt

/-- Well-founded measure criterion for `IsCommonNode C v`: if `R` is closed under `nextState C`
from `.zero`, and from every `s ≠ .zero, v` satisfying `R s` each arc either lands in `{.zero, v}`
or strictly decreases `μ : MetatileState → ℕ`, then `v` is a common node. -/
theorem isCommonNode_of_measure {C : Comb} {v : MetatileState} (R : MetatileState → Prop)
    (hR0 : R .zero) (hRstep : ∀ s a, R s → R (nextState C s a)) (hv0 : v ≠ .zero)
    (hv_reach : ReachableFromZero C v) (μ : MetatileState → ℕ)
    (hdec : ∀ s, R s → s ≠ .zero → s ≠ v → ∀ a : TileStep,
      nextState C s a = .zero ∨ nextState C s a = v ∨ μ (nextState C s a) < μ s) :
    IsCommonNode C v := by
  refine isCommonNode_of_invariant R hR0 hRstep hv0 hv_reach fun u hRu steps hcyc hnz ↦ ?_
  by_contra hnv
  have hlt := measure_lt_of_walk_avoiding R hRstep μ hdec steps u hRu hcyc.ne_nil hnz hnv
  rw [hcyc.walkState_eq] at hlt; exact (lt_irrefl _) hlt

/-- Finite-set specialization of `isCommonNode_of_measure`. -/
theorem isCommonNode_of_finset_measure {C : Comb} {v : MetatileState} (S : Finset MetatileState)
    (hS0 : .zero ∈ S) (hv_reach : ReachableFromZero C v) (hv0 : v ≠ .zero)
    (hclosed : ∀ s ∈ S, ∀ a : TileStep, nextState C s a ∈ S) (μ : MetatileState → ℕ)
    (hdec : ∀ s ∈ S, s ≠ .zero → s ≠ v → ∀ a : TileStep,
      nextState C s a = .zero ∨ nextState C s a = v ∨ μ (nextState C s a) < μ s) :
    IsCommonNode C v :=
  isCommonNode_of_measure (fun s ↦ s ∈ S) hS0 (fun s a hs ↦ hclosed s hs a) hv0 hv_reach μ hdec

end CommonNodeCriteria

end Papers.arxiv_2210_08167
