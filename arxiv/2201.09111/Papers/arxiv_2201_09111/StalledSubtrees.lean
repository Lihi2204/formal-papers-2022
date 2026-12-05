module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sviatlana Kniahnitskaya, Michele Ortiz,
   Olivia Ramirez, Katharine Shultis, Hays Whitlatch, "Counting Power Domination Sets in
   Complete m-ary Trees", arXiv:2201.09111, https://arxiv.org/abs/2201.09111. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09111.Bracket

/-!
# Root Neighborhoods, Stalled Subtrees, and Upward Power-Domination Assembly

Shared subtree stalled-set exclusions and upward power-domination closure lemmas on
`extCompleteMaryTree m (h + 1)` and `completeMaryTree m (h + 1)`, supporting the inductive
recurrences and the main counting theorem.

## Main declarations

- **Root child accessor & neighborhoods**: `Papers.arxiv_2201_09111.completeMaryRootChild`,
  `Papers.arxiv_2201_09111.closedNeighborSet_completeMaryRoot_succ`,
  `Papers.arxiv_2201_09111.closedNeighborSet_extCompleteMaryRoot_succ`.
- **Stalled-set & closure decomposition**:
  `Papers.arxiv_2201_09111.notMem_powerDomClosure_none_of_isTypeII`,
  `Papers.arxiv_2201_09111.IsTypeII.notMem_root`,
  `Papers.arxiv_2201_09111.powerDomClosure_extSucc_eq_biUnion`,
  `Papers.arxiv_2201_09111.powerDomClosure_completeSucc_eq_biUnion`,
  `Papers.arxiv_2201_09111.not_isPowerDominatingSet_extSucc_of_two_root_unobserved`,
  `Papers.arxiv_2201_09111.not_isPowerDominatingSet_completeSucc_of_two_root_unobserved`.
- **Upward closure assembly on extended and complete trees**:
  `Papers.arxiv_2201_09111.isPowerDominatingSet_extSucc_of_closed`,
  `Papers.arxiv_2201_09111.isPowerDominatingSet_completeSucc_of_closed`,
  `Papers.arxiv_2201_09111.isPowerDominatingSet_extSucc_of_root_mem`,
  `Papers.arxiv_2201_09111.isPowerDominatingSet_completeSucc_of_root_mem`,
  `Papers.arxiv_2201_09111.isPowerDominatingSet_extSucc_of_root_notMem_of_exists_typeI`,
  `Papers.arxiv_2201_09111.isPowerDominatingSet_completeSucc_of_root_notMem_of_exists_typeI`,
  `Papers.arxiv_2201_09111.isPowerDominatingSet_completeSucc_of_unique_unobserved`,
  `Papers.arxiv_2201_09111.not_isPowerDominatingSet_completeSucc_of_forall_isTypeII`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.09111`, Section 2,
lines 273–464): subtree stalled-set and forcing-extension arguments used in Lemma 3, Lemma 4,
and Theorem 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_09111

open SimpleGraph

/-! ### 1. Root Child Accessor and Closed Neighborhoods -/

section RootNeighborhoods

/-- The `i`-th child of the root of `CompleteMaryVert m h` when `1 ≤ h`. -/
def completeMaryRootChild (m : ℕ) : ∀ {h : ℕ}, 1 ≤ h → Fin m → CompleteMaryVert m h
  | 0, hh, _ => absurd hh (Nat.not_succ_le_zero 0)
  | h + 1, _, i => completeMaryChild i (completeMaryRoot m h)

/-- At successor height `h + 1`, `completeMaryRootChild` evaluates to
`completeMaryChild i (completeMaryRoot m h)`. -/
@[simp]
theorem completeMaryRootChild_succ (m h : ℕ) (hh : 1 ≤ h + 1) (i : Fin m) :
    completeMaryRootChild m hh i = completeMaryChild i (completeMaryRoot m h) := rfl

/-- `completeMaryRootChild m hh` is injective on `Fin m`. -/
theorem completeMaryRootChild_injective (m : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    Function.Injective (completeMaryRootChild m hh) := by
  cases h with
  | zero => exact absurd hh (Nat.not_succ_le_zero 0)
  | succ h =>
    intro i j hij
    exact (completeMaryChild_inj.mp hij).1

/-- Equality characterization for `completeMaryRootChild`. -/
@[simp]
theorem completeMaryRootChild_inj (m : ℕ) {h : ℕ} (hh : 1 ≤ h) {i j : Fin m} :
    completeMaryRootChild m hh i = completeMaryRootChild m hh j ↔ i = j :=
  (completeMaryRootChild_injective m hh).eq_iff

/-- Every root child differs from the root. -/
@[simp]
theorem completeMaryRootChild_ne_root (m : ℕ) {h : ℕ} (hh : 1 ≤ h) (i : Fin m) :
    completeMaryRootChild m hh i ≠ completeMaryRoot m h := by
  cases h with
  | zero => exact absurd hh (Nat.not_succ_le_zero 0)
  | succ h => exact completeMaryChild_ne_root i (completeMaryRoot m h)

/-- The closed neighborhood of the root in `completeMaryTree m (h + 1)`. -/
theorem closedNeighborSet_completeMaryRoot_succ (m h : ℕ) :
    (completeMaryTree m (h + 1)).closedNeighborSet (completeMaryRoot m (h + 1)) =
      insert (completeMaryRoot m (h + 1))
        (Set.range fun i : Fin m ↦ completeMaryChild i (completeMaryRoot m h)) := by
  rw [closedNeighborSet_def, neighborSet_completeMaryRoot_succ]

/-- Membership characterization for the closed neighborhood of the root in
`completeMaryTree m (h + 1)`. -/
theorem mem_closedNeighborSet_completeMaryRoot_succ (m h : ℕ) (v : CompleteMaryVert m (h + 1)) :
    v ∈ (completeMaryTree m (h + 1)).closedNeighborSet (completeMaryRoot m (h + 1)) ↔
      v = completeMaryRoot m (h + 1) ∨
        ∃ i : Fin m, v = completeMaryChild i (completeMaryRoot m h) := by
  rw [closedNeighborSet_completeMaryRoot_succ, Set.mem_insert_iff, Set.mem_range, eq_comm]
  refine or_congr_right ?_
  simp [eq_comm]

/-- The closed neighborhood of the root `some (completeMaryRoot m (h + 1))` in
`extCompleteMaryTree m (h + 1)`. -/
theorem closedNeighborSet_extCompleteMaryRoot_succ (m h : ℕ) :
    (extCompleteMaryTree m (h + 1)).closedNeighborSet (some (completeMaryRoot m (h + 1))) =
      insert none (insert (some (completeMaryRoot m (h + 1)))
        (Set.range fun i : Fin m ↦ some (completeMaryChild i (completeMaryRoot m h)))) := by
  ext x
  rw [mem_closedNeighborSet, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_range]
  cases x with
  | none =>
    simp [extCompleteMaryTree_adj_some_none]
  | some v =>
    simp only [extCompleteMaryTree_adj_some_some, Option.some.injEq, reduceCtorEq, false_or]
    rw [← mem_closedNeighborSet, mem_closedNeighborSet_completeMaryRoot_succ]
    simp [eq_comm]

/-- Membership characterization for the closed neighborhood of the root in
`extCompleteMaryTree m (h + 1)`. -/
theorem mem_closedNeighborSet_extCompleteMaryRoot_succ (m h : ℕ)
    (x : Option (CompleteMaryVert m (h + 1))) :
    x ∈ (extCompleteMaryTree m (h + 1)).closedNeighborSet (some (completeMaryRoot m (h + 1))) ↔
      x = none ∨ x = some (completeMaryRoot m (h + 1)) ∨
        ∃ i : Fin m, x = some (completeMaryChild i (completeMaryRoot m h)) := by
  rw [closedNeighborSet_extCompleteMaryRoot_succ, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_range]
  refine or_congr_right (or_congr_right ?_)
  simp [eq_comm]

end RootNeighborhoods

/-! ### 2. Unified Subtree Stalled-Set and Closure Machinery -/

section SubtreeStalledSets

/-- If `S` is Type II at height `h`, then the stem `none` is not observed by `S`. -/
theorem notMem_powerDomClosure_none_of_isTypeII {m h : ℕ}
    {S : Set (Option (CompleteMaryVert m h))} (hS : IsTypeII m h S) :
    none ∉ (extCompleteMaryTree m h).powerDomClosure S := by
  intro hnone
  obtain ⟨k, hk⟩ := ((extCompleteMaryTree m h).mem_powerDomClosure S none).mp hnone
  have hrk : some (completeMaryRoot m h) ∈ (extCompleteMaryTree m h).powerDomStep S k :=
    mem_powerDomStep_of_adj_of_mem (extCompleteMaryTree m h)
      (extCompleteMaryTree_stem_adj_unique m h) hk
      ((extCompleteMaryTree_adj_none_some m h _).mpr rfl)
  have hr : some (completeMaryRoot m h) ∈ (extCompleteMaryTree m h).powerDomClosure S :=
    (extCompleteMaryTree m h).powerDomStep_subset_powerDomClosure S k hrk
  have hsub : (extCompleteMaryTree m h).setClosedNeighborSet (insert none S) ⊆
      (extCompleteMaryTree m h).powerDomClosure S := by
    intro x hx
    rcases ((extCompleteMaryTree m h).mem_setClosedNeighborSet _ _).mp hx with
      (rfl | hxS) | ⟨v, (rfl | hvS), hadj⟩
    · exact hnone
    · exact (extCompleteMaryTree m h).subset_powerDomClosure S hxS
    · rw [(extCompleteMaryTree_stem_unique_adj m h x).mp hadj]
      exact hr
    · exact (extCompleteMaryTree m h).setClosedNeighborSet_subset_powerDomClosure S
        (((extCompleteMaryTree m h).mem_setClosedNeighborSet S x).mpr (Or.inr ⟨v, hvS, hadj⟩))
  have hcl : (extCompleteMaryTree m h).powerDomClosure (insert none S) ⊆
      (extCompleteMaryTree m h).powerDomClosure S :=
    powerDomClosure_subset_of_zeroForcingStep_eq hsub
      ((extCompleteMaryTree m h).zeroForcingStep_powerDomClosure S)
  exact hS.not_isPowerDominatingSet (Set.eq_univ_of_univ_subset
    (((isPowerDominatingSet_iff _ _).mp hS.isPowerDominatingSet_insert) ▸ hcl))

/-- Every Type II set at height `h` avoids the root `some (completeMaryRoot m h)`. -/
theorem IsTypeII.notMem_root {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeII m h S) : some (completeMaryRoot m h) ∉ S := by
  intro hr
  have hins : insert (some (completeMaryRoot m h)) S = S := Set.insert_eq_of_mem hr
  have hcl : (extCompleteMaryTree m h).powerDomClosure (insert none S) =
      (extCompleteMaryTree m h).powerDomClosure S := by
    simpa [hins] using powerDomClosure_insert_none_insert_root m h S
  exact hS.not_isPowerDominatingSet (by
    simpa [SimpleGraph.isPowerDominatingSet_iff, hcl] using hS.isPowerDominatingSet_insert)

private lemma eq_extMarySubtreeEmbed_some_of_ne {m h : ℕ}
    {x : Option (CompleteMaryVert m (h + 1))} (hnone : x ≠ none)
    (hroot : x ≠ some (completeMaryRoot m (h + 1))) :
    ∃ i : Fin m, ∃ v : CompleteMaryVert m h, extMarySubtreeEmbed m h i (some v) = x := by
  cases x with
  | none => exact absurd rfl hnone
  | some w =>
    cases w with
    | none => exact absurd rfl hroot
    | some q => exact ⟨q.1, q.2, rfl⟩

private lemma eq_marySubtreeEmbed_some_of_ne {m h : ℕ} {x : CompleteMaryVert m (h + 1)}
    (hroot : x ≠ completeMaryRoot m (h + 1)) :
    ∃ i : Fin m, ∃ v : CompleteMaryVert m h, marySubtreeEmbed m h i (some v) = x := by
  cases x with
  | none => exact absurd rfl hroot
  | some q => exact ⟨q.1, q.2, rfl⟩

private lemma extMarySubtreeEmbed_some_notMem_other {m h : ℕ} {i j : Fin m} (hij : i ≠ j)
    (v : CompleteMaryVert m h) (T : Set (Option (CompleteMaryVert m h))) :
    extMarySubtreeEmbed m h i (some v) ∉ extMarySubtreeEmbed m h j '' T := by
  rintro ⟨y, _, hy⟩
  cases y with
  | none => simp at hy
  | some w => exact extMarySubtreeEmbed_inj_on_some m h hij.symm w v hy

private lemma marySubtreeEmbed_some_notMem_other {m h : ℕ} {i j : Fin m} (hij : i ≠ j)
    (v : CompleteMaryVert m h) (T : Set (Option (CompleteMaryVert m h))) :
    marySubtreeEmbed m h i (some v) ∉ marySubtreeEmbed m h j '' T := by
  rintro ⟨y, _, hy⟩
  cases y with
  | none => simp at hy
  | some w => exact marySubtreeEmbed_inj_on_some m h hij.symm w v hy

private lemma absurd_zeroForces_pair {V : Type*} {G : SimpleGraph V} {A : Set V}
    {u v₁ v₂ x : V} (hv₁ : v₁ ≠ v₂) (ha₁ : G.Adj u v₁) (ha₂ : G.Adj u v₂)
    (hn₁ : v₁ ∉ A) (hn₂ : v₂ ∉ A) (huniq : ∀ w, G.Adj u w → w ∉ A → w = x) : False :=
  hv₁ ((huniq v₁ ha₁ hn₁).trans (huniq v₂ ha₂ hn₂).symm)

private lemma absurd_zeroForces_subtree {m h : ℕ} {VG : Type*} {G : SimpleGraph VG}
    (e : extCompleteMaryTree m h ↪g G)
    (hiso : ∀ u, u ≠ none → ∀ w, G.Adj (e u) w → ∃ v, e v = w)
    {B : Set (Option (CompleteMaryVert m h))} {A : Set VG}
    (hfixB : (extCompleteMaryTree m h).zeroForcingStep B = B)
    {u₀ : Option (CompleteMaryVert m h)} {x : VG}
    (hu₀ : u₀ ∈ B) (hu₀_ne : u₀ ≠ none) (hadj : G.Adj (e u₀) x)
    (huniq : ∀ w, G.Adj (e u₀) w → w ∉ A → w = x)
    (himg : ∀ y ∈ B, e y ∈ A) (hxA : x ∉ A)
    (hnotA : ∀ w₀, (extCompleteMaryTree m h).Adj u₀ w₀ → w₀ ∉ B → e w₀ ∉ A) :
    False := by
  obtain ⟨x₀, rfl⟩ := hiso u₀ hu₀_ne x hadj
  have hx₀ : x₀ ∉ B := fun h ↦ hxA (himg x₀ h)
  have hzf : (extCompleteMaryTree m h).ZeroForces B u₀ x₀ :=
    ⟨hu₀, hx₀, e.map_adj_iff.mp hadj, fun w₀ hw₀ hwnot ↦
      e.injective (huniq _ (e.map_adj_iff.mpr hw₀) (hnotA w₀ hw₀ hwnot))⟩
  have hx₀' : x₀ ∈ (extCompleteMaryTree m h).zeroForcingStep B := Or.inr ⟨u₀, hzf⟩
  rw [hfixB] at hx₀'
  exact hx₀ hx₀'

/-- Exact power domination closure decomposition on `extCompleteMaryTree m (h + 1)` when `none`
and the root lie outside `S` and none of the `m` branches observe their own stem `none`. -/
theorem powerDomClosure_extSucc_eq_biUnion {m h : ℕ}
    {S : Set (Option (CompleteMaryVert m (h + 1)))}
    (hnone : none ∉ S) (hroot : some (completeMaryRoot m (h + 1)) ∉ S)
    (hbr : ∀ i : Fin m,
      none ∉ (extCompleteMaryTree m h).powerDomClosure ((extMarySubtreeEmbed m h i) ⁻¹' S)) :
    (extCompleteMaryTree m (h + 1)).powerDomClosure S =
      ⋃ i : Fin m, extMarySubtreeEmbed m h i ''
        (extCompleteMaryTree m h).powerDomClosure ((extMarySubtreeEmbed m h i) ⁻¹' S) := by
  let G := extCompleteMaryTree m (h + 1)
  let A : Set (Option (CompleteMaryVert m (h + 1))) :=
    ⋃ i : Fin m, extMarySubtreeEmbed m h i ''
      (extCompleteMaryTree m h).powerDomClosure ((extMarySubtreeEmbed m h i) ⁻¹' S)
  refine Set.Subset.antisymm (powerDomClosure_subset_of_zeroForcingStep_eq ?_ ?_)
    (Set.iUnion_subset fun i ↦ image_powerDomClosure_subset_of_isolatingStem
      (extMarySubtreeEmbed m h i) none (extMarySubtreeEmbed_isolated_stem m h i)
      (extCompleteMaryTree_stem_adj_unique m h) (Set.image_preimage_subset _ S))
  · intro x hx
    rcases (G.mem_setClosedNeighborSet S x).mp hx with hxS | ⟨v, hvS, hadj⟩
    · obtain ⟨i, u, rfl⟩ := eq_extMarySubtreeEmbed_some_of_ne
        (fun h ↦ hnone (h ▸ hxS)) (fun h ↦ hroot (h ▸ hxS))
      exact Set.mem_iUnion.mpr ⟨i, some u,
        (extCompleteMaryTree m h).subset_powerDomClosure _ hxS, rfl⟩
    · obtain ⟨i, u, rfl⟩ := eq_extMarySubtreeEmbed_some_of_ne
        (fun h ↦ hnone (h ▸ hvS)) (fun h ↦ hroot (h ▸ hvS))
      obtain ⟨y, rfl⟩ := extMarySubtreeEmbed_isolated_stem m h i (some u) (by simp) x hadj
      exact Set.mem_iUnion.mpr ⟨i, y,
        (extCompleteMaryTree m h).setClosedNeighborSet_subset_powerDomClosure _
          (((extCompleteMaryTree m h).mem_setClosedNeighborSet _ y).mpr
            (Or.inr ⟨some u, hvS, (extMarySubtreeEmbed m h i).map_adj_iff.mp hadj⟩)), rfl⟩
  · refine Set.Subset.antisymm ?_ (G.subset_zeroForcingStep A)
    rintro x (hx | ⟨u, huA, hxA, hadj, huniq⟩)
    · exact hx
    · exfalso
      have hrA : some (completeMaryRoot m (h + 1)) ∉ A := by
        rw [Set.mem_iUnion]
        rintro ⟨j, y, hy, hj⟩
        cases y with | none => exact hbr j hy | some _ => simp at hj
      obtain ⟨i, u₀, hu₀, rfl⟩ := Set.mem_iUnion.mp huA
      refine absurd_zeroForces_subtree (extMarySubtreeEmbed m h i)
        (extMarySubtreeEmbed_isolated_stem m h i)
        ((extCompleteMaryTree m h).zeroForcingStep_powerDomClosure _) hu₀
        (fun h ↦ hbr i (h ▸ hu₀)) hadj huniq
        (fun y hy ↦ Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩) hxA fun w₀ _ hwnot ↦ ?_
      cases w₀ with
      | none => exact hrA
      | some v₀ =>
        rw [Set.mem_iUnion]
        rintro ⟨j, y, hy, hj⟩
        by_cases hij : i = j
        · subst hij; exact hwnot ((extMarySubtreeEmbed m h i).injective hj ▸ hy)
        · exact extMarySubtreeEmbed_some_notMem_other hij v₀ _ ⟨y, hy, hj⟩

/-- Exact power domination closure decomposition on `completeMaryTree m (h + 1)` when the root
lies outside `S` and none of the `m` branches observe their own stem `none`. -/
theorem powerDomClosure_completeSucc_eq_biUnion {m h : ℕ}
    {S : Set (CompleteMaryVert m (h + 1))} (hroot : completeMaryRoot m (h + 1) ∉ S)
    (hbr : ∀ i : Fin m,
      none ∉ (extCompleteMaryTree m h).powerDomClosure ((marySubtreeEmbed m h i) ⁻¹' S)) :
    (completeMaryTree m (h + 1)).powerDomClosure S =
      ⋃ i : Fin m, marySubtreeEmbed m h i ''
        (extCompleteMaryTree m h).powerDomClosure ((marySubtreeEmbed m h i) ⁻¹' S) := by
  let G := completeMaryTree m (h + 1)
  let A : Set (CompleteMaryVert m (h + 1)) :=
    ⋃ i : Fin m, marySubtreeEmbed m h i ''
      (extCompleteMaryTree m h).powerDomClosure ((marySubtreeEmbed m h i) ⁻¹' S)
  refine Set.Subset.antisymm (powerDomClosure_subset_of_zeroForcingStep_eq ?_ ?_)
    (Set.iUnion_subset fun i ↦ image_powerDomClosure_subset_of_isolatingStem
      (marySubtreeEmbed m h i) none (marySubtreeEmbed_isolated_stem m h i)
      (extCompleteMaryTree_stem_adj_unique m h) (Set.image_preimage_subset _ S))
  · intro x hx
    rcases (G.mem_setClosedNeighborSet S x).mp hx with hxS | ⟨v, hvS, hadj⟩
    · obtain ⟨i, u, rfl⟩ := eq_marySubtreeEmbed_some_of_ne (fun h ↦ hroot (h ▸ hxS))
      exact Set.mem_iUnion.mpr ⟨i, some u,
        (extCompleteMaryTree m h).subset_powerDomClosure _ hxS, rfl⟩
    · obtain ⟨i, u, rfl⟩ := eq_marySubtreeEmbed_some_of_ne (fun h ↦ hroot (h ▸ hvS))
      obtain ⟨y, rfl⟩ := marySubtreeEmbed_isolated_stem m h i (some u) (by simp) x hadj
      exact Set.mem_iUnion.mpr ⟨i, y,
        (extCompleteMaryTree m h).setClosedNeighborSet_subset_powerDomClosure _
          (((extCompleteMaryTree m h).mem_setClosedNeighborSet _ y).mpr
            (Or.inr ⟨some u, hvS, (marySubtreeEmbed m h i).map_adj_iff.mp hadj⟩)), rfl⟩
  · refine Set.Subset.antisymm ?_ (G.subset_zeroForcingStep A)
    rintro x (hx | ⟨u, huA, hxA, hadj, huniq⟩)
    · exact hx
    · exfalso
      have hrA : completeMaryRoot m (h + 1) ∉ A := by
        rw [Set.mem_iUnion]
        rintro ⟨j, y, hy, hj⟩
        cases y with | none => exact hbr j hy | some _ => simp at hj
      obtain ⟨i, u₀, hu₀, rfl⟩ := Set.mem_iUnion.mp huA
      refine absurd_zeroForces_subtree (marySubtreeEmbed m h i)
        (marySubtreeEmbed_isolated_stem m h i)
        ((extCompleteMaryTree m h).zeroForcingStep_powerDomClosure _) hu₀
        (fun h ↦ hbr i (h ▸ hu₀)) hadj huniq
        (fun y hy ↦ Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩) hxA fun w₀ _ hwnot ↦ ?_
      cases w₀ with
      | none => exact hrA
      | some v₀ =>
        rw [Set.mem_iUnion]
        rintro ⟨j, y, hy, hj⟩
        by_cases hij : i = j
        · subst hij; exact hwnot ((marySubtreeEmbed m h i).injective hj ▸ hy)
        · exact marySubtreeEmbed_some_notMem_other hij v₀ _ ⟨y, hy, hj⟩

/-- `Type 0` stalled-set exclusion lemma on `extCompleteMaryTree m (h + 1)`: if `r ∉ S`, `none ∉ S`,
and at least two branches `I` (`2 ≤ I.card`) satisfy `some (completeMaryRoot m h) ∉ Obs(S_i)`,
then `insert none S` fails to power-dominate `extCompleteMaryTree m (h + 1)` (so `S` is Type 0). -/
theorem not_isPowerDominatingSet_extSucc_of_two_root_unobserved {m h : ℕ}
    {S : Set (Option (CompleteMaryVert m (h + 1)))}
    (hnone : none ∉ S) (hroot : some (completeMaryRoot m (h + 1)) ∉ S)
    (I : Finset (Fin m)) (hIcard : 2 ≤ I.card)
    (hI : ∀ i ∈ I, some (completeMaryRoot m h) ∉
      (extCompleteMaryTree m h).powerDomClosure ((extMarySubtreeEmbed m h i) ⁻¹' S)) :
    ¬ (extCompleteMaryTree m (h + 1)).IsPowerDominatingSet (insert none S) := by
  let G := extCompleteMaryTree m (h + 1)
  let A : Set (Option (CompleteMaryVert m (h + 1))) :=
    ({none, some (completeMaryRoot m (h + 1))} : Set (Option (CompleteMaryVert m (h + 1)))) ∪
      (⋃ i ∈ I, extMarySubtreeEmbed m h i ''
        (extCompleteMaryTree m h).powerDomClosure ((extMarySubtreeEmbed m h i) ⁻¹' S)) ∪
      (⋃ j ∈ (Finset.univ \ I), extMarySubtreeEmbed m h j '' Set.univ)
  have hrc_notMem : ∀ i ∈ I, extMarySubtreeEmbed m h i (some (completeMaryRoot m h)) ∉ A := by
    intro i hi hmem
    rcases hmem with ((h1 | h1) | h1) | h1
    · simp at h1
    · simp at h1
    · obtain ⟨k, _, y, hy, hky⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h1
      by_cases hik : i = k
      · subst hik; exact hI i hi ((extMarySubtreeEmbed m h i).injective hky ▸ hy)
      · exact extMarySubtreeEmbed_some_notMem_other hik (completeMaryRoot m h) _ ⟨y, hy, hky⟩
    · obtain ⟨j, hj, y, _, hjy⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h1
      have hij : i ≠ j := fun h ↦ by subst h; exact (Finset.mem_sdiff.mp hj).2 hi
      exact extMarySubtreeEmbed_some_notMem_other hij
        (completeMaryRoot m h) _ ⟨y, Set.mem_univ y, hjy⟩
  have hsub : G.setClosedNeighborSet (insert none S) ⊆ A := by
    intro x hx
    rcases (G.mem_setClosedNeighborSet _ _).mp hx with (rfl | hxS) | ⟨v, (rfl | hvS), hadj⟩
    · exact Or.inl (Or.inl (Or.inl rfl))
    · obtain ⟨i, u, rfl⟩ := eq_extMarySubtreeEmbed_some_of_ne
        (fun h ↦ hnone (h ▸ hxS)) (fun h ↦ hroot (h ▸ hxS))
      by_cases hi : i ∈ I
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, some u,
          (extCompleteMaryTree m h).subset_powerDomClosure _ hxS, rfl⟩⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, some u, Set.mem_univ _, rfl⟩⟩)
    · rw [(extCompleteMaryTree_stem_unique_adj m (h + 1) x).mp hadj]
      exact Or.inl (Or.inl (Or.inr rfl))
    · obtain ⟨i, u, rfl⟩ := eq_extMarySubtreeEmbed_some_of_ne
        (fun h ↦ hnone (h ▸ hvS)) (fun h ↦ hroot (h ▸ hvS))
      obtain ⟨y, rfl⟩ := extMarySubtreeEmbed_isolated_stem m h i (some u) (by simp) x hadj
      by_cases hi : i ∈ I
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, y,
          (extCompleteMaryTree m h).setClosedNeighborSet_subset_powerDomClosure _
            (((extCompleteMaryTree m h).mem_setClosedNeighborSet _ y).mpr
              (Or.inr ⟨some u, hvS, (extMarySubtreeEmbed m h i).map_adj_iff.mp hadj⟩)), rfl⟩⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, y, Set.mem_univ _, rfl⟩⟩)
  have hfix : G.zeroForcingStep A = A := by
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
    have hroot_abs : ∀ {w x} (huniq : ∀ y, G.Adj w y → y ∉ A → y = x),
        w = some (completeMaryRoot m (h + 1)) → False := fun huniq hw ↦ by
      subst hw
      exact absurd_zeroForces_pair
        (extMarySubtreeEmbed_inj_on_some m h hne (completeMaryRoot m h) (completeMaryRoot m h))
        ((extCompleteMaryTree_adj_some_some m (h + 1) _ _).mpr
          ((completeMaryTree_adj_root_child m h i₁ _).mpr rfl))
        ((extCompleteMaryTree_adj_some_some m (h + 1) _ _).mpr
          ((completeMaryTree_adj_root_child m h i₂ _).mpr rfl))
        (hrc_notMem i₁ hi₁) (hrc_notMem i₂ hi₂) huniq
    refine Set.Subset.antisymm ?_ (G.subset_zeroForcingStep A)
    rintro x (hx | ⟨u, huA, hxA, hadj, huniq⟩)
    · exact hx
    · exfalso
      rcases huA with ((rfl | rfl) | huI) | huJ
      · exact hxA ((extCompleteMaryTree_stem_unique_adj m (h + 1) x).mp hadj ▸
          Or.inl (Or.inl (Or.inr rfl)))
      · exact hroot_abs huniq rfl
      · obtain ⟨i, hi, u₀, hu₀, rfl⟩ := by simpa only [Set.mem_iUnion, exists_prop] using huI
        cases u₀ with
        | none => exact hroot_abs huniq rfl
        | some u' =>
          refine absurd_zeroForces_subtree (extMarySubtreeEmbed m h i)
            (extMarySubtreeEmbed_isolated_stem m h i)
            ((extCompleteMaryTree m h).zeroForcingStep_powerDomClosure _) hu₀ (by simp) hadj
            huniq (fun y hy ↦ Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨i, Set.mem_iUnion.mpr ⟨hi, y, hy, rfl⟩⟩))) hxA fun w₀ hw₀ hwnot ↦ ?_
          have hw₀_ne : w₀ ≠ none := fun h ↦ hI i hi ((by
            rw [h, extCompleteMaryTree_adj_some_none] at hw₀; exact hw₀) ▸ hu₀)
          obtain ⟨v₀, rfl⟩ := Option.ne_none_iff_exists'.mp hw₀_ne
          rintro (((h1 | h1) | h1) | h1)
          · simp at h1
          · simp at h1
          · obtain ⟨k, _, y, hy, hky⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h1
            by_cases hik : i = k
            · subst hik; exact hwnot ((extMarySubtreeEmbed m h i).injective hky ▸ hy)
            · exact extMarySubtreeEmbed_some_notMem_other hik v₀ _ ⟨y, hy, hky⟩
          · obtain ⟨j, hj, y, _, hjy⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h1
            have hij : i ≠ j := fun h ↦ by subst h; exact (Finset.mem_sdiff.mp hj).2 hi
            exact extMarySubtreeEmbed_some_notMem_other hij v₀ _ ⟨y, Set.mem_univ y, hjy⟩
      · obtain ⟨j, hj, u₀, _, rfl⟩ := by simpa only [Set.mem_iUnion, exists_prop] using huJ
        cases u₀ with
        | none => exact hroot_abs huniq rfl
        | some u' =>
          obtain ⟨x₀, rfl⟩ := extMarySubtreeEmbed_isolated_stem m h j (some u') (by simp) x hadj
          exact hxA (Or.inr (Set.mem_iUnion.mpr
            ⟨j, Set.mem_iUnion.mpr ⟨hj, x₀, Set.mem_univ _, rfl⟩⟩))
  have hne : A ≠ Set.univ := fun heq ↦ hrc_notMem _
    (Finset.one_lt_card.mp (by omega : 1 < I.card)).choose_spec.1 (heq ▸ Set.mem_univ _)
  exact not_isPowerDominatingSet_of_zeroForcingStep_eq hsub hfix hne

/-- `Type 0` stalled-set exclusion lemma on `completeMaryTree m (h + 1)`: if the root lies
outside `S` and at least two branches `I` (`2 ≤ I.card`) satisfy
`some (completeMaryRoot m h) ∉ Obs(S_i)`, then `S` fails to power-dominate
`completeMaryTree m (h + 1)`. -/
theorem not_isPowerDominatingSet_completeSucc_of_two_root_unobserved {m h : ℕ}
    {S : Set (CompleteMaryVert m (h + 1))} (hroot : completeMaryRoot m (h + 1) ∉ S)
    (I : Finset (Fin m)) (hIcard : 2 ≤ I.card)
    (hI : ∀ i ∈ I, some (completeMaryRoot m h) ∉
      (extCompleteMaryTree m h).powerDomClosure ((marySubtreeEmbed m h i) ⁻¹' S)) :
    ¬ (completeMaryTree m (h + 1)).IsPowerDominatingSet S := by
  let G := completeMaryTree m (h + 1)
  let A : Set (CompleteMaryVert m (h + 1)) :=
    ({completeMaryRoot m (h + 1)} : Set (CompleteMaryVert m (h + 1))) ∪
      (⋃ i ∈ I, marySubtreeEmbed m h i ''
        (extCompleteMaryTree m h).powerDomClosure ((marySubtreeEmbed m h i) ⁻¹' S)) ∪
      (⋃ j ∈ (Finset.univ \ I), marySubtreeEmbed m h j '' Set.univ)
  have hrc_notMem : ∀ i ∈ I, marySubtreeEmbed m h i (some (completeMaryRoot m h)) ∉ A := by
    intro i hi hmem
    rcases hmem with (h1 | h1) | h1
    · simp at h1
    · obtain ⟨k, _, y, hy, hky⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h1
      by_cases hik : i = k
      · subst hik; exact hI i hi ((marySubtreeEmbed m h i).injective hky ▸ hy)
      · exact marySubtreeEmbed_some_notMem_other hik (completeMaryRoot m h) _ ⟨y, hy, hky⟩
    · obtain ⟨j, hj, y, _, hjy⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h1
      have hij : i ≠ j := fun h ↦ by subst h; exact (Finset.mem_sdiff.mp hj).2 hi
      exact marySubtreeEmbed_some_notMem_other hij (completeMaryRoot m h) _ ⟨y, Set.mem_univ y, hjy⟩
  have hsub : G.setClosedNeighborSet S ⊆ A := by
    intro x hx
    rcases (G.mem_setClosedNeighborSet S x).mp hx with hxS | ⟨v, hvS, hadj⟩
    · obtain ⟨i, u, rfl⟩ := eq_marySubtreeEmbed_some_of_ne (fun h ↦ hroot (h ▸ hxS))
      by_cases hi : i ∈ I
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, some u,
          (extCompleteMaryTree m h).subset_powerDomClosure _ hxS, rfl⟩⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, some u, Set.mem_univ _, rfl⟩⟩)
    · obtain ⟨i, u, rfl⟩ := eq_marySubtreeEmbed_some_of_ne (fun h ↦ hroot (h ▸ hvS))
      obtain ⟨y, rfl⟩ := marySubtreeEmbed_isolated_stem m h i (some u) (by simp) x hadj
      by_cases hi : i ∈ I
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, y,
          (extCompleteMaryTree m h).setClosedNeighborSet_subset_powerDomClosure _
            (((extCompleteMaryTree m h).mem_setClosedNeighborSet _ y).mpr
              (Or.inr ⟨some u, hvS, (marySubtreeEmbed m h i).map_adj_iff.mp hadj⟩)), rfl⟩⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, y, Set.mem_univ _, rfl⟩⟩)
  have hfix : G.zeroForcingStep A = A := by
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
    have hroot_abs : ∀ {w x} (huniq : ∀ y, G.Adj w y → y ∉ A → y = x),
        w = completeMaryRoot m (h + 1) → False := fun huniq hw ↦ by
      subst hw
      exact absurd_zeroForces_pair
        (marySubtreeEmbed_inj_on_some m h hne (completeMaryRoot m h) (completeMaryRoot m h))
        ((completeMaryTree_adj_root_child m h i₁ _).mpr rfl)
        ((completeMaryTree_adj_root_child m h i₂ _).mpr rfl)
        (hrc_notMem i₁ hi₁) (hrc_notMem i₂ hi₂) huniq
    refine Set.Subset.antisymm ?_ (G.subset_zeroForcingStep A)
    rintro x (hx | ⟨u, huA, hxA, hadj, huniq⟩)
    · exact hx
    · exfalso
      rcases huA with (rfl | huI) | huJ
      · exact hroot_abs huniq rfl
      · obtain ⟨i, hi, u₀, hu₀, rfl⟩ := by simpa only [Set.mem_iUnion, exists_prop] using huI
        cases u₀ with
        | none => exact hroot_abs huniq rfl
        | some u' =>
          refine absurd_zeroForces_subtree (marySubtreeEmbed m h i)
            (marySubtreeEmbed_isolated_stem m h i)
            ((extCompleteMaryTree m h).zeroForcingStep_powerDomClosure _) hu₀ (by simp) hadj
            huniq (fun y hy ↦ Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨i, Set.mem_iUnion.mpr ⟨hi, y, hy, rfl⟩⟩))) hxA fun w₀ hw₀ hwnot ↦ ?_
          have hw₀_ne : w₀ ≠ none := fun h ↦ hI i hi ((by
            rw [h, extCompleteMaryTree_adj_some_none] at hw₀; exact hw₀) ▸ hu₀)
          obtain ⟨v₀, rfl⟩ := Option.ne_none_iff_exists'.mp hw₀_ne
          rintro ((h1 | h1) | h1)
          · simp at h1
          · obtain ⟨k, _, y, hy, hky⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h1
            by_cases hik : i = k
            · subst hik; exact hwnot ((marySubtreeEmbed m h i).injective hky ▸ hy)
            · exact marySubtreeEmbed_some_notMem_other hik v₀ _ ⟨y, hy, hky⟩
          · obtain ⟨j, hj, y, _, hjy⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h1
            have hij : i ≠ j := fun h ↦ by subst h; exact (Finset.mem_sdiff.mp hj).2 hi
            exact marySubtreeEmbed_some_notMem_other hij v₀ _ ⟨y, Set.mem_univ y, hjy⟩
      · obtain ⟨j, hj, u₀, _, rfl⟩ := by simpa only [Set.mem_iUnion, exists_prop] using huJ
        cases u₀ with
        | none => exact hroot_abs huniq rfl
        | some u' =>
          obtain ⟨x₀, rfl⟩ := marySubtreeEmbed_isolated_stem m h j (some u') (by simp) x hadj
          exact hxA (Or.inr (Set.mem_iUnion.mpr
            ⟨j, Set.mem_iUnion.mpr ⟨hj, x₀, Set.mem_univ _, rfl⟩⟩))
  have hne : A ≠ Set.univ := fun heq ↦ hrc_notMem _
    (Finset.one_lt_card.mp (by omega : 1 < I.card)).choose_spec.1 (heq ▸ Set.mem_univ _)
  exact not_isPowerDominatingSet_of_zeroForcingStep_eq hsub hfix hne

end SubtreeStalledSets

/-! ### 3. Upward Closure Assembly on Extended and Complete Trees -/

section UpwardClosure

/-- Upward closure assembly on `extCompleteMaryTree m (h + 1)`: if `none`, the root, every root
child lie in `powerDomClosure T`, and each branch with its stem dominates `extCompleteMaryTree m h`,
then `T` power-dominates `extCompleteMaryTree m (h + 1)`. -/
theorem isPowerDominatingSet_extSucc_of_closed {m h : ℕ}
    {T : Set (Option (CompleteMaryVert m (h + 1)))}
    (hnone : none ∈ (extCompleteMaryTree m (h + 1)).powerDomClosure T)
    (hroot : some (completeMaryRoot m (h + 1)) ∈
      (extCompleteMaryTree m (h + 1)).powerDomClosure T)
    (hrc : ∀ i : Fin m, extMarySubtreeEmbed m h i (some (completeMaryRoot m h)) ∈
      (extCompleteMaryTree m (h + 1)).powerDomClosure T)
    (hbr : ∀ i : Fin m, (extCompleteMaryTree m h).IsPowerDominatingSet
      (insert none ((extMarySubtreeEmbed m h i) ⁻¹' T))) :
    (extCompleteMaryTree m (h + 1)).IsPowerDominatingSet T := by
  have hsub : ∀ i : Fin m, extMarySubtreeEmbed m h i '' Set.univ ⊆
      (extCompleteMaryTree m (h + 1)).powerDomClosure T := fun i ↦ by
    have hcl := image_powerDomClosure_insert_subset_of_isolatingStem
      (extMarySubtreeEmbed m h i) none (extMarySubtreeEmbed_isolated_stem m h i)
      (Set.image_preimage_subset _ T) (by simpa using hroot) fun x hx ↦ by
        rw [extCompleteMaryTree_stem_unique_adj] at hx; subst hx; exact hrc i
    rwa [(isPowerDominatingSet_iff _ _).mp (hbr i)] at hcl
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  cases x with
  | none => exact hnone
  | some w =>
    cases w with
    | none => exact hroot
    | some q => exact hsub q.1 ⟨some q.2, Set.mem_univ _, rfl⟩

/-- Upward closure assembly on `completeMaryTree m (h + 1)`: if the root and every root child lie
in `powerDomClosure T`, and each branch with its stem dominates `extCompleteMaryTree m h`, then `T`
power-dominates `completeMaryTree m (h + 1)`. -/
theorem isPowerDominatingSet_completeSucc_of_closed {m h : ℕ}
    {T : Set (CompleteMaryVert m (h + 1))}
    (hroot : completeMaryRoot m (h + 1) ∈ (completeMaryTree m (h + 1)).powerDomClosure T)
    (hrc : ∀ i : Fin m, marySubtreeEmbed m h i (some (completeMaryRoot m h)) ∈
      (completeMaryTree m (h + 1)).powerDomClosure T)
    (hbr : ∀ i : Fin m, (extCompleteMaryTree m h).IsPowerDominatingSet
      (insert none ((marySubtreeEmbed m h i) ⁻¹' T))) :
    (completeMaryTree m (h + 1)).IsPowerDominatingSet T := by
  have hsub : ∀ i : Fin m, marySubtreeEmbed m h i '' Set.univ ⊆
      (completeMaryTree m (h + 1)).powerDomClosure T := fun i ↦ by
    have hcl := image_powerDomClosure_insert_subset_of_isolatingStem
      (marySubtreeEmbed m h i) none (marySubtreeEmbed_isolated_stem m h i)
      (Set.image_preimage_subset _ T) (by simpa using hroot) fun x hx ↦ by
        rw [extCompleteMaryTree_stem_unique_adj] at hx; subst hx; exact hrc i
    rwa [(isPowerDominatingSet_iff _ _).mp (hbr i)] at hcl
  refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
  cases w with
  | none => exact hroot
  | some q => exact hsub q.1 ⟨some q.2, Set.mem_univ _, rfl⟩

/-- Root-included upward power-domination assembly on `extCompleteMaryTree m (h + 1)`. -/
theorem isPowerDominatingSet_extSucc_of_root_mem {m h : ℕ}
    {S : Set (Option (CompleteMaryVert m (h + 1)))}
    (hroot : some (completeMaryRoot m (h + 1)) ∈ S)
    (hbr : ∀ i : Fin m, (extCompleteMaryTree m h).IsPowerDominatingSet
      (insert none ((extMarySubtreeEmbed m h i) ⁻¹' S))) :
    (extCompleteMaryTree m (h + 1)).IsPowerDominatingSet S :=
  isPowerDominatingSet_extSucc_of_closed
    ((extCompleteMaryTree m (h + 1)).setClosedNeighborSet_subset_powerDomClosure S
      (((extCompleteMaryTree m (h + 1)).mem_setClosedNeighborSet S none).mpr
        (Or.inr ⟨_, hroot, (extCompleteMaryTree_adj_some_none m (h + 1) _).mpr rfl⟩)))
    ((extCompleteMaryTree m (h + 1)).subset_powerDomClosure S hroot)
    (fun i ↦ (extCompleteMaryTree m (h + 1)).setClosedNeighborSet_subset_powerDomClosure S
      (((extCompleteMaryTree m (h + 1)).mem_setClosedNeighborSet S _).mpr (Or.inr ⟨_, hroot,
        (extCompleteMaryTree_adj_some_some m (h + 1) _ _).mpr
          ((completeMaryTree_adj_root_child m h i _).mpr rfl)⟩))) hbr

/-- Root-included upward power-domination assembly on `completeMaryTree m (h + 1)`. -/
theorem isPowerDominatingSet_completeSucc_of_root_mem {m h : ℕ}
    {S : Set (CompleteMaryVert m (h + 1))} (hroot : completeMaryRoot m (h + 1) ∈ S)
    (hbr : ∀ i : Fin m, (extCompleteMaryTree m h).IsPowerDominatingSet
      (insert none ((marySubtreeEmbed m h i) ⁻¹' S))) :
    (completeMaryTree m (h + 1)).IsPowerDominatingSet S :=
  isPowerDominatingSet_completeSucc_of_closed
    ((completeMaryTree m (h + 1)).subset_powerDomClosure S hroot)
    (fun i ↦ (completeMaryTree m (h + 1)).setClosedNeighborSet_subset_powerDomClosure S
      (((completeMaryTree m (h + 1)).mem_setClosedNeighborSet S _).mpr (Or.inr ⟨_, hroot,
        (completeMaryTree_adj_root_child m h i _).mpr rfl⟩))) hbr

/-- Upward power-domination assembly on `extCompleteMaryTree m (h + 1)` when at least one branch
is Type I and every Type II branch already observes its own root. -/
theorem isPowerDominatingSet_extSucc_of_root_notMem_of_exists_typeI {m h : ℕ}
    {S : Set (Option (CompleteMaryVert m (h + 1)))}
    {k : Fin m} (hk : IsTypeI m h ((extMarySubtreeEmbed m h k) ⁻¹' S))
    (hbr : ∀ i : Fin m,
      IsTypeI m h ((extMarySubtreeEmbed m h i) ⁻¹' S) ∨
        (IsTypeII m h ((extMarySubtreeEmbed m h i) ⁻¹' S) ∧
          some (completeMaryRoot m h) ∈ (extCompleteMaryTree m h).powerDomClosure
            ((extMarySubtreeEmbed m h i) ⁻¹' S))) :
    (extCompleteMaryTree m (h + 1)).IsPowerDominatingSet S := by
  let G := extCompleteMaryTree m (h + 1)
  have himg : ∀ i, extMarySubtreeEmbed m h i '' (extCompleteMaryTree m h).powerDomClosure
      ((extMarySubtreeEmbed m h i) ⁻¹' S) ⊆ G.powerDomClosure S := fun i ↦
    image_powerDomClosure_subset_of_isolatingStem (extMarySubtreeEmbed m h i) none
      (extMarySubtreeEmbed_isolated_stem m h i) (extCompleteMaryTree_stem_adj_unique m h)
      (Set.image_preimage_subset _ S)
  have hr_cl : some (completeMaryRoot m (h + 1)) ∈ G.powerDomClosure S := by
    have hk_cl := himg k
    rw [(isPowerDominatingSet_iff _ _).mp hk.isPowerDominatingSet] at hk_cl
    exact hk_cl ⟨none, Set.mem_univ _, rfl⟩
  have hrc_cl : ∀ i : Fin m,
      extMarySubtreeEmbed m h i (some (completeMaryRoot m h)) ∈ G.powerDomClosure S := fun i ↦
    (hbr i).elim (fun hI ↦ himg i ⟨some (completeMaryRoot m h), by
        rw [(isPowerDominatingSet_iff _ _).mp hI.isPowerDominatingSet]; exact Set.mem_univ _, rfl⟩)
      fun ⟨_, hmem⟩ ↦ himg i ⟨some (completeMaryRoot m h), hmem, rfl⟩
  have hnone_cl : none ∈ G.powerDomClosure S := by
    by_contra hnone
    have hzf : G.ZeroForces (G.powerDomClosure S) (some (completeMaryRoot m (h + 1))) none := by
      refine ⟨hr_cl, hnone, (extCompleteMaryTree_adj_some_none m (h + 1) _).mpr rfl,
        fun w hw hwnot ↦ ?_⟩
      have hmem : w ∈ G.closedNeighborSet (some (completeMaryRoot m (h + 1))) :=
        (G.mem_closedNeighborSet _ _).mpr (Or.inr hw)
      rw [mem_closedNeighborSet_extCompleteMaryRoot_succ] at hmem
      rcases hmem with rfl | rfl | ⟨i, rfl⟩
      · rfl
      · exact absurd hr_cl hwnot
      · exact absurd (hrc_cl i) hwnot
    have hst : none ∈ G.zeroForcingStep (G.powerDomClosure S) := Or.inr ⟨_, hzf⟩
    rw [G.zeroForcingStep_powerDomClosure] at hst
    exact hnone hst
  exact isPowerDominatingSet_extSucc_of_closed hnone_cl hr_cl hrc_cl fun i ↦
    (hbr i).elim IsTypeI.isPowerDominatingSet_insert fun ⟨hII, _⟩ ↦ hII.isPowerDominatingSet_insert

/-- Upward power-domination assembly on `completeMaryTree m (h + 1)` when at least one branch is
Type I and every Type II branch already observes its own root. -/
theorem isPowerDominatingSet_completeSucc_of_root_notMem_of_exists_typeI {m h : ℕ}
    {S : Set (CompleteMaryVert m (h + 1))}
    {k : Fin m} (hk : IsTypeI m h ((marySubtreeEmbed m h k) ⁻¹' S))
    (hbr : ∀ i : Fin m,
      IsTypeI m h ((marySubtreeEmbed m h i) ⁻¹' S) ∨
        (IsTypeII m h ((marySubtreeEmbed m h i) ⁻¹' S) ∧
          some (completeMaryRoot m h) ∈ (extCompleteMaryTree m h).powerDomClosure
            ((marySubtreeEmbed m h i) ⁻¹' S))) :
    (completeMaryTree m (h + 1)).IsPowerDominatingSet S := by
  let G := completeMaryTree m (h + 1)
  have himg : ∀ i, marySubtreeEmbed m h i '' (extCompleteMaryTree m h).powerDomClosure
      ((marySubtreeEmbed m h i) ⁻¹' S) ⊆ G.powerDomClosure S := fun i ↦
    image_powerDomClosure_subset_of_isolatingStem (marySubtreeEmbed m h i) none
      (marySubtreeEmbed_isolated_stem m h i) (extCompleteMaryTree_stem_adj_unique m h)
      (Set.image_preimage_subset _ S)
  have hr_cl : completeMaryRoot m (h + 1) ∈ G.powerDomClosure S := by
    have hk_cl := himg k
    rw [(isPowerDominatingSet_iff _ _).mp hk.isPowerDominatingSet] at hk_cl
    exact hk_cl ⟨none, Set.mem_univ _, rfl⟩
  have hrc_cl : ∀ i : Fin m,
      marySubtreeEmbed m h i (some (completeMaryRoot m h)) ∈ G.powerDomClosure S := fun i ↦
    (hbr i).elim (fun hI ↦ himg i ⟨some (completeMaryRoot m h), by
        rw [(isPowerDominatingSet_iff _ _).mp hI.isPowerDominatingSet]; exact Set.mem_univ _, rfl⟩)
      fun ⟨_, hmem⟩ ↦ himg i ⟨some (completeMaryRoot m h), hmem, rfl⟩
  exact isPowerDominatingSet_completeSucc_of_closed hr_cl hrc_cl fun i ↦
    (hbr i).elim IsTypeI.isPowerDominatingSet_insert fun ⟨hII, _⟩ ↦ hII.isPowerDominatingSet_insert

/-- Upward power-domination assembly on `completeMaryTree m (h + 1)` (`2 ≤ m`) when one branch
`i₀` is Type II and all other `m - 1` branches are Type I: another branch forces the root, which in
turn forces `r_{i₀}` into branch `i₀`. -/
theorem isPowerDominatingSet_completeSucc_of_unique_unobserved {m h : ℕ} (hm : 2 ≤ m)
    {S : Set (CompleteMaryVert m (h + 1))} (i₀ : Fin m)
    (hi₀_type : IsTypeII m h ((marySubtreeEmbed m h i₀) ⁻¹' S))
    (hother : ∀ j : Fin m, j ≠ i₀ → IsTypeI m h ((marySubtreeEmbed m h j) ⁻¹' S)) :
    (completeMaryTree m (h + 1)).IsPowerDominatingSet S := by
  let G := completeMaryTree m (h + 1)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, j₀ ≠ i₀ :=
    if h0 : (⟨0, by omega⟩ : Fin m) = i₀ then ⟨⟨1, by omega⟩, fun h1 ↦ by
      simp [Fin.ext_iff] at h0 h1; omega⟩ else ⟨⟨0, by omega⟩, h0⟩
  have hsub_other : ∀ j : Fin m, j ≠ i₀ →
      marySubtreeEmbed m h j '' Set.univ ⊆ G.powerDomClosure S := fun j hj ↦ by
    have hcl := image_powerDomClosure_subset_of_isolatingStem (marySubtreeEmbed m h j) none
      (marySubtreeEmbed_isolated_stem m h j) (extCompleteMaryTree_stem_adj_unique m h)
      (Set.image_preimage_subset _ S)
    rwa [(isPowerDominatingSet_iff _ _).mp (hother j hj).isPowerDominatingSet] at hcl
  have hr_cl : completeMaryRoot m (h + 1) ∈ G.powerDomClosure S :=
    hsub_other j₀ hj₀ ⟨none, Set.mem_univ _, rfl⟩
  have hrc_i₀ : marySubtreeEmbed m h i₀ (some (completeMaryRoot m h)) ∈ G.powerDomClosure S := by
    by_contra hnot
    have hzf : G.ZeroForces (G.powerDomClosure S) (completeMaryRoot m (h + 1))
        (marySubtreeEmbed m h i₀ (some (completeMaryRoot m h))) := by
      refine ⟨hr_cl, hnot, (completeMaryTree_adj_root_child m h i₀ _).mpr rfl,
        fun w hw hwnot ↦ ?_⟩
      have hmem := (G.mem_closedNeighborSet _ _).mpr (Or.inr hw)
      rw [mem_closedNeighborSet_completeMaryRoot_succ] at hmem
      rcases hmem with rfl | ⟨j, rfl⟩
      · exact absurd hr_cl hwnot
      · by_cases hj : j = i₀
        · subst hj; rfl
        · exact absurd (hsub_other j hj ⟨some (completeMaryRoot m h), Set.mem_univ _, rfl⟩) hwnot
    have hst : marySubtreeEmbed m h i₀ (some (completeMaryRoot m h)) ∈
        G.zeroForcingStep (G.powerDomClosure S) := Or.inr ⟨_, hzf⟩
    rw [G.zeroForcingStep_powerDomClosure] at hst
    exact hnot hst
  refine isPowerDominatingSet_completeSucc_of_closed hr_cl (fun i ↦ ?_) fun i ↦ ?_
  · by_cases hi : i = i₀
    · subst hi; exact hrc_i₀
    · exact hsub_other i hi ⟨some (completeMaryRoot m h), Set.mem_univ _, rfl⟩
  · by_cases hi : i = i₀
    · subst hi; exact hi₀_type.isPowerDominatingSet_insert
    · exact (hother i hi).isPowerDominatingSet_insert

/-- Exclusion lemma on `completeMaryTree m (h + 1)`: if the root lies outside `S` and all `m`
branches are Type II, then `S` cannot power-dominate `completeMaryTree m (h + 1)`. -/
theorem not_isPowerDominatingSet_completeSucc_of_forall_isTypeII {m h : ℕ}
    {S : Set (CompleteMaryVert m (h + 1))} (hroot : completeMaryRoot m (h + 1) ∉ S)
    (hall : ∀ i : Fin m, IsTypeII m h ((marySubtreeEmbed m h i) ⁻¹' S)) :
    ¬ (completeMaryTree m (h + 1)).IsPowerDominatingSet S := by
  have hbr_none : ∀ i : Fin m, none ∉ (extCompleteMaryTree m h).powerDomClosure
      ((marySubtreeEmbed m h i) ⁻¹' S) := fun i ↦
    notMem_powerDomClosure_none_of_isTypeII (hall i)
  have hcl := powerDomClosure_completeSucc_eq_biUnion hroot hbr_none
  intro hpds
  have hr : completeMaryRoot m (h + 1) ∈ (completeMaryTree m (h + 1)).powerDomClosure S :=
    ((isPowerDominatingSet_iff _ _).mp hpds) ▸ Set.mem_univ _
  rw [hcl, Set.mem_iUnion] at hr
  rcases hr with ⟨i, y, hy, hyEq⟩
  cases y with | none => exact hbr_none i hy | some _ => simp at hyEq

end UpwardClosure

end Papers.arxiv_2201_09111
