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

public import Papers.arxiv_2201_09111.StalledSubtrees

/-!
# Inductive Recurrence for Extended Trees (Lemma 3, Corollary 2, and Lemma 4)

Inductive characterization of Type I and Type II power domination counts $E_{m,h}^k$ and
$H_{m,h}^k$ on extended complete $m$-ary trees $T^+_{m,h}$, together with the root closed
neighborhood remainder formulas and the height-$2$ base specialization.

## Main declarations

- **General neighborhood remainder (Lemma 4)**:
  `Papers.arxiv_2201_09111.closedNeighborSet_root_sdiff_powerDomClosure_odd`,
  `Papers.arxiv_2201_09111.exists_closedNeighborSet_root_sdiff_powerDomClosure_odd`,
  `Papers.arxiv_2201_09111.closedNeighborSet_root_sdiff_powerDomClosure_even`,
  `Papers.arxiv_2201_09111.notMem_powerDomClosure_root_of_isTypeII_even`,
  `Papers.arxiv_2201_09111.mem_powerDomClosure_root_of_isTypeII_odd`.
- **General counting recurrence (Lemma 4)**: `Papers.arxiv_2201_09111.helpCount_odd`,
  `Papers.arxiv_2201_09111.helpCount_even`, `Papers.arxiv_2201_09111.helpCount_recurrence`,
  `Papers.arxiv_2201_09111.exitCount_odd`, `Papers.arxiv_2201_09111.exitCount_even`,
  `Papers.arxiv_2201_09111.exitCount_recurrence`.
- **Height-2 specialization (Lemma 3 and Corollary 2)**:
  `Papers.arxiv_2201_09111.closedNeighborSet_root_sdiff_powerDomClosure_two`,
  `Papers.arxiv_2201_09111.helpCount_two`, `Papers.arxiv_2201_09111.exitCount_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.09111`, Section 2,
lines 273–431):
- Lemma 3 (, lines 273–342) and Corollary 2 (lines 343–355):
  `helpCount_two`, `exitCount_two`, and `closedNeighborSet_root_sdiff_powerDomClosure_two`.
- Lemma 4 (, lines 368–431):
  `closedNeighborSet_root_sdiff_powerDomClosure_odd`,
  `closedNeighborSet_root_sdiff_powerDomClosure_even`, `helpCount_odd`, `helpCount_even`,
  `helpCount_recurrence`, `exitCount_odd`, `exitCount_even`, `exitCount_recurrence`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2201_09111

open SimpleGraph

/-! ### 1. Type II Root-Neighborhood Remainder Induction -/

section LemmaFour

private lemma absurd_zeroForces_pair {V : Type*} {G : SimpleGraph V} {A : Set V}
    {u v₁ v₂ x : V} (hv₁ : v₁ ≠ v₂) (ha₁ : G.Adj u v₁) (ha₂ : G.Adj u v₂)
    (hn₁ : v₁ ∉ A) (hn₂ : v₂ ∉ A) (huniq : ∀ w, G.Adj u w → w ∉ A → w = x) : False :=
  hv₁ ((huniq v₁ ha₁ hn₁).trans (huniq v₂ ha₂ hn₂).symm)

private lemma extMarySubtreeEmbed_some_notMem_other {m h : ℕ} {i j : Fin m} (hij : i ≠ j)
    (v : CompleteMaryVert m h) (T : Set (Option (CompleteMaryVert m h))) :
    extMarySubtreeEmbed m h i (some v) ∉ extMarySubtreeEmbed m h j '' T := by
  rintro ⟨y, _, hy⟩
  cases y with
  | none => simp at hy
  | some w => exact extMarySubtreeEmbed_inj_on_some m h hij.symm w v hy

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

private lemma isTypeII_extSucc_of_unique_unobserved {m h : ℕ} (hm : 2 ≤ m)
    {S : Set (Option (CompleteMaryVert m (h + 1)))}
    (hnone : none ∉ S) (hroot : some (completeMaryRoot m (h + 1)) ∉ S) (i₀ : Fin m)
    (hi₀_type : IsTypeII m h ((extMarySubtreeEmbed m h i₀) ⁻¹' S))
    (hi₀_root : some (completeMaryRoot m h) ∉
      (extCompleteMaryTree m h).powerDomClosure ((extMarySubtreeEmbed m h i₀) ⁻¹' S))
    (hother : ∀ j : Fin m, j ≠ i₀ → IsTypeI m h ((extMarySubtreeEmbed m h j) ⁻¹' S)) :
    IsTypeII m (h + 1) S ∧
      (extCompleteMaryTree m (h + 1)).closedNeighborSet (some (completeMaryRoot m (h + 1))) \
        (extCompleteMaryTree m (h + 1)).powerDomClosure S =
      {none, some (completeMaryRootChild m (Nat.succ_pos h) i₀)} := by
  let G := extCompleteMaryTree m (h + 1)
  let A : Set (Option (CompleteMaryVert m (h + 1))) :=
    (extMarySubtreeEmbed m h i₀ ''
      (extCompleteMaryTree m h).powerDomClosure ((extMarySubtreeEmbed m h i₀) ⁻¹' S)) ∪
      (⋃ j ∈ Finset.univ.erase i₀, extMarySubtreeEmbed m h j '' Set.univ)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, j₀ ≠ i₀ :=
    if h0 : (⟨0, by omega⟩ : Fin m) = i₀ then ⟨⟨1, by omega⟩, fun h1 ↦ by
      simp [Fin.ext_iff] at h0 h1; omega⟩ else ⟨⟨0, by omega⟩, h0⟩
  have hnone_notA : none ∉ A := by
    rintro (⟨y, _, hy⟩ | hJ)
    · cases y <;> simp at hy
    · obtain ⟨j, _, y, _, hy⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hJ
      cases y <;> simp at hy
  have hrc_notA : extMarySubtreeEmbed m h i₀ (some (completeMaryRoot m h)) ∉ A := by
    rintro (⟨y, hy, hyEq⟩ | hJ)
    · exact hi₀_root ((extMarySubtreeEmbed m h i₀).injective hyEq ▸ hy)
    · obtain ⟨j, hj, y, _, hyEq⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hJ
      exact extMarySubtreeEmbed_some_notMem_other (Finset.ne_of_mem_erase hj).symm
        (completeMaryRoot m h) _ ⟨y, Set.mem_univ y, hyEq⟩
  have hr_memA : some (completeMaryRoot m (h + 1)) ∈ A :=
    Or.inr (Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr
      ⟨Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩, none, Set.mem_univ _, rfl⟩⟩)
  have hcl : G.powerDomClosure S = A := by
    refine Set.Subset.antisymm (powerDomClosure_subset_of_zeroForcingStep_eq ?_ ?_) ?_
    · intro x hx
      rcases (G.mem_setClosedNeighborSet S x).mp hx with hxS | ⟨v, hvS, hadj⟩
      · have hne : x ≠ none := fun h ↦ hnone (h ▸ hxS)
        have hnr : x ≠ some (completeMaryRoot m (h + 1)) := fun h ↦ hroot (h ▸ hxS)
        rcases x with _ | (_ | ⟨i, u⟩)
        · exact absurd rfl hne
        · exact absurd rfl hnr
        · by_cases hi : i = i₀
          · subst hi
            exact Or.inl ⟨some u, (extCompleteMaryTree m h).subset_powerDomClosure _ hxS, rfl⟩
          · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
              ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, some u, Set.mem_univ _, rfl⟩⟩)
      · have hne : v ≠ none := fun h ↦ hnone (h ▸ hvS)
        have hnr : v ≠ some (completeMaryRoot m (h + 1)) := fun h ↦ hroot (h ▸ hvS)
        rcases v with _ | (_ | ⟨i, u⟩)
        · exact absurd rfl hne
        · exact absurd rfl hnr
        · obtain ⟨y, rfl⟩ := extMarySubtreeEmbed_isolated_stem m h i (some u) (by simp) x hadj
          by_cases hi : i = i₀
          · subst hi
            exact Or.inl ⟨y, (extCompleteMaryTree m h).setClosedNeighborSet_subset_powerDomClosure _
              (((extCompleteMaryTree m h).mem_setClosedNeighborSet _ y).mpr
                (Or.inr ⟨some u, hvS, (extMarySubtreeEmbed m h i).map_adj_iff.mp hadj⟩)), rfl⟩
          · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
              ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, y, Set.mem_univ _, rfl⟩⟩)
    · refine Set.Subset.antisymm ?_ (G.subset_zeroForcingStep A)
      rintro x (hx | ⟨u, huA, hxA, hadj, huniq⟩)
      · exact hx
      · exfalso
        have hroot_abs : ∀ {w} (_hw_uniq : ∀ y, G.Adj w y → y ∉ A → y = x),
            w = some (completeMaryRoot m (h + 1)) → False := fun hw_uniq hw ↦ by
          subst hw
          exact absurd_zeroForces_pair (x := x) (Option.some_ne_none _).symm
            ((extCompleteMaryTree_adj_some_none m (h + 1) _).mpr rfl)
            ((extCompleteMaryTree_adj_some_some m (h + 1) _ _).mpr
              ((completeMaryTree_adj_root_child m h i₀ _).mpr rfl))
            hnone_notA hrc_notA hw_uniq
        rcases huA with ⟨u₀, hu₀, rfl⟩ | huJ
        · cases u₀ with
          | none => exact hroot_abs huniq rfl
          | some u' =>
            refine absurd_zeroForces_subtree (extMarySubtreeEmbed m h i₀)
              (extMarySubtreeEmbed_isolated_stem m h i₀)
              ((extCompleteMaryTree m h).zeroForcingStep_powerDomClosure _) hu₀ (by simp) hadj
              huniq (fun y hy ↦ Or.inl ⟨y, hy, rfl⟩) hxA fun w₀ hw₀ hwnot ↦ ?_
            have hw₀_ne : w₀ ≠ none := fun h ↦ hi₀_root ((by
              rw [h, extCompleteMaryTree_adj_some_none] at hw₀; exact hw₀) ▸ hu₀)
            obtain ⟨v₀, rfl⟩ := Option.ne_none_iff_exists'.mp hw₀_ne
            rintro (⟨y, hy, hyEq⟩ | hJ)
            · exact hwnot ((extMarySubtreeEmbed m h i₀).injective hyEq ▸ hy)
            · obtain ⟨j, hj, y, _, hyEq⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hJ
              exact extMarySubtreeEmbed_some_notMem_other (Finset.ne_of_mem_erase hj).symm
                v₀ _ ⟨y, Set.mem_univ y, hyEq⟩
        · obtain ⟨j, hj, u₀, _, rfl⟩ := by simpa only [Set.mem_iUnion, exists_prop] using huJ
          cases u₀ with
          | none => exact hroot_abs huniq rfl
          | some u' =>
            obtain ⟨x₀, rfl⟩ := extMarySubtreeEmbed_isolated_stem m h j (some u') (by simp) x hadj
            cases x₀ with
            | none => exact hxA (by simpa using hr_memA)
            | some v' => exact hxA (Or.inr (Set.mem_iUnion.mpr
                ⟨j, Set.mem_iUnion.mpr ⟨hj, some v', Set.mem_univ _, rfl⟩⟩))
    · refine Set.union_subset
        (image_powerDomClosure_subset_of_isolatingStem (extMarySubtreeEmbed m h i₀) none
          (extMarySubtreeEmbed_isolated_stem m h i₀) (extCompleteMaryTree_stem_adj_unique m h)
          (Set.image_preimage_subset _ S))
        (Set.iUnion₂_subset fun j hj ↦ ?_)
      have hcl_j := image_powerDomClosure_subset_of_isolatingStem (extMarySubtreeEmbed m h j) none
        (extMarySubtreeEmbed_isolated_stem m h j) (extCompleteMaryTree_stem_adj_unique m h)
        (Set.image_preimage_subset _ S)
      rwa [(isPowerDominatingSet_iff _ _).mp
        (hother j (Finset.ne_of_mem_erase hj)).isPowerDominatingSet] at hcl_j
  have hsdiff : G.closedNeighborSet (some (completeMaryRoot m (h + 1))) \ G.powerDomClosure S =
      {none, some (completeMaryRootChild m (Nat.succ_pos h) i₀)} := by
    rw [hcl]
    dsimp only [G]
    ext x
    simp only [Set.mem_sdiff, mem_closedNeighborSet_extCompleteMaryRoot_succ,
      Set.mem_insert_iff, Set.mem_singleton_iff, completeMaryRootChild_succ]
    constructor
    · rintro ⟨(rfl | rfl | ⟨i, rfl⟩), hnot⟩
      · exact Or.inl rfl
      · exact absurd hr_memA hnot
      · by_cases hi : i = i₀
        · subst hi; exact Or.inr rfl
        · exact False.elim (hnot (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
            ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩,
              some (completeMaryRoot m h), Set.mem_univ _, rfl⟩⟩)))
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hnone_notA⟩
      · exact ⟨Or.inr (Or.inr ⟨i₀, rfl⟩), hrc_notA⟩
  have hnpds : ¬ G.IsPowerDominatingSet S := fun hpds ↦ hnone_notA <| by
    rw [← hcl, (isPowerDominatingSet_iff _ _).mp hpds]; exact Set.mem_univ _
  have hpds_ins : G.IsPowerDominatingSet (insert none S) := by
    have hnone_cl : none ∈ G.powerDomClosure (insert none S) :=
      G.subset_powerDomClosure _ (Set.mem_insert _ _)
    have hsub_other : ∀ j : Fin m, j ≠ i₀ →
        extMarySubtreeEmbed m h j '' Set.univ ⊆ G.powerDomClosure (insert none S) := fun j hj ↦
      Set.Subset.trans (fun _ hx ↦ by
        rw [hcl]
        exact Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
          ⟨Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, hx⟩⟩))
        (G.powerDomClosure_mono (Set.subset_insert none S))
    have hr_cl : some (completeMaryRoot m (h + 1)) ∈ G.powerDomClosure (insert none S) :=
      hsub_other j₀ hj₀ ⟨none, Set.mem_univ _, rfl⟩
    have hrc_i₀ : extMarySubtreeEmbed m h i₀ (some (completeMaryRoot m h)) ∈
        G.powerDomClosure (insert none S) := by
      by_contra hnot
      have hzf : G.ZeroForces (G.powerDomClosure (insert none S))
          (some (completeMaryRoot m (h + 1)))
          (extMarySubtreeEmbed m h i₀ (some (completeMaryRoot m h))) := by
        refine ⟨hr_cl, hnot, (extCompleteMaryTree_adj_some_some m (h + 1) _ _).mpr
            ((completeMaryTree_adj_root_child m h i₀ _).mpr rfl), fun w hw hwnot ↦ ?_⟩
        have hmem := (G.mem_closedNeighborSet _ _).mpr (Or.inr hw)
        rw [mem_closedNeighborSet_extCompleteMaryRoot_succ] at hmem
        rcases hmem with rfl | rfl | ⟨j, rfl⟩
        · exact absurd hnone_cl hwnot
        · exact absurd hr_cl hwnot
        · by_cases hj : j = i₀
          · subst hj; rfl
          · exact absurd (hsub_other j hj ⟨some (completeMaryRoot m h), Set.mem_univ _, rfl⟩) hwnot
      have hst : extMarySubtreeEmbed m h i₀ (some (completeMaryRoot m h)) ∈
          G.zeroForcingStep (G.powerDomClosure (insert none S)) := Or.inr ⟨_, hzf⟩
      rw [G.zeroForcingStep_powerDomClosure] at hst
      exact hnot hst
    refine isPowerDominatingSet_extSucc_of_closed hnone_cl hr_cl (fun i ↦ ?_) fun i ↦ ?_
    · by_cases hi : i = i₀
      · subst hi; exact hrc_i₀
      · exact hsub_other i hi ⟨some (completeMaryRoot m h), Set.mem_univ _, rfl⟩
    · have hpre : insert none ((extMarySubtreeEmbed m h i) ⁻¹' insert none S) =
          insert none ((extMarySubtreeEmbed m h i) ⁻¹' S) := by
        ext x; cases x <;> simp
      rw [hpre]
      by_cases hi : i = i₀
      · subst hi; exact hi₀_type.isPowerDominatingSet_insert
      · exact (hother i hi).isPowerDominatingSet_insert
  exact ⟨⟨hnone, hnpds, hpds_ins⟩, hsdiff⟩

private lemma isTypeII_extSucc_of_forall_isTypeII {m h : ℕ}
    {S : Set (Option (CompleteMaryVert m (h + 1)))}
    (hnone : none ∉ S) (hroot : some (completeMaryRoot m (h + 1)) ∉ S)
    (hall : ∀ i : Fin m, IsTypeII m h ((extMarySubtreeEmbed m h i) ⁻¹' S))
    (hobs : ∀ i : Fin m, some (completeMaryRoot m h) ∈
      (extCompleteMaryTree m h).powerDomClosure ((extMarySubtreeEmbed m h i) ⁻¹' S)) :
    IsTypeII m (h + 1) S ∧
      (extCompleteMaryTree m (h + 1)).closedNeighborSet (some (completeMaryRoot m (h + 1))) \
        (extCompleteMaryTree m (h + 1)).powerDomClosure S =
      {none, some (completeMaryRoot m (h + 1))} := by
  let G := extCompleteMaryTree m (h + 1)
  have hbr_none : ∀ i : Fin m, none ∉ (extCompleteMaryTree m h).powerDomClosure
      ((extMarySubtreeEmbed m h i) ⁻¹' S) := fun i ↦
    notMem_powerDomClosure_none_of_isTypeII (hall i)
  have hcl := powerDomClosure_extSucc_eq_biUnion hnone hroot hbr_none
  have hsdiff : G.closedNeighborSet (some (completeMaryRoot m (h + 1))) \ G.powerDomClosure S =
      {none, some (completeMaryRoot m (h + 1))} := by
    rw [hcl]
    dsimp only [G]
    ext x
    simp only [Set.mem_sdiff, mem_closedNeighborSet_extCompleteMaryRoot_succ, Set.mem_iUnion,
      Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨(rfl | rfl | ⟨i, rfl⟩), hnot⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd ⟨i, some (completeMaryRoot m h), hobs i, rfl⟩ hnot
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, ?_⟩
        rintro ⟨i, y, _, hy⟩
        cases y with
        | none => exact absurd hy (by simp)
        | some _ => exact absurd hy (by simp)
      · refine ⟨Or.inr (Or.inl rfl), ?_⟩
        rintro ⟨i, y, hy, hyEq⟩
        cases y with | none => exact hbr_none i hy | some _ => exact absurd hyEq (by simp)
  have hnpds : ¬ G.IsPowerDominatingSet S := fun hpds ↦ by
    have hmem : none ∈ G.closedNeighborSet (some (completeMaryRoot m (h + 1))) \
        G.powerDomClosure S := by
      rw [hsdiff]; simp
    exact hmem.2 (((isPowerDominatingSet_iff _ _).mp hpds) ▸ Set.mem_univ _)
  have hpds_ins : G.IsPowerDominatingSet (insert none S) :=
    isPowerDominatingSet_extSucc_of_closed (G.subset_powerDomClosure _ (Set.mem_insert _ _))
      (G.setClosedNeighborSet_subset_powerDomClosure _ ((G.mem_setClosedNeighborSet _ _).mpr
        (Or.inr ⟨none, Set.mem_insert _ _,
          (extCompleteMaryTree_adj_none_some m (h + 1) _).mpr rfl⟩)))
      (fun i ↦ G.powerDomClosure_mono (Set.subset_insert none S)
        (hcl ▸ Set.mem_iUnion.mpr ⟨i, some (completeMaryRoot m h), hobs i, rfl⟩))
      fun i ↦ by
        have hpre : insert none ((extMarySubtreeEmbed m h i) ⁻¹' insert none S) =
            insert none ((extMarySubtreeEmbed m h i) ⁻¹' S) := by
          ext x; cases x <;> simp
        rw [hpre]
        exact (hall i).isPowerDominatingSet_insert
  exact ⟨⟨hnone, hnpds, hpds_ins⟩, hsdiff⟩

private lemma closedNeighborSet_root_sdiff_powerDomClosure_inductive (m : ℕ) (hm : 2 ≤ m) :
    ∀ h : ℕ,
      (Even h → ∀ {S : Set (Option (CompleteMaryVert m h))}, IsTypeII m h S →
        (extCompleteMaryTree m h).closedNeighborSet (some (completeMaryRoot m h)) \
          (extCompleteMaryTree m h).powerDomClosure S =
        {none, some (completeMaryRoot m h)}) ∧
      (∀ hh : 1 ≤ h, Odd h → ∀ {S : Set (Option (CompleteMaryVert m h))}, IsTypeII m h S →
        ∃! i : Fin m,
          (extCompleteMaryTree m h).closedNeighborSet (some (completeMaryRoot m h)) \
            (extCompleteMaryTree m h).powerDomClosure S =
          {none, some (completeMaryRootChild m hh i)})
  | 0 => by
    refine ⟨fun _ S hS ↦ ?_, fun hh _ _ _ ↦ absurd hh (Nat.not_succ_le_zero 0)⟩
    rw [isTypeII_zero_iff] at hS
    subst hS
    rw [powerDomClosure_empty, Set.sdiff_empty]
    ext x
    cases x with
    | none => simp [mem_closedNeighborSet, extCompleteMaryTree_adj_some_none]
    | some v =>
      have hv : v = completeMaryRoot m 0 :=
        (completeMaryZeroEquiv m).injective (Subsingleton.elim _ _)
      subst hv
      simp [mem_closedNeighborSet]
  | h + 1 => by
    have ih := closedNeighborSet_root_sdiff_powerDomClosure_inductive m hm h
    constructor
    · intro heven S hS
      have hodd : Odd h := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      have hh : 1 ≤ h := hodd.pos
      have hnone := hS.notMem_none
      have hroot := hS.notMem_root
      have hbr_type : ∀ i : Fin m, IsTypeI m h ((extMarySubtreeEmbed m h i) ⁻¹' S) ∨
          IsTypeII m h ((extMarySubtreeEmbed m h i) ⁻¹' S) := fun i ↦
        (isTypeI_or_isTypeII_iff_pds_insert m h (fun hm' ↦ hroot (by simpa using hm'))).mpr
          (isPowerDominatingSet_extSubtree_of_ext m h hS.isPowerDominatingSet_insert i)
      have hobs_typeII : ∀ i : Fin m, IsTypeII m h ((extMarySubtreeEmbed m h i) ⁻¹' S) →
          some (completeMaryRoot m h) ∈ (extCompleteMaryTree m h).powerDomClosure
            ((extMarySubtreeEmbed m h i) ⁻¹' S) := fun i hiII ↦ by
        obtain ⟨j, hj, _⟩ := ih.2 hh hodd hiII
        have hnot : some (completeMaryRoot m h) ∉
            (extCompleteMaryTree m h).closedNeighborSet (some (completeMaryRoot m h)) \
              (extCompleteMaryTree m h).powerDomClosure ((extMarySubtreeEmbed m h i) ⁻¹' S) := by
          rw [hj]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, Option.some.injEq,
            false_or]
          exact (completeMaryRootChild_ne_root m hh j).symm
        by_contra hnot_cl
        exact hnot ⟨(extCompleteMaryTree m h).self_mem_closedNeighborSet _, hnot_cl⟩
      have hall : ∀ i : Fin m, IsTypeII m h ((extMarySubtreeEmbed m h i) ⁻¹' S) := fun i ↦ by
        rcases hbr_type i with hiI | hiII
        · exact False.elim (hS.not_isPowerDominatingSet
            (isPowerDominatingSet_extSucc_of_root_notMem_of_exists_typeI hiI fun j ↦
              (hbr_type j).imp id fun hjII ↦ ⟨hjII, hobs_typeII j hjII⟩))
        · exact hiII
      exact (isTypeII_extSucc_of_forall_isTypeII hnone hroot hall fun i ↦
        hobs_typeII i (hall i)).2
    · intro hh hodd S hS
      have heven : Even h := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have hnone := hS.notMem_none
      have hroot := hS.notMem_root
      have hbr_type : ∀ i : Fin m, IsTypeI m h ((extMarySubtreeEmbed m h i) ⁻¹' S) ∨
          IsTypeII m h ((extMarySubtreeEmbed m h i) ⁻¹' S) := fun i ↦
        (isTypeI_or_isTypeII_iff_pds_insert m h (fun hm' ↦ hroot (by simpa using hm'))).mpr
          (isPowerDominatingSet_extSubtree_of_ext m h hS.isPowerDominatingSet_insert i)
      have hnot_obs_typeII : ∀ i : Fin m, IsTypeII m h ((extMarySubtreeEmbed m h i) ⁻¹' S) →
          some (completeMaryRoot m h) ∉ (extCompleteMaryTree m h).powerDomClosure
            ((extMarySubtreeEmbed m h i) ⁻¹' S) := fun i hiII ↦ by
        have hmem : some (completeMaryRoot m h) ∈
            (extCompleteMaryTree m h).closedNeighborSet (some (completeMaryRoot m h)) \
              (extCompleteMaryTree m h).powerDomClosure ((extMarySubtreeEmbed m h i) ⁻¹' S) := by
          rw [ih.1 heven hiII]; simp
        exact hmem.2
      classical
      let I : Finset (Fin m) :=
        Finset.univ.filter fun i : Fin m ↦ IsTypeII m h ((extMarySubtreeEmbed m h i) ⁻¹' S)
      have hI_le : ¬ 2 ≤ I.card := fun h2 ↦
        not_isPowerDominatingSet_extSucc_of_two_root_unobserved hnone hroot I h2
          (fun i hi ↦ hnot_obs_typeII i (Finset.mem_filter.mp hi).2) hS.isPowerDominatingSet_insert
      have hI_ne : I.card ≠ 0 := fun h0 ↦ by
        have hIemp := Finset.card_eq_zero.mp h0
        have hallI : ∀ i : Fin m, IsTypeI m h ((extMarySubtreeEmbed m h i) ⁻¹' S) := fun i ↦
          (hbr_type i).resolve_right fun hiII ↦ by
            have hm' : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiII⟩
            rw [hIemp] at hm'; exact Finset.notMem_empty i hm'
        exact hS.not_isPowerDominatingSet
          (isPowerDominatingSet_extSucc_of_root_notMem_of_exists_typeI (hallI ⟨0, by omega⟩)
            fun j ↦ Or.inl (hallI j))
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by omega : I.card = 1)
      have hi₀_mem : i₀ ∈ I := hi₀ ▸ Finset.mem_singleton_self i₀
      have hi₀_type : IsTypeII m h ((extMarySubtreeEmbed m h i₀) ⁻¹' S) :=
        (Finset.mem_filter.mp hi₀_mem).2
      have hother : ∀ j : Fin m, j ≠ i₀ → IsTypeI m h ((extMarySubtreeEmbed m h j) ⁻¹' S) :=
        fun j hj ↦ (hbr_type j).resolve_right fun hjII ↦ by
          have hm' : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjII⟩
          rw [hi₀] at hm'; exact hj (Finset.mem_singleton.mp hm')
      have hres := (isTypeII_extSucc_of_unique_unobserved hm hnone hroot i₀ hi₀_type
        (hnot_obs_typeII i₀ hi₀_type) hother).2
      refine ⟨i₀, hres, fun j hj ↦ ?_⟩
      have hmem : some (completeMaryRootChild m hh i₀) ∈
          ({none, some (completeMaryRootChild m hh j)} :
            Set (Option (CompleteMaryVert m (h + 1)))) := by rw [← hj, hres]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, Option.some.injEq,
        completeMaryRootChild_inj m hh, false_or] at hmem
      exact hmem.symm

/-- For `2 ≤ m`, `1 ≤ h` odd, and `S` Type II on `extCompleteMaryTree m h`, the unobserved part
of the closed neighborhood of the root equals `{none, some (completeMaryRootChild m hh i)}` for
a unique `i : Fin m`. -/
theorem closedNeighborSet_root_sdiff_powerDomClosure_odd (m : ℕ) (hm : 2 ≤ m) {h : ℕ}
    (hh : 1 ≤ h) (hodd : Odd h) {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeII m h S) :
    ∃! i : Fin m, (extCompleteMaryTree m h).closedNeighborSet (some (completeMaryRoot m h)) \
        (extCompleteMaryTree m h).powerDomClosure S =
      {none, some (completeMaryRootChild m hh i)} :=
  (closedNeighborSet_root_sdiff_powerDomClosure_inductive m hm h).2 hh hodd hS

/-- Non-unique existential form of `closedNeighborSet_root_sdiff_powerDomClosure_odd`. -/
theorem exists_closedNeighborSet_root_sdiff_powerDomClosure_odd (m : ℕ) (hm : 2 ≤ m) {h : ℕ}
    (hh : 1 ≤ h) (hodd : Odd h) {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeII m h S) :
    ∃ i : Fin m, (extCompleteMaryTree m h).closedNeighborSet (some (completeMaryRoot m h)) \
        (extCompleteMaryTree m h).powerDomClosure S =
      {none, some (completeMaryRootChild m hh i)} :=
  (closedNeighborSet_root_sdiff_powerDomClosure_odd m hm hh hodd hS).exists

/-- For `2 ≤ m`, `1 ≤ h` even, and `S` Type II on `extCompleteMaryTree m h`, the unobserved part
of the closed neighborhood of the root equals `{none, some (completeMaryRoot m h)}`. -/
theorem closedNeighborSet_root_sdiff_powerDomClosure_even (m : ℕ) (hm : 2 ≤ m) {h : ℕ}
    (_hh : 1 ≤ h) (heven : Even h) {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeII m h S) :
    (extCompleteMaryTree m h).closedNeighborSet (some (completeMaryRoot m h)) \
        (extCompleteMaryTree m h).powerDomClosure S =
      {none, some (completeMaryRoot m h)} :=
  (closedNeighborSet_root_sdiff_powerDomClosure_inductive m hm h).1 heven hS

/-- When `2 ≤ m` and `h` is even, any Type II set `T` on `extCompleteMaryTree m h` leaves the root
`some (completeMaryRoot m h)` outside its power domination closure. -/
theorem notMem_powerDomClosure_root_of_isTypeII_even {m h : ℕ} (hm : 2 ≤ m)
    (heven : Even h) {T : Set (Option (CompleteMaryVert m h))} (hT : IsTypeII m h T) :
    some (completeMaryRoot m h) ∉ (extCompleteMaryTree m h).powerDomClosure T := by
  have hs := (closedNeighborSet_root_sdiff_powerDomClosure_inductive m hm h).1 heven hT
  have hm' : some (completeMaryRoot m h) ∈ (extCompleteMaryTree m h).closedNeighborSet
      (some (completeMaryRoot m h)) \ (extCompleteMaryTree m h).powerDomClosure T := by
    rw [hs]; simp
  exact hm'.2

/-- When `2 ≤ m` and `h` is odd, any Type II set `T` on `extCompleteMaryTree m h` already observes
its root `some (completeMaryRoot m h)`. -/
theorem mem_powerDomClosure_root_of_isTypeII_odd {m h : ℕ} (hm : 2 ≤ m)
    (hodd : Odd h) {T : Set (Option (CompleteMaryVert m h))} (hT : IsTypeII m h T) :
    some (completeMaryRoot m h) ∈ (extCompleteMaryTree m h).powerDomClosure T := by
  have hh : 1 ≤ h := hodd.pos
  obtain ⟨j, hj, _⟩ := closedNeighborSet_root_sdiff_powerDomClosure_odd m hm hh hodd hT
  have hnot : some (completeMaryRoot m h) ∉ (extCompleteMaryTree m h).closedNeighborSet
      (some (completeMaryRoot m h)) \ (extCompleteMaryTree m h).powerDomClosure T := by
    rw [hj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, Option.some.injEq,
      false_or]
    exact (completeMaryRootChild_ne_root m hh j).symm
  by_contra hnot_cl
  exact hnot ⟨(extCompleteMaryTree m h).self_mem_closedNeighborSet _, hnot_cl⟩

end LemmaFour

/-! ### 2. Counting Recurrences for $H_{m,h}^k$ and $E_{m,h}^k$ (Lemma 4) -/

section CountingRecurrence

private noncomputable def extTypeIIBranches {m h : ℕ}
    (S : Finset (Option (CompleteMaryVert m (h + 1)))) (hnone : none ∉ S) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun i ↦ IsTypeII m h
    (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
      Set (Option (CompleteMaryVert m h)))) (Classical.decPred _) Finset.univ

private lemma mem_extTypeIIBranches {m h : ℕ} {S : Finset (Option (CompleteMaryVert m (h + 1)))}
    {hnone : none ∉ S} {i : Fin m} :
    i ∈ extTypeIIBranches S hnone ↔ IsTypeII m h
      (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
        Set (Option (CompleteMaryVert m h))) := by
  simp [extTypeIIBranches]

private lemma extBranch_coe_eq_preimage_of_root_notMem {m h : ℕ}
    {S : Finset (Option (CompleteMaryVert m (h + 1)))} (hnone : none ∉ S)
    (hroot : some (completeMaryRoot m (h + 1)) ∉ S) (i : Fin m) :
    (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
      Set (Option (CompleteMaryVert m h))) = (extMarySubtreeEmbed m h i) ⁻¹' (S : Set _) := by
  rw [coe_finsetExtCompleteMaryNoStemSuccEquiv_snd]
  ext x; cases x with | none => simp [hroot] | some v => simp

private lemma insert_none_extBranch_coe_eq {m h : ℕ}
    {S : Finset (Option (CompleteMaryVert m (h + 1)))} (hnone : none ∉ S) (i : Fin m) :
    insert none ((extMarySubtreeEmbed m h i) ⁻¹' (S : Set _)) =
      insert none (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
        Set (Option (CompleteMaryVert m h))) := by
  rw [coe_finsetExtCompleteMaryNoStemSuccEquiv_snd]; ext x; cases x <;> simp

/-- For `2 ≤ m` and `1 ≤ h` odd, $H_{m,h}^k = \langle \mathcal{H}^1 \oplus \mathcal{E}^{m-1}
\rangle_{m,h-1}^k$. -/
theorem helpCount_odd (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (hodd : Odd h) (k : ℤ) :
    helpCount m h k = bracketSum m (h - 1) 1 k := by
  cases h with
  | zero => omega
  | succ h' =>
    have heven : Even h' := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
    rw [Nat.add_sub_cancel, helpCount_def, ← card_extSubtreeBracketFinsets m h' 1 k]
    congr 1; ext S
    simp only [mem_typeIIFinsets, mem_extSubtreeBracketFinsets]
    change _ ↔ ∃ hnone : none ∉ S, some (completeMaryRoot m (h' + 1)) ∉ S ∧ (S.card : ℤ) = k ∧
      _ ∧ (extTypeIIBranches S hnone).card = 1
    constructor
    · rintro ⟨hS, hc⟩
      have hnone := hS.notMem_none
      have hroot := hS.notMem_root
      have hbr := isTypeI_or_isTypeII_branch_of_ext m h' hnone hS.isPowerDominatingSet_insert
      have h2 : ¬ 2 ≤ (extTypeIIBranches S hnone).card := fun hle ↦
        not_isPowerDominatingSet_extSucc_of_two_root_unobserved hnone hroot _ hle
          (fun i hi ↦ notMem_powerDomClosure_root_of_isTypeII_even hm heven
            (by rw [← extBranch_coe_eq_preimage_of_root_notMem hnone hroot i]
                exact mem_extTypeIIBranches.mp hi))
          hS.isPowerDominatingSet_insert
      have h0 : (extTypeIIBranches S hnone).card ≠ 0 := fun heq ↦ by
        have hIemp := Finset.card_eq_zero.mp heq
        have hallI : ∀ i : Fin m, IsTypeI m h' ((extMarySubtreeEmbed m h' i) ⁻¹' (S : Set _)) :=
          fun i ↦ by
            rw [← extBranch_coe_eq_preimage_of_root_notMem hnone hroot i]
            exact (hbr i).resolve_right fun hiII ↦
              Finset.notMem_empty i (hIemp ▸ mem_extTypeIIBranches.mpr hiII)
        exact hS.not_isPowerDominatingSet
          (isPowerDominatingSet_extSucc_of_root_notMem_of_exists_typeI (hallI ⟨0, by omega⟩)
            fun j ↦ Or.inl (hallI j))
      exact ⟨hnone, hroot, hc, hbr, by omega⟩
    · rintro ⟨hnone, hroot, hc, hbr, hcard⟩
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
      have hi₀_type : IsTypeII m h' ((extMarySubtreeEmbed m h' i₀) ⁻¹' (S : Set _)) := by
        rw [← extBranch_coe_eq_preimage_of_root_notMem hnone hroot i₀]
        exact mem_extTypeIIBranches.mp (hi₀ ▸ Finset.mem_singleton_self i₀)
      have hother : ∀ j : Fin m, j ≠ i₀ →
          IsTypeI m h' ((extMarySubtreeEmbed m h' j) ⁻¹' (S : Set _)) := fun j hj ↦ by
        rw [← extBranch_coe_eq_preimage_of_root_notMem hnone hroot j]
        exact (hbr j).resolve_right fun hjII ↦
          hj (Finset.mem_singleton.mp (hi₀ ▸ mem_extTypeIIBranches.mpr hjII))
      exact ⟨(isTypeII_extSucc_of_unique_unobserved hm hnone hroot i₀ hi₀_type
        (notMem_powerDomClosure_root_of_isTypeII_even hm heven hi₀_type) hother).1, hc⟩

/-- For `2 ≤ m` and `1 ≤ h` even, $H_{m,h}^k = \langle \mathcal{H}^m \oplus \mathcal{E}^{0}
\rangle_{m,h-1}^k$. -/
theorem helpCount_even (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (heven : Even h) (k : ℤ) :
    helpCount m h k = bracketSum m (h - 1) m k := by
  cases h with
  | zero => omega
  | succ h' =>
    have hodd : Odd h' := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
    rw [Nat.add_sub_cancel, helpCount_def, ← card_extSubtreeBracketFinsets m h' m k]
    congr 1; ext S
    simp only [mem_typeIIFinsets, mem_extSubtreeBracketFinsets]
    change _ ↔ ∃ hnone : none ∉ S, some (completeMaryRoot m (h' + 1)) ∉ S ∧ (S.card : ℤ) = k ∧
      _ ∧ (extTypeIIBranches S hnone).card = m
    constructor
    · rintro ⟨hS, hc⟩
      have hnone := hS.notMem_none
      have hroot := hS.notMem_root
      have hbr := isTypeI_or_isTypeII_branch_of_ext m h' hnone hS.isPowerDominatingSet_insert
      have hallII : ∀ i : Fin m, i ∈ extTypeIIBranches S hnone := fun i ↦
        mem_extTypeIIBranches.mpr ((hbr i).resolve_left fun hiI ↦ hS.not_isPowerDominatingSet (by
          rw [extBranch_coe_eq_preimage_of_root_notMem hnone hroot i] at hiI
          refine isPowerDominatingSet_extSucc_of_root_notMem_of_exists_typeI hiI fun j ↦ ?_
          rw [← extBranch_coe_eq_preimage_of_root_notMem hnone hroot j]
          exact (hbr j).imp id fun hjII ↦ ⟨hjII, mem_powerDomClosure_root_of_isTypeII_odd hm hodd
            ((extBranch_coe_eq_preimage_of_root_notMem hnone hroot j) ▸ hjII)⟩))
      exact ⟨hnone, hroot, hc, hbr, by
        rw [Finset.eq_univ_iff_forall.mpr hallII, Finset.card_fin]⟩
    · rintro ⟨hnone, hroot, hc, _, hcard⟩
      have hfilt := Finset.eq_univ_of_card (extTypeIIBranches S hnone) (by simpa using hcard)
      have hallII : ∀ i : Fin m, IsTypeII m h' ((extMarySubtreeEmbed m h' i) ⁻¹' (S : Set _)) :=
        fun i ↦ by
          rw [← extBranch_coe_eq_preimage_of_root_notMem hnone hroot i]
          exact mem_extTypeIIBranches.mp (hfilt ▸ Finset.mem_univ i)
      exact ⟨(isTypeII_extSucc_of_forall_isTypeII hnone hroot hallII
        (fun i ↦ mem_powerDomClosure_root_of_isTypeII_odd hm hodd (hallII i))).1, hc⟩

/-- Combined inductive recurrence for $H_{m,h}^k$ (`2 ≤ m`, `1 ≤ h`). -/
theorem helpCount_recurrence (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (k : ℤ) :
    helpCount m h k =
      if Odd h then bracketSum m (h - 1) 1 k else bracketSum m (h - 1) m k := by
  split_ifs with hodd
  · exact helpCount_odd m hm hh hodd k
  · exact helpCount_even m hm hh (Nat.not_odd_iff_even.mp hodd) k

/-- For `2 ≤ m` and `1 ≤ h` odd,
$E_{m,h}^k = \langle \mathcal{H}^0 \oplus \mathcal{E}^m \rangle_{m,h-1}^k +
\sum_{\ell=0}^m \langle \mathcal{H}^\ell \oplus \mathcal{E}^{m-\ell} \rangle_{m,h-1}^{k-1}$. -/
theorem exitCount_odd (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (hodd : Odd h) (k : ℤ) :
    exitCount m h k =
      bracketSum m (h - 1) 0 k +
        ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l (k - 1) := by
  classical
  cases h with
  | zero => omega
  | succ h' =>
    have heven : Even h' := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
    rw [Nat.add_sub_cancel, exitCount_def]
    have hfin : typeIFinsets m (h' + 1) k = extSubtreeBracketFinsets m h' 0 k ∪
        (Finset.range (m + 1)).biUnion fun l ↦ extRootBracketFinsets m h' l k := by
      ext S
      simp only [mem_typeIFinsets, Finset.mem_union, mem_extSubtreeBracketFinsets,
        Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, mem_extRootBracketFinsets]
      constructor
      · rintro ⟨hS, hc⟩
        have hnone := hS.notMem_none
        have hbr := isTypeI_or_isTypeII_branch_of_ext m h' hnone hS.isPowerDominatingSet_insert
        by_cases hroot : some (completeMaryRoot m (h' + 1)) ∈ S
        · exact Or.inr ⟨(extTypeIIBranches S hnone).card,
            (Finset.card_filter_le _ _).trans_eq (by simp), hnone, hroot, hc, hbr, rfl⟩
        · left; refine ⟨hnone, hroot, hc, hbr, ?_⟩
          by_contra hne0
          by_cases h1 : (extTypeIIBranches S hnone).card = 1
          · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
            have hi₀_type : IsTypeII m h' ((extMarySubtreeEmbed m h' i₀) ⁻¹' (S : Set _)) := by
              rw [← extBranch_coe_eq_preimage_of_root_notMem hnone hroot i₀]
              exact mem_extTypeIIBranches.mp (hi₀ ▸ Finset.mem_singleton_self i₀)
            have hother : ∀ j, j ≠ i₀ →
                IsTypeI m h' ((extMarySubtreeEmbed m h' j) ⁻¹' (S : Set _)) := fun j hj ↦ by
              rw [← extBranch_coe_eq_preimage_of_root_notMem hnone hroot j]
              exact (hbr j).resolve_right fun hjII ↦
                hj (Finset.mem_singleton.mp (hi₀ ▸ mem_extTypeIIBranches.mpr hjII))
            exact hS.not_isTypeII (isTypeII_extSucc_of_unique_unobserved hm hnone hroot i₀ hi₀_type
              (notMem_powerDomClosure_root_of_isTypeII_even hm heven hi₀_type) hother).1
          · have h2 : 2 ≤ (extTypeIIBranches S hnone).card := by
              change (extTypeIIBranches S hnone).card ≠ 0 at hne0; omega
            exact not_isPowerDominatingSet_extSucc_of_two_root_unobserved hnone hroot _ h2
              (fun i hi ↦ notMem_powerDomClosure_root_of_isTypeII_even hm heven
                (by rw [← extBranch_coe_eq_preimage_of_root_notMem hnone hroot i]
                    exact mem_extTypeIIBranches.mp hi))
              hS.isPowerDominatingSet_insert
      · rintro (⟨hnone, hroot, hc, hbr, hzero⟩ | ⟨l, _, hnone, hroot, hc, hbr, _⟩)
        · have hIemp := Finset.card_eq_zero.mp hzero
          have hallI : ∀ i : Fin m, IsTypeI m h' ((extMarySubtreeEmbed m h' i) ⁻¹' (S : Set _)) :=
            fun i ↦ by
              rw [← extBranch_coe_eq_preimage_of_root_notMem hnone hroot i]
              exact (hbr i).resolve_right fun hiII ↦
                Finset.notMem_empty i (hIemp ▸ mem_extTypeIIBranches.mpr hiII)
          exact ⟨⟨hnone, isPowerDominatingSet_extSucc_of_root_notMem_of_exists_typeI
            (hallI ⟨0, by omega⟩) fun j ↦ Or.inl (hallI j)⟩, hc⟩
        · refine ⟨⟨hnone, isPowerDominatingSet_extSucc_of_root_mem hroot fun i ↦ ?_⟩, hc⟩
          rw [insert_none_extBranch_coe_eq hnone i]
          exact (hbr i).elim IsTypeI.isPowerDominatingSet_insert
            IsTypeII.isPowerDominatingSet_insert
    have hdisj : Disjoint (extSubtreeBracketFinsets m h' 0 k)
        ((Finset.range (m + 1)).biUnion fun l ↦ extRootBracketFinsets m h' l k) :=
      Finset.disjoint_left.mpr fun S hS hmem ↦ by
        obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp hmem
        exact Finset.disjoint_left.mp (disjoint_extSubtree_extRootBracketFinsets m h' 0 l k k) hS hl
    rw [hfin, Finset.card_union_of_disjoint hdisj,
      Finset.card_biUnion fun a _ b _ hab ↦
        pairwiseDisjoint_extRootBracketFinsets m h' k (Set.mem_univ a) (Set.mem_univ b) hab,
      card_extSubtreeBracketFinsets]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ card_extRootBracketFinsets m h' l k

/-- For `2 ≤ m` and `1 ≤ h` even,
$E_{m,h}^k = \sum_{\ell=0}^{m-1} \langle \mathcal{H}^\ell \oplus \mathcal{E}^{m-\ell}
\rangle_{m,h-1}^k + \sum_{\ell=0}^m \langle \mathcal{H}^\ell \oplus \mathcal{E}^{m-\ell}
\rangle_{m,h-1}^{k-1}$. -/
theorem exitCount_even (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (heven : Even h) (k : ℤ) :
    exitCount m h k =
      (∑ l ∈ Finset.range m, bracketSum m (h - 1) l k) +
        ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l (k - 1) := by
  classical
  cases h with
  | zero => omega
  | succ h' =>
    have hodd : Odd h' := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
    rw [Nat.add_sub_cancel, exitCount_def]
    have hfin : typeIFinsets m (h' + 1) k =
        ((Finset.range m).biUnion fun l ↦ extSubtreeBracketFinsets m h' l k) ∪
          ((Finset.range (m + 1)).biUnion fun l ↦ extRootBracketFinsets m h' l k) := by
      ext S
      simp only [mem_typeIFinsets, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
        Nat.lt_succ_iff, mem_extSubtreeBracketFinsets, mem_extRootBracketFinsets]
      constructor
      · rintro ⟨hS, hc⟩
        have hnone := hS.notMem_none
        have hbr := isTypeI_or_isTypeII_branch_of_ext m h' hnone hS.isPowerDominatingSet_insert
        by_cases hroot : some (completeMaryRoot m (h' + 1)) ∈ S
        · exact Or.inr ⟨(extTypeIIBranches S hnone).card,
            (Finset.card_filter_le _ _).trans_eq (by simp), hnone, hroot, hc, hbr, rfl⟩
        · have hle : (extTypeIIBranches S hnone).card ≤ m :=
            (Finset.card_filter_le _ _).trans_eq (by simp)
          have hlt : (extTypeIIBranches S hnone).card < m := lt_of_le_of_ne hle fun heq ↦ by
            have hfilt := Finset.eq_univ_of_card (extTypeIIBranches S hnone) (by simpa using heq)
            have hallII : ∀ i, IsTypeII m h' ((extMarySubtreeEmbed m h' i) ⁻¹' (S : Set _)) :=
              fun i ↦ by
                rw [← extBranch_coe_eq_preimage_of_root_notMem hnone hroot i]
                exact mem_extTypeIIBranches.mp (hfilt ▸ Finset.mem_univ i)
            exact hS.not_isTypeII (isTypeII_extSucc_of_forall_isTypeII hnone hroot hallII
              fun i ↦ mem_powerDomClosure_root_of_isTypeII_odd hm hodd (hallII i)).1
          exact Or.inl ⟨(extTypeIIBranches S hnone).card, hlt, hnone, hroot, hc, hbr, rfl⟩
      · rintro (⟨l, hl, hnone, hroot, hc, hbr, hcard⟩ | ⟨l, _, hnone, hroot, hc, hbr, _⟩)
        · have hne_univ : extTypeIIBranches S hnone ≠ Finset.univ := fun heq ↦ by
            have hcard' : (extTypeIIBranches S hnone).card = l := hcard
            rw [heq, Finset.card_fin] at hcard'; omega
          obtain ⟨k₀, _, hk₀⟩ := Finset.not_subset.mp fun hsub ↦
            hne_univ (Finset.eq_univ_iff_forall.mpr fun i ↦ hsub (Finset.mem_univ i))
          have hk₀_I : IsTypeI m h' ((extMarySubtreeEmbed m h' k₀) ⁻¹' (S : Set _)) := by
            rw [← extBranch_coe_eq_preimage_of_root_notMem hnone hroot k₀]
            exact (hbr k₀).resolve_right fun hII ↦ hk₀ (mem_extTypeIIBranches.mpr hII)
          refine ⟨⟨hnone, isPowerDominatingSet_extSucc_of_root_notMem_of_exists_typeI hk₀_I
            fun i ↦ ?_⟩, hc⟩
          rcases hbr i with hiI | hiII
          · exact Or.inl ((extBranch_coe_eq_preimage_of_root_notMem hnone hroot i) ▸ hiI)
          · have hiII' : IsTypeII m h' ((extMarySubtreeEmbed m h' i) ⁻¹' (S : Set _)) :=
              (extBranch_coe_eq_preimage_of_root_notMem hnone hroot i) ▸ hiII
            exact Or.inr ⟨hiII', mem_powerDomClosure_root_of_isTypeII_odd hm hodd hiII'⟩
        · refine ⟨⟨hnone, isPowerDominatingSet_extSucc_of_root_mem hroot fun i ↦ ?_⟩, hc⟩
          rw [insert_none_extBranch_coe_eq hnone i]
          exact (hbr i).elim IsTypeI.isPowerDominatingSet_insert
            IsTypeII.isPowerDominatingSet_insert
    have hdisj : Disjoint ((Finset.range m).biUnion fun l ↦ extSubtreeBracketFinsets m h' l k)
        ((Finset.range (m + 1)).biUnion fun l ↦ extRootBracketFinsets m h' l k) :=
      Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ by
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hS₁
        obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hS₂
        exact Finset.disjoint_left.mp
          (disjoint_extSubtree_extRootBracketFinsets m h' a b k k) ha hb
    rw [hfin, Finset.card_union_of_disjoint hdisj,
      Finset.card_biUnion fun a _ b _ hab ↦
        pairwiseDisjoint_extSubtreeBracketFinsets m h' k (Set.mem_univ a) (Set.mem_univ b) hab,
      Finset.card_biUnion fun a _ b _ hab ↦
        pairwiseDisjoint_extRootBracketFinsets m h' k (Set.mem_univ a) (Set.mem_univ b) hab]
    congr 1
    · exact Finset.sum_congr rfl fun l _ ↦ card_extSubtreeBracketFinsets m h' l k
    · exact Finset.sum_congr rfl fun l _ ↦ card_extRootBracketFinsets m h' l k

/-- Combined inductive recurrence for $E_{m,h}^k$ (`2 ≤ m`, `1 ≤ h`). -/
theorem exitCount_recurrence (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (k : ℤ) :
    exitCount m h k =
      if Odd h then
        bracketSum m (h - 1) 0 k + ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l (k - 1)
      else
        (∑ l ∈ Finset.range m, bracketSum m (h - 1) l k) +
          ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l (k - 1) := by
  split_ifs with hodd
  · exact exitCount_odd m hm hh hodd k
  · exact exitCount_even m hm hh (Nat.not_odd_iff_even.mp hodd) k

end CountingRecurrence

/-! ### 3. Height-2 Base Case Specialization (Lemma 3 and Corollary 2) -/

section HeightTwo

/-- Height-`2` specialization: for `2 ≤ m` and `S` Type II on `extCompleteMaryTree m 2`, the
unobserved portion of the closed neighborhood of the root equals
`{none, some (completeMaryRoot m 2)}`. -/
theorem closedNeighborSet_root_sdiff_powerDomClosure_two (m : ℕ) (hm : 2 ≤ m)
    {S : Set (Option (CompleteMaryVert m 2))} (hS : IsTypeII m 2 S) :
    (extCompleteMaryTree m 2).closedNeighborSet (some (completeMaryRoot m 2)) \
        (extCompleteMaryTree m 2).powerDomClosure S =
      {none, some (completeMaryRoot m 2)} :=
  closedNeighborSet_root_sdiff_powerDomClosure_even m hm (by decide) (by decide) hS

/-- Exact formula for $H_{m,2}^k$ (`2 ≤ m`). -/
theorem helpCount_two (m : ℕ) (hm : 2 ≤ m) (k : ℤ) :
    helpCount m 2 k = bracketSum m 1 m k :=
  helpCount_even m hm (by decide) (by decide) k

/-- Exact formula for $E_{m,2}^k$ (`2 ≤ m`). -/
theorem exitCount_two (m : ℕ) (hm : 2 ≤ m) (k : ℤ) :
    exitCount m 2 k =
      (∑ l ∈ Finset.range m, bracketSum m 1 l k) +
        ∑ l ∈ Finset.range (m + 1), bracketSum m 1 l (k - 1) :=
  exitCount_even m hm (by decide) (by decide) k

end HeightTwo

end Papers.arxiv_2201_09111
