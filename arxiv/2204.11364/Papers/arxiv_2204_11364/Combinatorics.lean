module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji,
   Giuseppe Caire, "On the Information Theoretic Secure Aggregation With Uncoded Groupwise
   Keys", arXiv:2204.11364, https://arxiv.org/abs/2204.11364, DOI:
   https://doi.org/10.1109/tit.2024.3422087. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11364.Defs

/-!
# Combinatorial Subset Counts and Active-Set Extensions

Exact cardinalities and subset-extension lemmas for `GroupSubset`, `UserKeySubset`, and
surviving user sets `ActiveFirstRoundSets` / `ActiveSecondRoundSets` supporting the converse
and achievability proofs of `arXiv:2204.11364`.

## Main declarations

- `card_groupSubset`, `groupSubset_nonempty`, `card_userKeySubset`, `card_nonUserKeySubset`,
  `exists_groupSubset_superset`, `exists_activeFirstRoundSet_mem_notMem`,
  `exists_activeFirstRoundSet_swap`, `card_userKeySubset_ge_two`,
  `exists_active_pair_of_disjoint_groupSubset`, `exists_active_pair_with_k`, `neededKeyCount_pos`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section II: $S$-monotonicity subset lift (`exists_groupSubset_superset`).
  - Appendix A: $\binom{K-1}{S-1} \ge 2$ and surviving-set
    constructions (`card_userKeySubset_ge_two`, `exists_active_pair_of_disjoint_groupSubset`,
    `exists_active_pair_with_k`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2204_11364

section Combinatorial

private def equivFinsetNe {K : ℕ} (k : Fin K) :
    Finset { j : Fin K // j ≠ k } ≃ { W : Finset (Fin K) // k ∉ W } where
  toFun s := ⟨s.map ⟨Subtype.val, Subtype.coe_injective⟩, by simp⟩
  invFun W := W.1.preimage Subtype.val Subtype.coe_injective.injOn
  left_inv s := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_preimage, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨a, _, ha, h⟩ ↦ by subst h; exact ha, fun h ↦ ⟨j, hj, h, rfl⟩⟩
  right_inv W := by
    ext j
    simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨a, _, ha, h⟩ ↦ h ▸ ha, fun hj ↦ ⟨j, fun h ↦ W.2 (h ▸ hj), hj, rfl⟩⟩

private lemma card_equivFinsetNe_symm {K : ℕ} (k : Fin K)
    (W : { W : Finset (Fin K) // k ∉ W }) :
    ((equivFinsetNe k).symm W).card = W.1.card := by
  have h : ((equivFinsetNe k) ((equivFinsetNe k).symm W)).1 = W.1 :=
    congrArg Subtype.val ((equivFinsetNe k).apply_symm_apply W)
  rw [← h]
  exact (Finset.card_map _).symm

/-- Cardinality of $\binom{[K]}{S}$ equals `Nat.choose K S`. -/
theorem card_groupSubset (K S : ℕ) :
    Fintype.card (GroupSubset K S) = Nat.choose K S := by
  classical
  let e : GroupSubset K S ≃ ↥((Finset.univ : Finset (Fin K)).powersetCard S) :=
    { toFun := fun V ↦ ⟨V.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, V.2⟩⟩
      invFun := fun V ↦ ⟨V.1, (Finset.mem_powersetCard.mp V.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Whenever `S ≤ K`, there exists at least one `S`-element subset of `Fin K`. -/
theorem groupSubset_nonempty {K S : ℕ} (hS : S ≤ K) :
    Nonempty (GroupSubset K S) := by
  obtain ⟨V, _, hV⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin K))) (by
    simpa using hS)
  exact ⟨⟨V, hV⟩⟩

/-- Every user `k : Fin K` belongs to exactly `Nat.choose (K - 1) (S - 1)` subsets of size `S`
when `1 ≤ S`. -/
theorem card_userKeySubset {K S : ℕ} (hS : 1 ≤ S) (k : Fin K) :
    Fintype.card (UserKeySubset K S k) = Nat.choose (K - 1) (S - 1) := by
  classical
  let e1 : UserKeySubset K S k ≃ { W : Finset (Fin K) // k ∉ W ∧ W.card = S - 1 } :=
    { toFun := fun V ↦
        ⟨V.1.1.erase k, Finset.notMem_erase k _, by rw [Finset.card_erase_of_mem V.2, V.1.2]⟩
      invFun := fun W ↦
        ⟨⟨insert k W.1, by rw [Finset.card_insert_of_notMem W.2.1, W.2.2, Nat.sub_add_cancel hS]⟩,
          Finset.mem_insert_self k _⟩
      left_inv := fun V ↦ Subtype.ext (Subtype.ext (Finset.insert_erase V.2))
      right_inv := fun W ↦ Subtype.ext (Finset.erase_insert W.2.1) }
  let e2 : { W : Finset (Fin K) // k ∉ W ∧ W.card = S - 1 } ≃
      { s : Finset { j : Fin K // j ≠ k } // s.card = S - 1 } :=
    { toFun := fun W ↦ ⟨(equivFinsetNe k).symm ⟨W.1, W.2.1⟩,
        (card_equivFinsetNe_symm k ⟨W.1, W.2.1⟩).trans W.2.2⟩
      invFun := fun s ↦ ⟨(equivFinsetNe k s.1).1, (equivFinsetNe k s.1).2, by
        simpa [equivFinsetNe] using s.2⟩
      left_inv := fun W ↦ by
        have h := congrArg Subtype.val ((equivFinsetNe k).apply_symm_apply ⟨W.1, W.2.1⟩)
        exact Subtype.ext h
      right_inv := fun s ↦ by
        exact Subtype.ext ((equivFinsetNe k).symm_apply_apply s.1) }
  let e3 : { s : Finset { j : Fin K // j ≠ k } // s.card = S - 1 } ≃
      ↥((Finset.univ : Finset { j : Fin K // j ≠ k }).powersetCard (S - 1)) :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_ne : Fintype.card { j : Fin K // j ≠ k } = K - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [Fintype.card_congr ((e1.trans e2).trans e3), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, hcard_ne]

/-- For each user `k : Fin K`, the number of `S`-subsets not containing `k` is
`Nat.choose (K - 1) S`. -/
theorem card_nonUserKeySubset {K S : ℕ} (k : Fin K) :
    Fintype.card { V : GroupSubset K S // k ∉ V.1 } = Nat.choose (K - 1) S := by
  classical
  let e1 : { V : GroupSubset K S // k ∉ V.1 } ≃
      { s : Finset { j : Fin K // j ≠ k } // s.card = S } :=
    { toFun := fun V ↦ ⟨(equivFinsetNe k).symm ⟨V.1.1, V.2⟩,
        (card_equivFinsetNe_symm k ⟨V.1.1, V.2⟩).trans V.1.2⟩
      invFun := fun s ↦ ⟨⟨(equivFinsetNe k s.1).1, by simpa [equivFinsetNe] using s.2⟩,
        (equivFinsetNe k s.1).2⟩
      left_inv := fun V ↦ by
        have h := congrArg Subtype.val ((equivFinsetNe k).apply_symm_apply ⟨V.1.1, V.2⟩)
        exact Subtype.ext (Subtype.ext h)
      right_inv := fun s ↦ by
        exact Subtype.ext ((equivFinsetNe k).symm_apply_apply s.1) }
  let e2 : { s : Finset { j : Fin K // j ≠ k } // s.card = S } ≃
      ↥((Finset.univ : Finset { j : Fin K // j ≠ k }).powersetCard S) :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_ne : Fintype.card { j : Fin K // j ≠ k } = K - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, hcard_ne]

/-- Any `S₂`-element subset `V₂ ⊆ Fin K` extends to an `S₁`-element subset `V₁ ⊇ V₂` whenever
`S₂ ≤ S₁ ≤ K`. -/
theorem exists_groupSubset_superset {K S₁ S₂ : ℕ} (hS : S₂ ≤ S₁) (hSK : S₁ ≤ K)
    (V₂ : GroupSubset K S₂) :
    ∃ V₁ : GroupSubset K S₁, V₂.1 ⊆ V₁.1 := by
  have hcomp : S₁ - S₂ ≤ (Finset.univ \ V₂.1).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      V₂.2]
    omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcomp
  have hdisj : Disjoint V₂.1 t := by
    rw [Finset.disjoint_right]
    intro x hxt hxV
    exact (Finset.mem_sdiff.mp (ht_sub hxt)).2 hxV
  refine ⟨⟨V₂.1 ∪ t, ?_⟩, Finset.subset_union_left⟩
  rw [Finset.card_union_of_disjoint hdisj, V₂.2, ht_card]
  omega

/-- Whenever `U ≤ K - 1`, any user `k : Fin K` can be dropped while keeping `U` active
first-round survivors. -/
theorem exists_activeFirstRoundSet_mem_notMem {K U : ℕ} (hU : U ≤ K - 1) (k : Fin K) :
    ∃ U₁ : ActiveFirstRoundSets K U, U₁.1.card = U ∧ k ∉ U₁.1 := by
  have hcard : U ≤ (Finset.univ.erase k : Finset (Fin K)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    exact hU
  obtain ⟨U₁, hsub, hU₁⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨⟨U₁, hU₁.ge⟩, hU₁, fun hk ↦ ?_⟩
  exact (Finset.mem_erase.mp (hsub hk)).1 rfl

/-- For `1 ≤ U ≤ K - 1`, there exist two `U`-element first-round survivor sets differing by one
element (`k₁` swapped for `k₀`). -/
theorem exists_activeFirstRoundSet_swap {K U : ℕ} (hU1 : 1 ≤ U) (hUK : U ≤ K - 1) :
    ∃ (U₁ U₁' : ActiveFirstRoundSets K U) (k₁ k₀ : Fin K),
      U₁.1.card = U ∧ U₁'.1.card = U ∧ k₁ ∈ U₁.1 ∧ k₀ ∉ U₁.1 ∧ k₁ ∉ U₁'.1 ∧ k₀ ∈ U₁'.1 ∧
        U₁'.1 = insert k₀ (U₁.1.erase k₁) := by
  have hU_le : U ≤ (Finset.univ : Finset (Fin K)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨U₁s, _, hU₁card⟩ := Finset.exists_subset_card_eq hU_le
  have hneU : U₁s.Nonempty := Finset.card_pos.mp (hU₁card ▸ hU1)
  obtain ⟨k₁, hk₁⟩ := hneU
  have hdiff_ne : (Finset.univ \ U₁s).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hU₁card]
    omega
  obtain ⟨k₀, hk₀⟩ := hdiff_ne
  rw [Finset.mem_sdiff] at hk₀
  have hk₀_not : k₀ ∉ U₁s := hk₀.2
  have hk₀_not_er : k₀ ∉ U₁s.erase k₁ := fun h ↦ hk₀_not (Finset.erase_subset _ _ h)
  let U₁'s : Finset (Fin K) := insert k₀ (U₁s.erase k₁)
  have hU₁'card : U₁'s.card = U := by
    dsimp [U₁'s]
    rw [Finset.card_insert_of_notMem hk₀_not_er, Finset.card_erase_of_mem hk₁, hU₁card]
    omega
  have hk₁_not' : k₁ ∉ U₁'s := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hk₀_not hk₁
    · exact (Finset.mem_erase.mp h).1 rfl
  exact ⟨⟨U₁s, hU₁card.ge⟩, ⟨U₁'s, hU₁'card.ge⟩, k₁, k₀, hU₁card, hU₁'card, hk₁, hk₀_not,
    hk₁_not', Finset.mem_insert_self _ _, rfl⟩

/-- When `1 ≤ U`, `2 ≤ S`, and `S ≤ K - U`, each user participates in at least two `S`-element
group keys: `Nat.choose (K - 1) (S - 1) ≥ 2`. -/
theorem card_userKeySubset_ge_two {K U S : ℕ} (hU : 1 ≤ U) (hS2 : 2 ≤ S) (hSKU : S ≤ K - U) :
    2 ≤ Nat.choose (K - 1) (S - 1) := by
  have hk : ∀ n j : ℕ, 1 ≤ j → j + 1 ≤ n → n ≤ Nat.choose n j := by
    intro n j hj1 hjn
    induction n generalizing j with
    | zero => omega
    | succ m ih =>
      rcases j with _ | j'
      · omega
      · rcases eq_or_lt_of_le (show 0 ≤ j' from Nat.zero_le _) with rfl | hj'pos
        · simp
        · rcases eq_or_lt_of_le hjn with hjm | hjm
          · have hj_eq : j' + 1 = m := by omega
            rw [hj_eq, Nat.choose_succ_self_right]
          · rw [Nat.choose_succ_succ]
            have hi1 := ih j'.succ (by omega) (by omega)
            have hi2 := ih j' hj'pos (by omega)
            omega
  exact le_trans (by omega) (hk (K - 1) (S - 1) (by omega) (by omega))

/-- For `S ≤ K - U` and `k ∈ V`, setting `U₂ = [K] \ V` and `U₁ = U₂ ∪ {k}` yields valid
surviving sets (`|U₁| ≥ |U₂| ≥ U`) isolating key `V`. -/
theorem exists_active_pair_of_disjoint_groupSubset {K U S : ℕ} (hS : S ≤ K - U)
    (V : GroupSubset K S) (k : Fin K) (hkV : k ∈ V.1) :
    ∃ (U₁ : ActiveFirstRoundSets K U) (U₂ : ActiveSecondRoundSets K U U₁),
      U₂.1 = Finset.univ \ V.1 ∧ U₁.1 = insert k U₂.1 ∧ k ∉ U₂.1 := by
  have hSpos : 1 ≤ S := V.2 ▸ Finset.card_pos.mpr ⟨k, hkV⟩
  let U₂s : Finset (Fin K) := Finset.univ \ V.1
  let U₁s : Finset (Fin K) := insert k U₂s
  have hU₂card : U ≤ U₂s.card := by
    dsimp [U₂s]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      V.2]
    omega
  have hkU₂ : k ∉ U₂s := fun h ↦ (Finset.mem_sdiff.mp h).2 hkV
  have hU₁card : U ≤ U₁s.card := hU₂card.trans (Finset.card_le_card (Finset.subset_insert _ _))
  refine ⟨⟨U₁s, hU₁card⟩, ⟨U₂s, Finset.subset_insert _ _, hU₂card⟩, rfl, rfl, hkU₂⟩

/-- Whenever `U + 1 ≤ K`, every user `k : Fin K` belongs to an `ActiveFirstRoundSets K U` `U₁`
such that `U₂ = U₁ \ {k}` still has cardinality `≥ U`. -/
theorem exists_active_pair_with_k {K U : ℕ} (hUK : U + 1 ≤ K) (k : Fin K) :
    ∃ (U₁ : ActiveFirstRoundSets K U) (U₂ : ActiveSecondRoundSets K U U₁),
      k ∈ U₁.1 ∧ U₂.1 = U₁.1.erase k := by
  have hU_le : U + 1 ≤ (Finset.univ : Finset (Fin K)).card := by
    simpa using hUK
  let U₁ : ActiveFirstRoundSets K U :=
    ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; omega⟩
  have hU₂ : U ≤ (Finset.univ.erase k : Finset (Fin K)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    omega
  exact ⟨U₁, ⟨Finset.univ.erase k, Finset.erase_subset _ _, hU₂⟩, Finset.mem_univ k, rfl⟩

/-- `neededKeyCount K U` is strictly positive whenever `1 ≤ U ≤ K - 1`. -/
theorem neededKeyCount_pos {K U : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) :
    0 < neededKeyCount K U := by
  rw [neededKeyCount_def]
  split_ifs
  · exact Nat.one_pos
  · omega
  · have hK2 : 2 ≤ K := by omega
    exact Nat.div_pos (by nlinarith) (by omega)
  · have hge : 0 ≤ K * (2 * U - K + 1) / 2 := Nat.zero_le _
    omega

end Combinatorial

end Papers.arxiv_2204_11364
