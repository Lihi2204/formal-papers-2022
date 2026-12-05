module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On
   Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs",
   arXiv:2204.08936, https://arxiv.org/abs/2204.08936, DOI: https://doi.org/10.37236/11199.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08936.NPatternContainment

import Mathlib.Tactic.Linarith

/-!
# Wilf-Equivalence Class 1 of N-Patterns: `2134`

Bijective enumeration, closed-form formula, ordinary generating function, and dihedral
symmetry-orbit corollaries for the N-pattern `nWord2134` (`{2134, 3421, 1243, 4312}`) from
Section 3 (Theorem 3.1, , lines 416–437; Table 1 Row 1) of Sergey Kitaev and
Artem Pyatkin, *On permutations avoiding partially ordered patterns defined by bipartite graphs*
(`arXiv:2204.08936`, `main.tex`), formalized under standard Lean
axioms.

## Main declarations

- `avoidCount_nWord2134_rec`, `avoidCount_nWord2134`, `avoidCount_nWord2134_rat`,
  `mul_avoidOgf_nWord2134`, `avoidOgf_nWord2134`: avoidance recurrence, closed form
  $(3^n - 2n + 3)/4$, and rational ordinary generating function for `2134`.
- `isWilfEquivalent_of_mem_nWordOrbit_nWord2134`, `avoidCount_of_mem_nWordOrbit_nWord2134`,
  `avoidOgf_of_mem_nWordOrbit_nWord2134`: orbit corollaries for `{2134, 3421, 1243, 4312}`.

## Source correspondence

Corresponds to Section 3 Theorem 3.1 (, , lines 416–437)
and Table 1 Row 1 of `main.tex` (`arXiv:2204.08936`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section Pattern2134

private noncomputable def b2134FinsetTwo (m : ℕ) : Finset (Equiv.Perm (Fin (m + 2))) := by
  classical
  exact ((nPattern nWord2134).avoidFinset (m + 2)).filter fun ω ↦
    1 < (ω 0).val ∧ (ω (Fin.last (m + 1))).val = 1

private noncomputable def b2134CountTwo (m : ℕ) : ℕ := (b2134FinsetTwo m).card

private lemma b2134CountTwo_zero : b2134CountTwo 0 = 0 := by
  classical
  unfold b2134CountTwo b2134FinsetTwo
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _ ⟨h0, _⟩; have := (ω 0).isLt; omega

private lemma avoids_nWord2134_insertPosVal_zero_le_one {m : ℕ} {v : Fin (m + 1)} (hv : v.val ≤ 1)
    {π : Equiv.Perm (Fin m)} (hπ : π.AvoidsPosetPattern (nPattern nWord2134)) :
    (Equiv.Perm.insertPosVal 0 v π).AvoidsPosetPattern (nPattern nWord2134) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord2134_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let ω := Equiv.Perm.insertPosVal 0 v π
  have hdel : (ω.deletePos 0).AvoidsPosetPattern (nPattern nWord2134) := by simpa [ω] using hπ
  by_cases hi0 : i₀ = 0
  · subst hi0
    have hw0 : (ω 0).val = v.val := congrArg Fin.val (Equiv.Perm.insertPosVal_self 0 v π)
    have hlt1 : (ω i₁).val < (ω 0).val := hc1
    have hlt2 : (ω i₂).val < (ω 0).val := hc2
    exact absurd (ω.injective (Fin.ext (by omega))) (ne_of_lt h12)
  · exact not_four_ne_zero_2134 hdel h01 h12 h23 hi0 hc1 hc2 hc3

private lemma avoids_nWord2134_insertPosVal_last_zero {m : ℕ} {π : Equiv.Perm (Fin m)}
    (hπ : π.AvoidsPosetPattern (nPattern nWord2134)) :
    (Equiv.Perm.insertPosVal (Fin.last m) 0 π).AvoidsPosetPattern (nPattern nWord2134) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord2134_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let ω := Equiv.Perm.insertPosVal (Fin.last m) 0 π
  have hdel : (ω.deletePos (Fin.last m)).AvoidsPosetPattern (nPattern nWord2134) := by
    simpa [ω] using hπ
  by_cases hi3 : i₃ = Fin.last m
  · subst hi3
    have hwl : ω (Fin.last m) = 0 := Equiv.Perm.insertPosVal_self (Fin.last m) 0 π
    change ω i₂ < ω (Fin.last m) at hc3; rw [hwl] at hc3; exact Fin.not_lt_zero _ hc3
  · exact not_four_ne_last_2134 hdel h01 h12 h23 hi3 hc1 hc2 hc3

private lemma card_avoidFinset_nWord2134_zero_eq_zero (m : ℕ) :
    (((nPattern nWord2134).avoidFinset (m + 1)).filter fun ω ↦ ω 0 = 0).card =
      (nPattern nWord2134).avoidCount m := by
  classical
  rw [avoidCount_def]
  exact card_eq_of_deletePos _ _ 0 0
    (fun ω hω ↦ by
      rw [Finset.mem_filter, mem_avoidFinset] at hω
      exact ⟨hω.2, mem_avoidFinset.mpr (hω.1.deletePos 0)⟩)
    (fun π hπ ↦ by
      rw [Finset.mem_filter, mem_avoidFinset]
      exact ⟨avoids_nWord2134_insertPosVal_zero_le_one (Nat.zero_le 1) (mem_avoidFinset.mp hπ),
        Equiv.Perm.insertPosVal_self 0 0 π⟩)

private lemma endpoint_le_one_of_avoids_nWord2134 {m : ℕ}
    {ω : Equiv.Perm (Fin (m + 2))} (hω : ω.AvoidsPosetPattern (nPattern nWord2134)) :
    (ω 0).val ≤ 1 ∨ (ω (Fin.last (m + 1))).val ≤ 1 := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, hl⟩
  let r₀ := ω.symm 0
  let r₁ := ω.symm ⟨1, by omega⟩
  have hr0_val : (ω r₀).val = 0 := by simp [r₀]
  have hr1_val : (ω r₁).val = 1 := by simp [r₁]
  have hr0_ne0 := symm_val_ne_of_val_ne ω 0 0 (show (ω 0).val ≠ 0 by omega)
  have hr0_nel := symm_val_ne_of_val_ne ω 0 (Fin.last (m + 1)) (show _ ≠ 0 by omega)
  have hr1_ne0 := symm_val_ne_of_val_ne ω ⟨1, by omega⟩ 0 (show (ω 0).val ≠ 1 by omega)
  have hr1_nel := symm_val_ne_of_val_ne ω ⟨1, by omega⟩ (Fin.last (m + 1)) (show _ ≠ 1 by omega)
  have := r₀.isLt; have := r₁.isLt
  have hne : r₀ ≠ r₁ := fun heq ↦ by rw [heq] at hr0_val; omega
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord2134_iff] at hω
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hω ⟨0, r₀, r₁, Fin.last (m + 1),
      Fin.lt_def.mpr (show 0 < r₀.val by change r₀.val ≠ 0 at hr0_ne0; omega), hlt,
      Fin.lt_def.mpr (show r₁.val < m + 1 by change r₁.val ≠ m + 1 at hr1_nel; omega),
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · exact hω ⟨0, r₁, r₀, Fin.last (m + 1),
      Fin.lt_def.mpr (show 0 < r₁.val by change r₁.val ≠ 0 at hr1_ne0; omega), hlt,
      Fin.lt_def.mpr (show r₀.val < m + 1 by change r₀.val ≠ m + 1 at hr0_nel; omega),
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private lemma avoidCount_nWord2134_eq_three_sub_add_b (m : ℕ) :
    ((nPattern nWord2134).avoidCount (m + 2) : ℤ) =
      3 * ((nPattern nWord2134).avoidCount (m + 1) : ℤ) -
        ((nPattern nWord2134).avoidCount m : ℤ) + (b2134CountTwo m : ℤ) := by
  classical
  let S := (nPattern nWord2134).avoidFinset (m + 2)
  have hpart := card_partition_four S
    (fun ω ↦ ω 0 = 0) (fun ω ↦ ω 0 = ⟨1, by omega⟩)
    (fun ω ↦ 1 < (ω 0).val ∧ ω (Fin.last (m + 1)) = 0)
    (fun ω ↦ 1 < (ω 0).val ∧ (ω (Fin.last (m + 1))).val = 1)
    (fun ω hω ↦ by
      rcases endpoint_le_one_of_avoids_nWord2134 (mem_avoidFinset.mp hω) with h0 | hl
      · exact (Nat.le_one_iff_eq_zero_or_eq_one.mp h0).elim (fun hz ↦ Or.inl (Fin.ext hz))
          (fun ho ↦ Or.inr (Or.inl (Fin.ext ho)))
      · by_cases h0 : (ω 0).val ≤ 1
        · exact (Nat.le_one_iff_eq_zero_or_eq_one.mp h0).elim (fun hz ↦ Or.inl (Fin.ext hz))
            (fun ho ↦ Or.inr (Or.inl (Fin.ext ho)))
        · exact (Nat.le_one_iff_eq_zero_or_eq_one.mp hl).elim
            (fun hz ↦ Or.inr (Or.inr (Or.inl ⟨by omega, Fin.ext hz⟩)))
            (fun ho ↦ Or.inr (Or.inr (Or.inr ⟨by omega, ho⟩))))
    (fun _ _ ⟨h1, h2⟩ ↦ by have := congrArg Fin.val (h1.symm.trans h2); simp at this)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; simp at h2)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; simp at h2)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; simp at h2)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; simp at h2)
    (fun _ _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ by rw [h1] at h2; simp at h2)
  have hc1 := card_avoidFinset_nWord2134_zero_eq_zero (m + 1)
  have hc2 : (S.filter fun ω ↦ ω 0 = ⟨1, by omega⟩).card =
      (nPattern nWord2134).avoidCount (m + 1) := by
    rw [avoidCount_def]
    exact card_eq_of_deletePos _ _ 0 ⟨1, by omega⟩
      (fun ω hω ↦ ⟨(Finset.mem_filter.mp hω).2,
        mem_avoidFinset.mpr ((mem_avoidFinset.mp (Finset.mem_filter.mp hω).1).deletePos 0)⟩)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord2134_insertPosVal_zero_le_one le_rfl (mem_avoidFinset.mp hπ)),
        Equiv.Perm.insertPosVal_self 0 _ π⟩)
  let T := ((nPattern nWord2134).avoidFinset (m + 1)).filter fun π ↦ π 0 ≠ 0
  have hc3 : (S.filter fun ω ↦ 1 < (ω 0).val ∧ ω (Fin.last (m + 1)) = 0).card = T.card := by
    refine card_eq_of_deletePos _ _ (Fin.last (m + 1)) 0 (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      refine ⟨hω.2.2, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        ((mem_avoidFinset.mp hω.1).deletePos _), fun h0 ↦ ?_⟩⟩
      have hs := Equiv.Perm.succAbove_deletePos ω (Fin.last (m + 1)) 0
      rw [hω.2.2, h0, Fin.succAbove_zero, Fin.succAbove_last] at hs
      have : (ω 0).val = 1 := by simpa using congrArg Fin.val hs.symm
      omega
    · rw [Finset.mem_filter, mem_avoidFinset] at hπ ⊢
      refine ⟨avoids_nWord2134_insertPosVal_last_zero hπ.1, ?_,
        Equiv.Perm.insertPosVal_self _ _ _⟩
      have hne : 0 < (π 0).val := Nat.pos_of_ne_zero fun hz ↦ hπ.2 (Fin.ext hz)
      have h0 := Equiv.Perm.insertPosVal_succAbove (Fin.last (m + 1)) 0 π 0
      rw [Fin.succAbove_last, Fin.succAbove_zero] at h0
      change 1 < (Equiv.Perm.insertPosVal _ _ _ ((0 : Fin (m + 1)).castSucc)).val
      rw [h0, Fin.val_succ]; omega
  have hT : T.card + (((nPattern nWord2134).avoidFinset (m + 1)).filter fun π ↦ π 0 = 0).card =
      (nPattern nWord2134).avoidCount (m + 1) := by
    rw [avoidCount_def]
    exact (card_partition_two ((nPattern nWord2134).avoidFinset (m + 1))
      (fun π ↦ π 0 ≠ 0) (fun π ↦ π 0 = 0)
      (fun π _ ↦ ne_or_eq (π 0) 0) (fun _ _ ⟨h1, h2⟩ ↦ h1 h2)).symm
  rw [card_avoidFinset_nWord2134_zero_eq_zero m] at hT
  have hc4 : (S.filter fun ω ↦ 1 < (ω 0).val ∧ (ω (Fin.last (m + 1))).val = 1).card =
      b2134CountTwo m := rfl
  have hS : S.card = (nPattern nWord2134).avoidCount (m + 2) := (avoidCount_def _ _).symm
  rw [hS, hc1, hc2, hc3, hc4] at hpart; omega

private lemma mem_b2134FinsetTwo_succ_cases {m : ℕ} {ω : Equiv.Perm (Fin (m + 3))}
    (hω : ω ∈ b2134FinsetTwo (m + 1)) :
    (ω 0).val = 2 ∨ (ω ⟨m + 1, by omega⟩).val = 2 := by
  classical
  unfold b2134FinsetTwo at hω
  rw [Finset.mem_filter, mem_avoidFinset] at hω
  rcases hω with ⟨hav, h0_gt, hl_eq⟩
  change (ω (Fin.last (m + 2))).val = 1 at hl_eq
  by_contra h; push Not at h; rcases h with ⟨h0_ne, hm_ne⟩
  let r₂ := ω.symm ⟨2, by omega⟩
  let r₀ := ω.symm 0
  have hr2_val : (ω r₂).val = 2 := by simp [r₂]
  have hr0_val : (ω r₀).val = 0 := by simp [r₀]
  have hr2_0 := symm_val_ne_of_val_ne ω ⟨2, by omega⟩ 0 (show (ω 0).val ≠ 2 from h0_ne)
  have hr2_m := symm_val_ne_of_val_ne ω ⟨2, by omega⟩ ⟨m + 1, by omega⟩ hm_ne
  have hr2_l := symm_val_ne_of_val_ne ω ⟨2, by omega⟩ (Fin.last (m + 2)) (show _ ≠ 2 by omega)
  have hr0_0 := symm_val_ne_of_val_ne ω 0 0 (show (ω 0).val ≠ 0 by omega)
  have hr0_l := symm_val_ne_of_val_ne ω 0 (Fin.last (m + 2)) (show _ ≠ 0 by omega)
  have := r₂.isLt; have := r₀.isLt
  change r₂.val ≠ 0 at hr2_0; change r₂.val ≠ m + 1 at hr2_m; change r₂.val ≠ m + 2 at hr2_l
  change r₀.val ≠ 0 at hr0_0; change r₀.val ≠ m + 2 at hr0_l
  have hne : r₂ ≠ r₀ := fun heq ↦ by rw [heq] at hr2_val; omega
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord2134_iff] at hav
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hav ⟨0, r₂, r₀, Fin.last (m + 2),
      Fin.lt_def.mpr (show 0 < r₂.val by omega), hlt,
      Fin.lt_def.mpr (show r₀.val < m + 2 by omega),
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · have hltv : r₀.val < r₂.val := hlt
    have hm_ne0 := val_ne_of_symm_val_ne ω 0 ⟨m + 1, by omega⟩ (show r₀.val ≠ m + 1 by omega)
    have hm_ne1 : (ω ⟨m + 1, by omega⟩).val ≠ 1 := fun ho ↦ by
      have := congrArg Fin.val (ω.injective (Fin.ext (ho.trans hl_eq.symm)))
      change m + 1 = m + 2 at this; omega
    change (ω ⟨m + 1, by omega⟩).val ≠ 0 at hm_ne0
    exact hav ⟨0, r₀, r₂, ⟨m + 1, by omega⟩,
      Fin.lt_def.mpr (show 0 < r₀.val by omega), hlt,
      Fin.lt_def.mpr (show r₂.val < m + 1 by omega),
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private lemma b2134CountTwo_rec (m : ℕ) :
    b2134CountTwo (m + 1) = 2 * b2134CountTwo m + (nPattern nWord2134).avoidCount m := by
  classical
  let B := b2134FinsetTwo (m + 1)
  have hpart := card_partition_two B
    (fun ω ↦ (ω 0).val = 2) (fun ω ↦ (ω ⟨m + 1, by omega⟩).val = 2)
    (fun _ hω ↦ mem_b2134FinsetTwo_succ_cases hω)
    (fun ω _ ⟨h1, h2⟩ ↦ by
      have : 0 = m + 1 := congrArg Fin.val (ω.injective (Fin.ext (h1.trans h2.symm))); omega)
  let L := ((nPattern nWord2134).avoidFinset (m + 2)).filter fun π ↦
    (π (Fin.last (m + 1))).val = 1
  have hc1 : (B.filter fun ω ↦ (ω 0).val = 2).card = L.card := by
    refine card_eq_of_deletePos _ _ 0 ⟨2, by omega⟩ (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      have hB := Finset.mem_filter.mp hω.1
      have hw0 : ω 0 = (⟨2, by omega⟩ : Fin (m + 3)) := Fin.ext hω.2
      refine ⟨hw0, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        ((mem_avoidFinset.mp hB.1).deletePos 0), ?_⟩⟩
      have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos ω 0 (Fin.last (m + 1)))
      have hlast : (0 : Fin (m + 3)).succAbove (Fin.last (m + 1)) = Fin.last (m + 2) := rfl
      rw [hw0, hlast, hB.2.2, val_succAbove] at hs; simp only at hs; split_ifs at hs <;> omega
    · rw [Finset.mem_filter, mem_avoidFinset] at hπ
      let ω := Equiv.Perm.insertPosVal 0 (⟨2, by omega⟩ : Fin (m + 3)) π
      have hω0 : (ω 0).val = 2 := congrArg Fin.val (Equiv.Perm.insertPosVal_self 0 _ π)
      have hωl : (ω (Fin.last (m + 2))).val = 1 := by
        have hs := congrArg Fin.val (Equiv.Perm.insertPosVal_succAbove 0
          (⟨2, by omega⟩ : Fin (m + 3)) π (Fin.last (m + 1)))
        have hlast : (0 : Fin (m + 3)).succAbove (Fin.last (m + 1)) = Fin.last (m + 2) := rfl
        rw [hlast, val_succAbove] at hs; change (ω (Fin.last (m + 2))).val = _ at hs
        simp only [hπ.2] at hs; split_ifs at hs <;> omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr ?_,
        show 1 < (ω 0).val by omega, hωl⟩, hω0⟩
      rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord2134_iff]
      rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
      have hdel : (ω.deletePos 0).AvoidsPosetPattern (nPattern nWord2134) := by simpa [ω] using hπ.1
      by_cases hi0 : i₀ = 0
      · subst hi0
        have hlt1 : (ω i₁).val < (ω 0).val := hc1; have hlt2 : (ω i₂).val < (ω 0).val := hc2
        have := i₃.isLt; have : i₁.val < i₂.val := h12; have : i₂.val < i₃.val := h23
        have hn1 : (ω i₁).val ≠ 1 := fun ho ↦ Fin.ne_of_val_ne (show i₁.val ≠ m + 2 by omega)
          (ω.injective (Fin.ext (ho.trans hωl.symm)))
        have hn2 : (ω i₂).val ≠ 1 := fun ho ↦ Fin.ne_of_val_ne (show i₂.val ≠ m + 2 by omega)
          (ω.injective (Fin.ext (ho.trans hωl.symm)))
        exact absurd (ω.injective (Fin.ext (by omega))) (ne_of_lt h12)
      · exact not_four_ne_zero_2134 hdel h01 h12 h23 hi0 hc1 hc2 hc3
  have hL : L.card = b2134CountTwo m + (nPattern nWord2134).avoidCount m := by
    have hLp := card_partition_two L (fun π ↦ 1 < (π 0).val) (fun π ↦ π 0 = 0)
      (fun π hπ ↦ by
        rw [Finset.mem_filter] at hπ
        by_cases hgt : 1 < (π 0).val
        · exact Or.inl hgt
        · have hne1 : (π 0).val ≠ 1 := fun ho ↦ by
            have : 0 = m + 1 := congrArg Fin.val (π.injective (Fin.ext (ho.trans hπ.2.symm))); omega
          exact Or.inr (Fin.ext (show (π 0).val = 0 by omega)))
      (fun _ _ ⟨h1, h2⟩ ↦ by rw [h2] at h1; simp at h1)
    have hLb : (L.filter fun π ↦ 1 < (π 0).val) = b2134FinsetTwo m := by
      ext π; simp only [L, b2134FinsetTwo, Finset.mem_filter]; tauto
    let M := ((nPattern nWord2134).avoidFinset (m + 1)).filter fun σ ↦ σ (Fin.last m) = 0
    have hLM : (L.filter fun π ↦ π 0 = 0).card = M.card := by
      refine card_eq_of_deletePos _ _ 0 0 (fun π hπ ↦ ?_) (fun σ hσ ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_filter] at hπ
        refine ⟨hπ.2, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
          ((mem_avoidFinset.mp hπ.1.1).deletePos 0), ?_⟩⟩
        have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos π 0 (Fin.last m))
        rw [hπ.2, Fin.succAbove_zero, Fin.succ_last, Fin.val_succ, hπ.1.2] at hs
        exact Fin.ext (show (π.deletePos 0 (Fin.last m)).val = 0 by omega)
      · rw [Finset.mem_filter, mem_avoidFinset] at hσ
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
          (avoids_nWord2134_insertPosVal_zero_le_one (Nat.zero_le 1) hσ.1), ?_⟩,
          Equiv.Perm.insertPosVal_self 0 0 σ⟩
        have hs := Equiv.Perm.insertPosVal_succAbove 0 (0 : Fin (m + 2)) σ (Fin.last m)
        rw [hσ.2, Fin.succAbove_zero, Fin.succ_last] at hs
        exact congrArg Fin.val hs
    have hMa : M.card = (nPattern nWord2134).avoidCount m := by
      rw [avoidCount_def]
      exact card_eq_of_deletePos _ _ (Fin.last m) 0
        (fun σ hσ ↦ ⟨(Finset.mem_filter.mp hσ).2,
          mem_avoidFinset.mpr ((mem_avoidFinset.mp (Finset.mem_filter.mp hσ).1).deletePos _)⟩)
        (fun τ hτ ↦ Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
          (avoids_nWord2134_insertPosVal_last_zero (mem_avoidFinset.mp hτ)),
          Equiv.Perm.insertPosVal_self _ _ _⟩)
    rw [hLp, hLb, hLM, hMa]; rfl
  have hc2 : (B.filter fun ω ↦ (ω ⟨m + 1, by omega⟩).val = 2).card = b2134CountTwo m := by
    refine card_eq_of_deletePos _ _ (Fin.last (m + 2)) ⟨1, by omega⟩
      (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      have hB := Finset.mem_filter.mp hω.1
      have hwl : ω (Fin.last (m + 2)) = ⟨1, by omega⟩ := Fin.ext hB.2.2
      have h0_ne2 : (ω 0).val ≠ 2 := fun h2 ↦ by
        have : 0 = m + 1 := congrArg Fin.val (ω.injective (Fin.ext (h2.trans hω.2.symm))); omega
      refine ⟨hwl, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        ((mem_avoidFinset.mp hB.1).deletePos _), ?_, ?_⟩⟩
      · have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos ω (Fin.last (m + 2)) 0)
        rw [hwl, Fin.succAbove_last, val_succAbove] at hs
        have h0v : (ω ((0 : Fin (m + 2)).castSucc)).val = (ω 0).val := rfl
        rw [h0v] at hs; simp only at hs; have := hB.2.1; split_ifs at hs <;> omega
      · have hs := congrArg Fin.val
          (Equiv.Perm.succAbove_deletePos ω (Fin.last (m + 2)) (Fin.last (m + 1)))
        rw [hwl, Fin.succAbove_last, val_succAbove] at hs
        have hmv : (ω ((Fin.last (m + 1)).castSucc)).val = (ω ⟨m + 1, by omega⟩).val := rfl
        rw [hmv, hω.2] at hs; simp only at hs; split_ifs at hs <;> omega
    · unfold b2134FinsetTwo at hπ
      rw [Finset.mem_filter, mem_avoidFinset] at hπ
      let ω := Equiv.Perm.insertPosVal (Fin.last (m + 2)) (⟨1, by omega⟩ : Fin (m + 3)) π
      have hωm : (ω ⟨m + 1, by omega⟩).val = 2 := by
        have hs := congrArg Fin.val (Equiv.Perm.insertPosVal_succAbove (Fin.last (m + 2))
          (⟨1, by omega⟩ : Fin (m + 3)) π (Fin.last (m + 1)))
        rw [Fin.succAbove_last, val_succAbove] at hs
        change (ω ⟨m + 1, by omega⟩).val = _ at hs
        simp only [hπ.2.2] at hs; split_ifs at hs <;> omega
      have hω0 : 2 < (ω 0).val := by
        have hs := congrArg Fin.val (Equiv.Perm.insertPosVal_succAbove (Fin.last (m + 2))
          (⟨1, by omega⟩ : Fin (m + 3)) π 0)
        rw [Fin.succAbove_last, val_succAbove] at hs
        change (ω 0).val = _ at hs; have := hπ.2.1; simp only at hs; split_ifs at hs <;> omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr ?_,
        show 1 < (ω 0).val by omega, congrArg Fin.val (Equiv.Perm.insertPosVal_self _ _ π)⟩, hωm⟩
      rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord2134_iff]
      rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
      have hdel : (ω.deletePos (Fin.last (m + 2))).AvoidsPosetPattern (nPattern nWord2134) := by
        simpa [ω] using hπ.1
      by_cases hi3 : i₃ = Fin.last (m + 2)
      · subst hi3
        have hwl : (ω (Fin.last (m + 2))).val = 1 :=
          congrArg Fin.val (Equiv.Perm.insertPosVal_self _ _ π)
        have : (ω i₂).val < (ω (Fin.last (m + 2))).val := hc3
        have hi2_zero : (ω i₂).val = 0 := by omega
        have hi2_ne_m1 : i₂.val ≠ m + 1 := fun hv ↦ by
          have heq : i₂ = ⟨m + 1, by omega⟩ := Fin.ext hv; rw [heq] at hi2_zero; omega
        have hi23v : i₂.val < m + 2 := Fin.lt_def.mp h23
        have hi2_lt : i₂ < ⟨m + 1, by omega⟩ := Fin.lt_def.mpr (show i₂.val < m + 1 by omega)
        have hlt_m : (⟨m + 1, by omega⟩ : Fin (m + 3)) < Fin.last (m + 2) :=
          Fin.lt_def.mpr (show m + 1 < m + 2 by omega)
        exact not_four_ne_2134 hdel h01 h12 hi2_lt
          (ne_of_lt (h01.trans (h12.trans (hi2_lt.trans hlt_m))))
          (ne_of_lt (h12.trans (hi2_lt.trans hlt_m))) (ne_of_lt (hi2_lt.trans hlt_m))
          (ne_of_lt hlt_m) hc1 hc2
          (Fin.lt_def.mpr (show (ω i₂).val < (ω ⟨m + 1, by omega⟩).val by omega))
      · exact not_four_ne_last_2134 hdel h01 h12 h23 hi3 hc1 hc2 hc3
  have hBcard : B.card = b2134CountTwo (m + 1) := rfl
  omega

private lemma b2134CountTwo_eq_avoidCount :
    ∀ m : ℕ, (b2134CountTwo m : ℤ) =
      ((nPattern nWord2134).avoidCount (m + 1) : ℤ) -
        2 * ((nPattern nWord2134).avoidCount m : ℤ) + 1
  | 0 => by simp [b2134CountTwo_zero]
  | k + 1 => by
    have ih := b2134CountTwo_eq_avoidCount k
    have ha := avoidCount_nWord2134_eq_three_sub_add_b k
    have hb := b2134CountTwo_rec k
    linarith

/-- Linear avoidance recurrence `a(n) = 4 a(n - 1) - 3 a(n - 2) + 1` (`n ≥ 2`) for the
N-pattern `nPattern nWord2134`. -/
theorem avoidCount_nWord2134_rec {n : ℕ} (hn : 2 ≤ n) :
    ((nPattern nWord2134).avoidCount n : ℤ) =
      4 * ((nPattern nWord2134).avoidCount (n - 1) : ℤ) -
        3 * ((nPattern nWord2134).avoidCount (n - 2) : ℤ) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  linarith [avoidCount_nWord2134_eq_three_sub_add_b m, b2134CountTwo_eq_avoidCount m]

/-- Closed-form avoidance count `a(n) = (3 ^ n + 3 - 2 * n) / 4` for `nPattern nWord2134`. -/
theorem avoidCount_nWord2134 (n : ℕ) :
    (nPattern nWord2134).avoidCount n = (3 ^ n + 3 - 2 * n) / 4 :=
  avoidCount_classOne (avoidCount_nPattern_one nWord2134) (fun _ hk ↦ avoidCount_nWord2134_rec hk) n

/-- Rational closed-form avoidance count `a(n) = (3 ^ n - 2 * n + 3) / 4` for
`nPattern nWord2134`. -/
theorem avoidCount_nWord2134_rat (n : ℕ) :
    ((nPattern nWord2134).avoidCount n : ℚ) = ((3 : ℚ) ^ n - 2 * (n : ℚ) + 3) / 4 :=
  avoidCount_classOne_rat (avoidCount_nPattern_one nWord2134)
    (fun _ hk ↦ avoidCount_nWord2134_rec hk) n

/-- Polynomial ordinary generating function identity
`(1 - 3 X) (1 - X)^2 A(X) = (1 - 2 X)^2` for `nPattern nWord2134`. -/
theorem mul_avoidOgf_nWord2134 :
    (1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2 * (nPattern nWord2134).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 :=
  mul_avoidOgf_classOne (avoidCount_nPattern_one nWord2134) (fun _ hk ↦ avoidCount_nWord2134_rec hk)

/-- Rational ordinary generating function `A(X) = (1 - 2 X)^2 * ((1 - 3 X) (1 - X)^2)⁻¹` for
`nPattern nWord2134`. -/
theorem avoidOgf_nWord2134 :
    (nPattern nWord2134).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 * ((1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2)⁻¹ :=
  avoidOgf_classOne (avoidCount_nPattern_one nWord2134) (fun _ hk ↦ avoidCount_nWord2134_rec hk)

/-- Every N-word in the dihedral orbit `{2134, 3421, 1243, 4312}` of `nWord2134` defines an
N-pattern Wilf-equivalent to `nPattern nWord2134`. -/
theorem isWilfEquivalent_of_mem_nWordOrbit_nWord2134 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord2134, nWord3421, nWord1243, nWord4312} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).IsWilfEquivalent (nPattern nWord2134) := by
  rw [← nWordOrbit_tableOne_rows.1] at hw
  exact isWilfEquivalent_of_mem_nWordOrbit hw

/-- Closed-form avoidance count `(3 ^ n + 3 - 2 * n) / 4` for every N-word in
`{2134, 3421, 1243, 4312}`. -/
theorem avoidCount_of_mem_nWordOrbit_nWord2134 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord2134, nWord3421, nWord1243, nWord4312} : Finset (Equiv.Perm (Fin 4))))
    (n : ℕ) :
    (nPattern w).avoidCount n = (3 ^ n + 3 - 2 * n) / 4 := by
  rw [(isWilfEquivalent_def _ _).mp (isWilfEquivalent_of_mem_nWordOrbit_nWord2134 hw) n,
    avoidCount_nWord2134]

/-- Rational ordinary generating function `(1 - 2 X)^2 * ((1 - 3 X) (1 - X)^2)⁻¹` for every
N-word in `{2134, 3421, 1243, 4312}`. -/
theorem avoidOgf_of_mem_nWordOrbit_nWord2134 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord2134, nWord3421, nWord1243, nWord4312} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 * ((1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2)⁻¹ := by
  rw [(isWilfEquivalent_iff_avoidOgf_eq _ _).mp
    (isWilfEquivalent_of_mem_nWordOrbit_nWord2134 hw), avoidOgf_nWord2134]

end Pattern2134

end Papers.arxiv_2204_08936
