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
# Wilf-Equivalence Class 3 of N-Patterns: `3142`

Bijective enumeration, four-term linear recurrence ($n \ge 4$), initial values, ordinary
generating function, and dihedral symmetry-orbit corollaries for the N-pattern `nPattern nWord3142`
(`{3142, 2413}`) from Section 3 (Theorem 3.8, , lines 1060–1092;
Table 1 Row 8) of Sergey Kitaev and Artem Pyatkin, *On permutations avoiding partially ordered
patterns defined by bipartite graphs* (`arXiv:2204.08936`,
`main.tex`), formalized under standard Lean axioms.

## Main declarations

- `avoidCount_nWord3142_le_three`, `avoidCount_nWord3142_rec`: exact initial counts $a(n) = n!$
  for $n \le 3$ and recurrence $a(n) = 3 a(n - 1) + a(n - 2) - a(n - 3)$ for $n \ge 4$.
- `avoidCount_nWord3142_init`, `mul_avoidOgf_nWord3142`, `avoidOgf_nWord3142`: initial counts
  $(1, 1, 2, 6, 19, 61)$, polynomial identity, and rational ordinary generating function
  $(1 - 2X - 2X^2) / (1 - 3X - X^2 + X^3)$ for `3142`.
- `isWilfEquivalent_of_mem_nWordOrbit_nWord3142`, `avoidCount_of_mem_nWordOrbit_nWord3142`,
  `avoidOgf_of_mem_nWordOrbit_nWord3142`: orbit corollaries for `{3142, 2413}`.

## Source correspondence

Corresponds to Section 3 Theorem 3.8 (, lines 1060–1092) and Table 1
Row 8 (, lines 809–840) of `main.tex`
(`arXiv:2204.08936`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section Pattern3142

private noncomputable def b3142Finset (k : ℕ) : Finset (Equiv.Perm (Fin (k + 2))) := by
  classical
  exact ((nPattern nWord3142).avoidFinset (k + 2)).filter fun ω ↦
    (ω (Fin.last (k + 1))).val < k ∧ ω ⟨k, by omega⟩ = Fin.last (k + 1)

private noncomputable def b3142Count (k : ℕ) : ℕ := (b3142Finset k).card

private lemma mem_b3142Finset {k : ℕ} {ω : Equiv.Perm (Fin (k + 2))} :
    ω ∈ b3142Finset k ↔
      ω.AvoidsPosetPattern (nPattern nWord3142) ∧
        (ω (Fin.last (k + 1))).val < k ∧ ω ⟨k, by omega⟩ = Fin.last (k + 1) := by
  classical
  simp [b3142Finset]

private noncomputable def c3142Finset (m : ℕ) : Finset (Equiv.Perm (Fin (m + 4))) := by
  classical
  exact ((nPattern nWord3142).avoidFinset (m + 4)).filter fun ω ↦
    (ω (Fin.last (m + 3))).val < m + 2 ∧ ω ⟨m + 2, by omega⟩ = ⟨m + 2, by omega⟩

private noncomputable def c3142Count (m : ℕ) : ℕ := (c3142Finset m).card

private lemma mem_c3142Finset {m : ℕ} {ω : Equiv.Perm (Fin (m + 4))} :
    ω ∈ c3142Finset m ↔
      ω.AvoidsPosetPattern (nPattern nWord3142) ∧
        (ω (Fin.last (m + 3))).val < m + 2 ∧ ω ⟨m + 2, by omega⟩ = ⟨m + 2, by omega⟩ := by
  classical
  simp [c3142Finset]

private lemma succAbove_penult_last (k : ℕ) :
    (⟨k, by omega⟩ : Fin (k + 2)).succAbove (Fin.last k) = Fin.last (k + 1) := by
  apply Fin.ext; rw [val_succAbove]; simp only [Fin.val_last]; split_ifs <;> omega

private lemma succAbove_last_penult (m : ℕ) :
    (Fin.last (m + 3)).succAbove (Fin.last (m + 2)) = (⟨m + 2, by omega⟩ : Fin (m + 4)) := by
  apply Fin.ext; rw [val_succAbove]; simp only [Fin.val_last]; split_ifs <;> omega

private lemma succAbove_m1_m1 (m : ℕ) :
    (⟨m + 1, by omega⟩ : Fin (m + 4)).succAbove ⟨m + 1, by omega⟩ =
      (⟨m + 2, by omega⟩ : Fin (m + 4)) := by
  apply Fin.ext; rw [val_succAbove]; simp only; split_ifs <;> omega

private lemma succAbove_m1_last (m : ℕ) :
    (⟨m + 1, by omega⟩ : Fin (m + 4)).succAbove (Fin.last (m + 2)) = Fin.last (m + 3) := by
  apply Fin.ext; rw [val_succAbove]; simp only [Fin.val_last]; split_ifs <;> omega

private lemma not_four_ne_3142 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))} {pos : Fin (m + 1)}
    (hav : (ω.deletePos pos).AvoidsPosetPattern (nPattern nWord3142))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ pos) (hne1 : j₁ ≠ pos) (hne2 : j₂ ≠ pos) (hne3 : j₃ ≠ pos)
    (hc1 : ω j₂ < ω j₀) (hc2 : ω j₃ < ω j₀) (hc3 : ω j₃ < ω j₁) : False := by
  have hw : nWord3142 0 = 2 ∧ nWord3142 1 = 0 ∧ nWord3142 2 = 3 ∧ nWord3142 3 = 1 := by decide
  exact not_four_ne_of_avoids_deletePos hav h01 h12 h23 hne0 hne1 hne2 hne3
    (by simpa [hw.1, hw.2.1]) (by simpa [hw.2.2.1, hw.2.1]) (by simpa [hw.2.2.1, hw.2.2.2])

private lemma not_four_ne_last_3142 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    (hav : (ω.deletePos (Fin.last m)).AvoidsPosetPattern (nPattern nWord3142))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne3 : j₃ ≠ Fin.last m)
    (hc1 : ω j₂ < ω j₀) (hc2 : ω j₃ < ω j₀) (hc3 : ω j₃ < ω j₁) : False := by
  have hlt3 : j₃ < Fin.last m := lt_of_le_of_ne (Fin.le_last j₃) hne3
  exact not_four_ne_3142 hav h01 h12 h23
    (_root_.ne_of_lt (h01.trans (h12.trans (h23.trans hlt3))))
    (_root_.ne_of_lt (h12.trans (h23.trans hlt3))) (_root_.ne_of_lt (h23.trans hlt3))
    hne3 hc1 hc2 hc3

private lemma insertPosVal_last_penult_m2 {m : ℕ} {σ : Equiv.Perm (Fin (m + 3))}
    (hlast : σ (Fin.last (m + 2)) = ⟨m + 1, by omega⟩) :
    Equiv.Perm.insertPosVal (Fin.last (m + 3)) ⟨m + 1, by omega⟩ σ ⟨m + 2, by omega⟩ =
      ⟨m + 2, by omega⟩ := by
  have hs := Equiv.Perm.insertPosVal_succAbove (Fin.last (m + 3))
    (⟨m + 1, by omega⟩ : Fin (m + 4)) σ (Fin.last (m + 2))
  rw [succAbove_last_penult, hlast] at hs
  apply Fin.ext; rw [hs, val_succAbove]; simp only; split_ifs <;> omega

private lemma insertPosVal_m1_last_m2 {m : ℕ} {π : Equiv.Perm (Fin (m + 3))}
    (hm1 : π ⟨m + 1, by omega⟩ = Fin.last (m + 2)) :
    Equiv.Perm.insertPosVal ⟨m + 1, by omega⟩ (Fin.last (m + 3)) π ⟨m + 2, by omega⟩ =
      ⟨m + 2, by omega⟩ := by
  have hs := Equiv.Perm.insertPosVal_succAbove ⟨m + 1, by omega⟩ (Fin.last (m + 3)) π
    ⟨m + 1, by omega⟩
  rw [succAbove_m1_m1, hm1] at hs
  apply Fin.ext; rw [hs, val_succAbove]; simp only [Fin.val_last]; split_ifs <;> omega

private lemma avoids_nWord3142_insertPosVal_last_ge {k : ℕ} {v : Fin (k + 2)} (hv : k ≤ v.val)
    {π : Equiv.Perm (Fin (k + 1))} (hπ : π.AvoidsPosetPattern (nPattern nWord3142)) :
    (Equiv.Perm.insertPosVal (Fin.last (k + 1)) v π).AvoidsPosetPattern
      (nPattern nWord3142) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3142_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let ω := Equiv.Perm.insertPosVal (Fin.last (k + 1)) v π
  have hdel : (ω.deletePos (Fin.last (k + 1))).AvoidsPosetPattern (nPattern nWord3142) := by
    simpa [ω] using hπ
  by_cases hi3 : i₃ = Fin.last (k + 1)
  · subst hi3
    have hwl : (ω (Fin.last (k + 1))).val = v.val :=
      congrArg Fin.val (Equiv.Perm.insertPosVal_self (Fin.last (k + 1)) v π)
    have hlt0 : (ω (Fin.last (k + 1))).val < (ω i₀).val := hc2
    have hlt1 : (ω (Fin.last (k + 1))).val < (ω i₁).val := hc3
    have := (ω i₀).isLt; have := (ω i₁).isLt
    exact absurd (ω.injective (Fin.ext (by omega))) (_root_.ne_of_lt h01)
  · exact not_four_ne_last_3142 hdel h01 h12 h23 hi3 hc1 hc2 hc3

private lemma avoids_nWord3142_insertPosVal_penult_last {k : ℕ} {π : Equiv.Perm (Fin (k + 1))}
    (hπ : π.AvoidsPosetPattern (nPattern nWord3142)) :
    (Equiv.Perm.insertPosVal ⟨k, by omega⟩ (Fin.last (k + 1)) π).AvoidsPosetPattern
      (nPattern nWord3142) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3142_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let pos : Fin (k + 2) := ⟨k, by omega⟩
  let ω := Equiv.Perm.insertPosVal pos (Fin.last (k + 1)) π
  have hdel : (ω.deletePos pos).AvoidsPosetPattern (nPattern nWord3142) := by simpa [ω] using hπ
  have hwpos : (ω pos).val = k + 1 :=
    congrArg Fin.val (Equiv.Perm.insertPosVal_self pos (Fin.last (k + 1)) π)
  have h01' : i₀.val < i₁.val := h01; have h12' : i₁.val < i₂.val := h12
  have h23' : i₂.val < i₃.val := h23; have hi3' := i₃.isLt
  have hne0 : i₀ ≠ pos := fun h ↦ by rw [h] at h01'; change k < i₁.val at h01'; omega
  have hne1 : i₁ ≠ pos := fun h ↦ by rw [h] at h12'; change k < i₂.val at h12'; omega
  have hne2 : i₂ ≠ pos := fun h ↦ by
    have hlt : (ω i₂).val < (ω i₀).val := hc1; have := (ω i₀).isLt; rw [h, hwpos] at hlt; omega
  have hne3 : i₃ ≠ pos := fun h ↦ by
    have hlt : (ω i₃).val < (ω i₀).val := hc2; have := (ω i₀).isLt; rw [h, hwpos] at hlt; omega
  exact not_four_ne_3142 hdel h01 h12 h23 hne0 hne1 hne2 hne3 hc1 hc2 hc3

private lemma avoids_nWord3142_insertPosVal_last_penult_of_last {m : ℕ}
    {σ : Equiv.Perm (Fin (m + 3))} (hσ : σ.AvoidsPosetPattern (nPattern nWord3142))
    (hlast : σ (Fin.last (m + 2)) = ⟨m + 1, by omega⟩) :
    (Equiv.Perm.insertPosVal (Fin.last (m + 3)) ⟨m + 1, by omega⟩ σ).AvoidsPosetPattern
      (nPattern nWord3142) := by
  let ω := Equiv.Perm.insertPosVal (Fin.last (m + 3)) ⟨m + 1, by omega⟩ σ
  have hωm2 : ω ⟨m + 2, by omega⟩ = ⟨m + 2, by omega⟩ := insertPosVal_last_penult_m2 hlast
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3142_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  have hdel : (ω.deletePos (Fin.last (m + 3))).AvoidsPosetPattern (nPattern nWord3142) := by
    simpa [ω] using hσ
  by_cases hi3 : i₃ = Fin.last (m + 3)
  · subst hi3
    have hwl : (ω (Fin.last (m + 3))).val = m + 1 :=
      congrArg Fin.val (Equiv.Perm.insertPosVal_self (Fin.last (m + 3)) _ σ)
    have hlt0 : (ω (Fin.last (m + 3))).val < (ω i₀).val := hc2
    have hlt1 : (ω (Fin.last (m + 3))).val < (ω i₁).val := hc3
    have : i₀.val < i₁.val := h01; have : i₁.val < i₂.val := h12; have : i₂.val < m + 3 := h23
    have hne0_m2 : i₀ ≠ ⟨m + 2, by omega⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
    have hne1_m2 : i₁ ≠ ⟨m + 2, by omega⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
    have hv0_ne : (ω i₀).val ≠ m + 2 := fun hv ↦ hne0_m2 (ω.injective (Fin.ext (by
      change (ω i₀).val = (ω ⟨m + 2, _⟩).val; rw [hωm2]; exact hv)))
    have hv1_ne : (ω i₁).val ≠ m + 2 := fun hv ↦ hne1_m2 (ω.injective (Fin.ext (by
      change (ω i₁).val = (ω ⟨m + 2, _⟩).val; rw [hωm2]; exact hv)))
    have := (ω i₀).isLt; have := (ω i₁).isLt
    exact absurd (ω.injective (Fin.ext (by omega))) (_root_.ne_of_lt h01)
  · exact not_four_ne_last_3142 hdel h01 h12 h23 hi3 hc1 hc2 hc3

private lemma avoids_nWord3142_insertPosVal_m1_last_of_m1 {m : ℕ}
    {π : Equiv.Perm (Fin (m + 3))} (hπ : π.AvoidsPosetPattern (nPattern nWord3142))
    (hm1 : π ⟨m + 1, by omega⟩ = Fin.last (m + 2)) :
    (Equiv.Perm.insertPosVal ⟨m + 1, by omega⟩ (Fin.last (m + 3)) π).AvoidsPosetPattern
      (nPattern nWord3142) := by
  let pos : Fin (m + 4) := ⟨m + 1, by omega⟩
  let ω := Equiv.Perm.insertPosVal pos (Fin.last (m + 3)) π
  have hωm2 : ω ⟨m + 2, by omega⟩ = ⟨m + 2, by omega⟩ := insertPosVal_m1_last_m2 hm1
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3142_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  have hdel : (ω.deletePos pos).AvoidsPosetPattern (nPattern nWord3142) := by simpa [ω] using hπ
  have hwpos : (ω pos).val = m + 3 :=
    congrArg Fin.val (Equiv.Perm.insertPosVal_self pos (Fin.last (m + 3)) π)
  have h01' : i₀.val < i₁.val := h01; have h12' : i₁.val < i₂.val := h12
  have h23' : i₂.val < i₃.val := h23; have hi3' := i₃.isLt
  have hne0 : i₀ ≠ pos := fun h ↦ by rw [h] at h01'; change m + 1 < i₁.val at h01'; omega
  have hne2 : i₂ ≠ pos := fun h ↦ by
    have hlt : (ω i₂).val < (ω i₀).val := hc1; have := (ω i₀).isLt; rw [h, hwpos] at hlt; omega
  have hne3 : i₃ ≠ pos := fun h ↦ by
    have hlt : (ω i₃).val < (ω i₀).val := hc2; have := (ω i₀).isLt; rw [h, hwpos] at hlt; omega
  have hne1 : i₁ ≠ pos := by
    rintro rfl
    have : pos.val < i₂.val := h12; change m + 1 < i₂.val at *
    have hi2_eq : i₂ = ⟨m + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hlt : (ω i₂).val < (ω i₀).val := hc1
    rw [hi2_eq, hωm2] at hlt
    have := (ω i₀).isLt
    exact _root_.ne_of_lt h01 (ω.injective (Fin.ext (by rw [hwpos]; dsimp only at hlt; omega)))
  exact not_four_ne_3142 hdel h01 h12 h23 hne0 hne1 hne2 hne3 hc1 hc2 hc3

private lemma card_avoidFinset_last_ge (k : ℕ) (v : Fin (k + 2)) (hv : k ≤ v.val) :
    (((nPattern nWord3142).avoidFinset (k + 2)).filter fun ω ↦
      ω (Fin.last (k + 1)) = v).card =
      (nPattern nWord3142).avoidCount (k + 1) := by
  classical
  rw [avoidCount_def]
  exact card_eq_of_deletePos _ _ (Fin.last (k + 1)) v
    (fun ω hω ↦ by
      rw [Finset.mem_filter, mem_avoidFinset] at hω
      exact ⟨hω.2, mem_avoidFinset.mpr (hω.1.deletePos _)⟩)
    (fun π hπ ↦ by
      rw [Finset.mem_filter, mem_avoidFinset]
      exact ⟨avoids_nWord3142_insertPosVal_last_ge hv (mem_avoidFinset.mp hπ),
        Equiv.Perm.insertPosVal_self _ _ _⟩)

private lemma card_avoidFinset_last_eq_last : ∀ k : ℕ,
    (((nPattern nWord3142).avoidFinset (k + 1)).filter fun ω ↦
      ω (Fin.last k) = Fin.last k).card =
      (nPattern nWord3142).avoidCount k
  | 0 => by
    rw [Finset.filter_true_of_mem fun ω _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm,
      ← avoidCount_def, avoidCount_nPattern_one, avoidCount_zero]
  | m + 1 => card_avoidFinset_last_ge m (Fin.last (m + 1)) (by simp)

private lemma endpoint_ge_of_avoids_nWord3142 {k : ℕ} {ω : Equiv.Perm (Fin (k + 2))}
    (hω : ω.AvoidsPosetPattern (nPattern nWord3142)) :
    k ≤ (ω ⟨k, by omega⟩).val ∨ k ≤ (ω (Fin.last (k + 1))).val := by
  by_contra h; push Not at h; rcases h with ⟨hk, hl⟩
  let r₀ := ω.symm (Fin.last (k + 1)); let r₁ := ω.symm ⟨k, by omega⟩
  have hr0_val : (ω r₀).val = k + 1 := by simp [r₀]
  have hr1_val : (ω r₁).val = k := by simp [r₁]
  have hr0_k := symm_val_ne_of_val_ne ω (Fin.last (k + 1)) ⟨k, by omega⟩ (show _ ≠ k + 1 by omega)
  have hr0_l := symm_val_ne_of_val_ne ω (Fin.last (k + 1)) (Fin.last (k + 1))
    (show _ ≠ k + 1 by omega)
  have hr1_k := symm_val_ne_of_val_ne ω ⟨k, by omega⟩ ⟨k, by omega⟩ (show _ ≠ k by omega)
  have hr1_l := symm_val_ne_of_val_ne ω ⟨k, by omega⟩ (Fin.last (k + 1)) (show _ ≠ k by omega)
  have := r₀.isLt; have := r₁.isLt
  change r₀.val ≠ k at hr0_k; change r₀.val ≠ k + 1 at hr0_l
  change r₁.val ≠ k at hr1_k; change r₁.val ≠ k + 1 at hr1_l
  have hne : r₀ ≠ r₁ := fun heq ↦ by rw [heq] at hr0_val; omega
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3142_iff] at hω
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hω ⟨r₀, r₁, ⟨k, by omega⟩, Fin.last (k + 1), hlt,
      Fin.lt_def.mpr (show r₁.val < k by omega), Fin.lt_def.mpr (show k < k + 1 by omega),
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · exact hω ⟨r₁, r₀, ⟨k, by omega⟩, Fin.last (k + 1), hlt,
      Fin.lt_def.mpr (show r₀.val < k by omega), Fin.lt_def.mpr (show k < k + 1 by omega),
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private lemma b3142Count_add_avoidCount (k : ℕ) :
    b3142Count k + (nPattern nWord3142).avoidCount k =
      (nPattern nWord3142).avoidCount (k + 1) := by
  classical
  let T := ((nPattern nWord3142).avoidFinset (k + 1)).filter fun π ↦
    π (Fin.last k) ≠ Fin.last k
  have hbij : b3142Count k = T.card := by
    refine card_eq_of_deletePos (b3142Finset k) T ⟨k, by omega⟩ (Fin.last (k + 1))
      (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [mem_b3142Finset] at hω
      refine ⟨hω.2.2, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (hω.1.deletePos ⟨k, by omega⟩), fun hlast ↦ ?_⟩⟩
      have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos ω ⟨k, by omega⟩ (Fin.last k))
      rw [hω.2.2, succAbove_penult_last, hlast, val_succAbove] at hs
      simp only [Fin.val_last] at hs
      have := hω.2.1
      split_ifs at hs <;> omega
    · rw [Finset.mem_filter, mem_avoidFinset] at hπ
      let pos : Fin (k + 2) := ⟨k, by omega⟩
      let ω := Equiv.Perm.insertPosVal pos (Fin.last (k + 1)) π
      have hs := congrArg Fin.val
        (Equiv.Perm.insertPosVal_succAbove pos (Fin.last (k + 1)) π (Fin.last k))
      rw [succAbove_penult_last, val_succAbove] at hs
      change (ω (Fin.last (k + 1))).val = _ at hs
      have hlt : (π (Fin.last k)).val < k := by
        have := (π (Fin.last k)).isLt
        have hne : (π (Fin.last k)).val ≠ k := fun hv ↦ hπ.2 (Fin.ext hv)
        omega
      have hlast_lt : (ω (Fin.last (k + 1))).val < k := by
        simp only [Fin.val_last] at hs; split_ifs at hs <;> omega
      exact mem_b3142Finset.mpr ⟨avoids_nWord3142_insertPosVal_penult_last hπ.1, hlast_lt,
        Equiv.Perm.insertPosVal_self pos (Fin.last (k + 1)) π⟩
  have hpart := card_partition_two ((nPattern nWord3142).avoidFinset (k + 1))
    (fun π ↦ π (Fin.last k) ≠ Fin.last k) (fun π ↦ π (Fin.last k) = Fin.last k)
    (fun π _ ↦ ne_or_eq (π (Fin.last k)) (Fin.last k)) (fun _ _ ⟨h1, h2⟩ ↦ h1 h2)
  rw [← avoidCount_def, card_avoidFinset_last_eq_last k] at hpart
  change _ = T.card + _ at hpart
  omega

private lemma mem_c3142Finset_cases {m : ℕ} {ω : Equiv.Perm (Fin (m + 4))}
    (hω : ω ∈ c3142Finset m) :
    ω.symm ⟨m + 1, by omega⟩ = Fin.last (m + 3) ∨
      (ω.symm (Fin.last (m + 3)) = ⟨m + 1, by omega⟩ ∧
        ω.symm ⟨m + 1, by omega⟩ ≠ Fin.last (m + 3)) ∨
      ((ω.symm (Fin.last (m + 3))).val < m + 1 ∧
        ω.symm ⟨m + 1, by omega⟩ ≠ Fin.last (m + 3)) := by
  rw [mem_c3142Finset] at hω
  rcases hω with ⟨_, hl_lt, hm2_eq⟩
  let i := ω.symm (Fin.last (m + 3))
  have hi_m2 := symm_val_ne_of_val_ne ω (Fin.last (m + 3)) ⟨m + 2, by omega⟩
    (by rw [hm2_eq]; simp)
  have hi_l := symm_val_ne_of_val_ne ω (Fin.last (m + 3)) (Fin.last (m + 3)) (by
    change (ω (Fin.last (m + 3))).val ≠ m + 3; omega)
  have := i.isLt
  change i.val ≠ m + 2 at hi_m2; change i.val ≠ m + 3 at hi_l
  by_cases hj : ω.symm ⟨m + 1, by omega⟩ = Fin.last (m + 3)
  · exact Or.inl hj
  · by_cases hi : i.val = m + 1
    · exact Or.inr (Or.inl ⟨Fin.ext hi, hj⟩)
    · exact Or.inr (Or.inr ⟨by change i.val < m + 1; omega, hj⟩)

private lemma c3142Count_eq_two_mul_sub (m : ℕ) :
    (c3142Count m : ℤ) =
      2 * ((nPattern nWord3142).avoidCount (m + 2) : ℤ) -
        ((nPattern nWord3142).avoidCount (m + 1) : ℤ) := by
  classical
  let C := c3142Finset m
  have hpart := card_partition_three C
    (fun ω ↦ ω.symm ⟨m + 1, by omega⟩ = Fin.last (m + 3))
    (fun ω ↦ ω.symm (Fin.last (m + 3)) = ⟨m + 1, by omega⟩ ∧
      ω.symm ⟨m + 1, by omega⟩ ≠ Fin.last (m + 3))
    (fun ω ↦ (ω.symm (Fin.last (m + 3))).val < m + 1 ∧
      ω.symm ⟨m + 1, by omega⟩ ≠ Fin.last (m + 3))
    (fun _ hω ↦ mem_c3142Finset_cases hω)
    (fun _ _ ⟨h1, _, h2⟩ ↦ h2 h1)
    (fun _ _ ⟨h1, _, h2⟩ ↦ h2 h1)
    (fun _ _ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ by rw [h1] at h2; simp at h2)
  let M₁ := ((nPattern nWord3142).avoidFinset (m + 3)).filter fun σ ↦
    σ (Fin.last (m + 2)) = ⟨m + 1, by omega⟩
  have hc1_mid :
      (C.filter fun ω ↦ ω.symm ⟨m + 1, by omega⟩ = Fin.last (m + 3)).card = M₁.card := by
    refine card_eq_of_deletePos _ M₁ (Fin.last (m + 3)) ⟨m + 1, by omega⟩
      (fun ω hω ↦ ?_) (fun σ hσ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      have hC := mem_c3142Finset.mp hω.1
      have hwl : ω (Fin.last (m + 3)) = ⟨m + 1, by omega⟩ := (ω.symm_apply_eq.mp hω.2).symm
      refine ⟨hwl, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (hC.1.deletePos (Fin.last (m + 3))), ?_⟩⟩
      have hs := congrArg Fin.val
        (Equiv.Perm.succAbove_deletePos ω (Fin.last (m + 3)) (Fin.last (m + 2)))
      rw [hwl, succAbove_last_penult, hC.2.2, val_succAbove] at hs
      apply Fin.ext; dsimp only at hs ⊢; split_ifs at hs <;> omega
    · rw [Finset.mem_filter, mem_avoidFinset] at hσ
      have hself : (Equiv.Perm.insertPosVal (Fin.last (m + 3))
          (⟨m + 1, by omega⟩ : Fin (m + 4)) σ (Fin.last (m + 3))).val < m + 2 := by
        rw [Equiv.Perm.insertPosVal_self]; simp
      exact Finset.mem_filter.mpr ⟨mem_c3142Finset.mpr
        ⟨avoids_nWord3142_insertPosVal_last_penult_of_last hσ.1 hσ.2, hself,
          insertPosVal_last_penult_m2 hσ.2⟩,
        Equiv.Perm.insertPosVal_symm_self _ _ _⟩
  have hc1 : (C.filter fun ω ↦ ω.symm ⟨m + 1, by omega⟩ = Fin.last (m + 3)).card =
      (nPattern nWord3142).avoidCount (m + 2) :=
    hc1_mid.trans (card_avoidFinset_last_ge (m + 1) ⟨m + 1, by omega⟩ le_rfl)
  have hc2 : (C.filter fun ω ↦ ω.symm (Fin.last (m + 3)) = ⟨m + 1, by omega⟩ ∧
      ω.symm ⟨m + 1, by omega⟩ ≠ Fin.last (m + 3)).card = b3142Count (m + 1) := by
    refine card_eq_of_deletePos _ (b3142Finset (m + 1)) ⟨m + 1, by omega⟩ (Fin.last (m + 3))
      (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      have hC := mem_c3142Finset.mp hω.1
      have hwm1 : ω ⟨m + 1, by omega⟩ = Fin.last (m + 3) := (ω.symm_apply_eq.mp hω.2.1).symm
      refine ⟨hwm1, mem_b3142Finset.mpr ⟨hC.1.deletePos ⟨m + 1, by omega⟩, ?_, ?_⟩⟩
      · have hs := congrArg Fin.val
          (Equiv.Perm.succAbove_deletePos ω ⟨m + 1, by omega⟩ (Fin.last (m + 2)))
        rw [hwm1, succAbove_m1_last, val_succAbove] at hs
        have hne_l : (ω (Fin.last (m + 3))).val ≠ m + 1 :=
          val_ne_of_symm_val_ne ω ⟨m + 1, by omega⟩ (Fin.last (m + 3))
            (Fin.val_ne_of_ne hω.2.2)
        have hlt_c := hC.2.1
        change (ω.deletePos ⟨m + 1, _⟩ (Fin.last (m + 2))).val < m + 1
        simp only [Fin.val_last] at hs; split_ifs at hs <;> omega
      · have hs := congrArg Fin.val
          (Equiv.Perm.succAbove_deletePos ω ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩)
        rw [hwm1, succAbove_m1_m1, hC.2.2, val_succAbove] at hs
        apply Fin.ext; simp only [Fin.val_last] at hs ⊢; split_ifs at hs <;> omega
    · rw [mem_b3142Finset] at hπ
      let pos : Fin (m + 4) := ⟨m + 1, by omega⟩
      let ω := Equiv.Perm.insertPosVal pos (Fin.last (m + 3)) π
      have hωl : (ω (Fin.last (m + 3))).val < m + 1 := by
        have hs := congrArg Fin.val
          (Equiv.Perm.insertPosVal_succAbove pos (Fin.last (m + 3)) π (Fin.last (m + 2)))
        rw [succAbove_m1_last, val_succAbove] at hs
        change (ω (Fin.last (m + 3))).val = _ at hs
        have hpi_lt : (π (Fin.last (m + 2))).val < m + 1 := hπ.2.1
        simp only [Fin.val_last] at hs; split_ifs at hs <;> omega
      have hnel : ω.symm ⟨m + 1, by omega⟩ ≠ Fin.last (m + 3) := fun h ↦ by
        have heq := congrArg Fin.val (ω.symm_apply_eq.mp h).symm
        change (ω (Fin.last (m + 3))).val = m + 1 at heq; omega
      exact Finset.mem_filter.mpr ⟨mem_c3142Finset.mpr
        ⟨avoids_nWord3142_insertPosVal_m1_last_of_m1 hπ.1 hπ.2.2,
          show (ω (Fin.last (m + 3))).val < m + 2 by omega, insertPosVal_m1_last_m2 hπ.2.2⟩,
        Equiv.Perm.insertPosVal_symm_self _ _ _, hnel⟩
  have hc3_empty : (C.filter fun ω ↦ (ω.symm (Fin.last (m + 3))).val < m + 1 ∧
      ω.symm ⟨m + 1, by omega⟩ ≠ Fin.last (m + 3)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro ω hω ⟨hi_lt, hj_nel⟩
    rcases mem_c3142Finset.mp hω with ⟨hav, hl_lt, hm2_eq⟩
    let i := ω.symm (Fin.last (m + 3)); let j := ω.symm ⟨m + 1, by omega⟩
    have hi_val : (ω i).val = m + 3 := by simp [i]
    have hj_val : (ω j).val = m + 1 := by simp [j]
    have hl_ne : (ω (Fin.last (m + 3))).val ≠ m + 1 :=
      val_ne_of_symm_val_ne ω ⟨m + 1, by omega⟩ (Fin.last (m + 3)) (Fin.val_ne_of_ne hj_nel)
    have hl_lt1 : (ω (Fin.last (m + 3))).val < m + 1 := by omega
    have hj_m2 : j.val ≠ m + 2 :=
      symm_val_ne_of_val_ne ω ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩ (by rw [hm2_eq]; simp)
    have hj_l : j.val ≠ m + 3 := Fin.val_ne_of_ne hj_nel
    have := j.isLt
    have hj_lt2 : j.val < m + 2 := by omega
    have hne : i ≠ j := fun heq ↦ by rw [heq] at hi_val; omega
    rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3142_iff] at hav
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hav ⟨i, j, ⟨m + 2, by omega⟩, Fin.last (m + 3), hij,
        Fin.lt_def.mpr hj_lt2, Fin.lt_def.mpr (by rw [Fin.val_last]; dsimp only; omega),
        Fin.lt_def.mpr (by rw [hm2_eq, hi_val]; simp),
        Fin.lt_def.mpr (by rw [hi_val]; omega), Fin.lt_def.mpr (by rw [hj_val]; exact hl_lt1)⟩
    · have hm1_ne_i : (ω ⟨m + 1, by omega⟩).val ≠ m + 3 :=
        val_ne_of_symm_val_ne ω (Fin.last (m + 3)) ⟨m + 1, by omega⟩
          (show i.val ≠ m + 1 by change (ω.symm (Fin.last (m + 3))).val < m + 1 at hi_lt; omega)
      have hm1_ne_j : (ω ⟨m + 1, by omega⟩).val ≠ m + 1 :=
        val_ne_of_symm_val_ne ω ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩ (by
          have : j.val < i.val := hji
          change (ω.symm (Fin.last (m + 3))).val < m + 1 at hi_lt
          change j.val ≠ m + 1; omega)
      have hm1_ne_m2 : (ω ⟨m + 1, by omega⟩).val ≠ m + 2 := fun h ↦ by
        have := congrArg Fin.val (ω.injective (Fin.ext (h.trans (congrArg Fin.val hm2_eq).symm)))
        change m + 1 = m + 2 at this; omega
      have := (ω ⟨m + 1, by omega⟩).isLt
      exact hav ⟨j, i, ⟨m + 1, by omega⟩, Fin.last (m + 3), hji,
        Fin.lt_def.mpr (by dsimp only; exact hi_lt),
        Fin.lt_def.mpr (by rw [Fin.val_last]; dsimp only; omega),
        Fin.lt_def.mpr (by rw [hj_val]; omega),
        Fin.lt_def.mpr (by rw [hj_val]; exact hl_lt1), Fin.lt_def.mpr (by rw [hi_val]; omega)⟩
  have hb := b3142Count_add_avoidCount (m + 1)
  rw [show m + 1 + 1 = m + 2 by omega] at hb
  have hCcard : C.card = c3142Count m := rfl
  rw [hc1, hc2, hc3_empty, Finset.card_empty, add_zero, hCcard] at hpart
  omega

private lemma avoidCount_nWord3142_succ4 (m : ℕ) :
    ((nPattern nWord3142).avoidCount (m + 4) : ℤ) =
      3 * ((nPattern nWord3142).avoidCount (m + 3) : ℤ) +
        ((nPattern nWord3142).avoidCount (m + 2) : ℤ) -
        ((nPattern nWord3142).avoidCount (m + 1) : ℤ) := by
  classical
  let S := (nPattern nWord3142).avoidFinset (m + 4)
  have hpart := card_partition_four S
    (fun ω ↦ ω (Fin.last (m + 3)) = Fin.last (m + 3))
    (fun ω ↦ ω (Fin.last (m + 3)) = ⟨m + 2, by omega⟩)
    (fun ω ↦ (ω (Fin.last (m + 3))).val < m + 2 ∧ ω ⟨m + 2, by omega⟩ = Fin.last (m + 3))
    (fun ω ↦ (ω (Fin.last (m + 3))).val < m + 2 ∧ ω ⟨m + 2, by omega⟩ = ⟨m + 2, by omega⟩)
    (fun ω hω ↦ by
      have hav := mem_avoidFinset.mp hω
      by_cases hl : m + 2 ≤ (ω (Fin.last (m + 3))).val
      · have := (ω (Fin.last (m + 3))).isLt
        by_cases hm3 : (ω (Fin.last (m + 3))).val = m + 3
        · exact Or.inl (Fin.ext hm3)
        · exact Or.inr (Or.inl (Fin.ext (by dsimp only; omega)))
      · have hlt : (ω (Fin.last (m + 3))).val < m + 2 := Nat.lt_of_not_le hl
        rcases endpoint_ge_of_avoids_nWord3142 hav with hm2 | hl2
        · have := (ω ⟨m + 2, by omega⟩).isLt
          by_cases hm3 : (ω ⟨m + 2, by omega⟩).val = m + 3
          · exact Or.inr (Or.inr (Or.inl ⟨hlt, Fin.ext hm3⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hlt, Fin.ext (by dsimp only; omega)⟩))
        · exact absurd hl2 hl)
    (fun _ _ ⟨h1, h2⟩ ↦ by have h := congrArg Fin.val (h1.symm.trans h2); simp at h)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; simp at h2)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; simp at h2)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; simp at h2)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; simp at h2)
    (fun _ _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ by have h := congrArg Fin.val (h1.symm.trans h2); simp at h)
  have hc1 := card_avoidFinset_last_ge (m + 2) (Fin.last (m + 3)) (by simp)
  have hc2 := card_avoidFinset_last_ge (m + 2) ⟨m + 2, by omega⟩ le_rfl
  have hc3 : (S.filter fun ω ↦
      (ω (Fin.last (m + 3))).val < m + 2 ∧ ω ⟨m + 2, by omega⟩ = Fin.last (m + 3)).card =
      b3142Count (m + 2) := rfl
  have hc4 : (S.filter fun ω ↦
      (ω (Fin.last (m + 3))).val < m + 2 ∧ ω ⟨m + 2, by omega⟩ = ⟨m + 2, by omega⟩).card =
      c3142Count m := rfl
  have hS : S.card = (nPattern nWord3142).avoidCount (m + 4) := (avoidCount_def _ _).symm
  have hb := b3142Count_add_avoidCount (m + 2)
  have hc := c3142Count_eq_two_mul_sub m
  rw [hS, hc1, hc2, hc3, hc4] at hpart
  linarith

/-- Initial avoidance counts `a(n) = n!` (`n ≤ 3`) for the N-pattern `nPattern nWord3142`. -/
theorem avoidCount_nWord3142_le_three {n : ℕ} (hn : n ≤ 3) :
    (nPattern nWord3142).avoidCount n = n.factorial :=
  avoidCount_nPattern_of_lt nWord3142 (Nat.lt_succ_of_le hn)

/-- Four-term linear avoidance recurrence `a(n) = 3 a(n - 1) + a(n - 2) - a(n - 3)` (`n ≥ 4`) for
the N-pattern `nPattern nWord3142`. -/
theorem avoidCount_nWord3142_rec {n : ℕ} (hn : 4 ≤ n) :
    ((nPattern nWord3142).avoidCount n : ℤ) =
      3 * ((nPattern nWord3142).avoidCount (n - 1) : ℤ) +
        ((nPattern nWord3142).avoidCount (n - 2) : ℤ) -
        ((nPattern nWord3142).avoidCount (n - 3) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 4 m, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega]
  exact avoidCount_nWord3142_succ4 m

/-- Initial avoidance counts `1, 1, 2, 6, 19, 61` for `nPattern nWord3142`. -/
theorem avoidCount_nWord3142_init :
    (nPattern nWord3142).avoidCount 0 = 1 ∧ (nPattern nWord3142).avoidCount 1 = 1 ∧
      (nPattern nWord3142).avoidCount 2 = 2 ∧ (nPattern nWord3142).avoidCount 3 = 6 ∧
      (nPattern nWord3142).avoidCount 4 = 19 ∧ (nPattern nWord3142).avoidCount 5 = 61 :=
  avoidCount_classThree_init (fun _ hn ↦ avoidCount_nWord3142_le_three hn)
    (fun _ hn ↦ avoidCount_nWord3142_rec hn)

/-- Polynomial ordinary generating function identity
`(1 - 3 X - X^2 + X^3) A(X) = 1 - 2 X - 2 X^2` for `nPattern nWord3142`. -/
theorem mul_avoidOgf_nWord3142 :
    (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) *
        (nPattern nWord3142).avoidOgf =
      1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2 :=
  mul_avoidOgf_classThree (fun _ hn ↦ avoidCount_nWord3142_le_three hn)
    (fun _ hn ↦ avoidCount_nWord3142_rec hn)

/-- Rational ordinary generating function
`A(X) = (1 - 2 X - 2 X^2) * (1 - 3 X - X^2 + X^3)⁻¹` for `nPattern nWord3142`. -/
theorem avoidOgf_nWord3142 :
    (nPattern nWord3142).avoidOgf =
      (1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2) *
        (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3)⁻¹ :=
  avoidOgf_classThree (fun _ hn ↦ avoidCount_nWord3142_le_three hn)
    (fun _ hn ↦ avoidCount_nWord3142_rec hn)

/-- Every N-word in the dihedral orbit `{3142, 2413}` of `nWord3142` defines an N-pattern
Wilf-equivalent to `nPattern nWord3142`. -/
theorem isWilfEquivalent_of_mem_nWordOrbit_nWord3142 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord3142, nWord2413} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).IsWilfEquivalent (nPattern nWord3142) := by
  rw [← nWordOrbit_tableOne_rows.2.2.2.2.2.2.2] at hw
  exact isWilfEquivalent_of_mem_nWordOrbit hw

/-- Initial counts `a(n) = n!` (`n ≤ 3`) and recurrence
`a(n) = 3 a(n - 1) + a(n - 2) - a(n - 3)` (`n ≥ 4`) for every N-word in `{3142, 2413}`. -/
theorem avoidCount_of_mem_nWordOrbit_nWord3142 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord3142, nWord2413} : Finset (Equiv.Perm (Fin 4)))) :
    (∀ n ≤ 3, (nPattern w).avoidCount n = n.factorial) ∧
      (∀ n ≥ 4, ((nPattern w).avoidCount n : ℤ) =
        3 * ((nPattern w).avoidCount (n - 1) : ℤ) +
          ((nPattern w).avoidCount (n - 2) : ℤ) -
          ((nPattern w).avoidCount (n - 3) : ℤ)) := by
  have heq := (isWilfEquivalent_def _ _).mp (isWilfEquivalent_of_mem_nWordOrbit_nWord3142 hw)
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [heq n]; exact avoidCount_nWord3142_le_three hn
  · rw [heq n, heq (n - 1), heq (n - 2), heq (n - 3)]
    exact avoidCount_nWord3142_rec hn

/-- Rational ordinary generating function `(1 - 2 X - 2 X^2) * (1 - 3 X - X^2 + X^3)⁻¹` for
every N-word in `{3142, 2413}`. -/
theorem avoidOgf_of_mem_nWordOrbit_nWord3142 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord3142, nWord2413} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).avoidOgf =
      (1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2) *
        (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3)⁻¹ := by
  rw [(isWilfEquivalent_iff_avoidOgf_eq _ _).mp
    (isWilfEquivalent_of_mem_nWordOrbit_nWord3142 hw), avoidOgf_nWord3142]

end Pattern3142

end Papers.arxiv_2204_08936
