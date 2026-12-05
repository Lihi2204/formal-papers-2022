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

public import Papers.arxiv_2204_08936.NPatternClassOne2134

import Mathlib.Tactic.Linarith

/-!
# Wilf-Equivalence Class 1 of N-Patterns: `1324`

Bijective enumeration via bad and reduced-bad permutations, linear recurrence, closed-form
formula, ordinary generating function, and dihedral symmetry-orbit corollaries for the N-pattern
`nPattern nWord1324` (`{1324, 4231}`) from Section 3 (Theorem 3.5, ,
lines 931–976; Table 1 Row 4) of Sergey Kitaev and Artem Pyatkin, *On permutations avoiding
partially ordered patterns defined by bipartite graphs* (`arXiv:2204.08936`,
`main.tex`), formalized under standard Lean axioms.

## Main declarations

- `avoidCount_nWord1324_rec`, `avoidCount_nWord1324`, `avoidCount_nWord1324_rat`,
  `mul_avoidOgf_nWord1324`, `avoidOgf_nWord1324`: avoidance recurrence
  $a(n) = 4a(n - 1) - 3a(n - 2) + 1$ ($n \ge 2$), closed form $(3^n - 2n + 3)/4$, and rational
  ordinary generating function for `1324`.
- `isWilfEquivalent_nWord1324_nWord2134`: Wilf-equivalence of `nPattern nWord1324` and
  `nPattern nWord2134`.
- `isWilfEquivalent_of_mem_nWordOrbit_nWord1324`, `avoidCount_of_mem_nWordOrbit_nWord1324`,
  `avoidOgf_of_mem_nWordOrbit_nWord1324`: orbit corollaries for `{1324, 4231}`.

## Source correspondence

Corresponds to Section 3 Theorem 3.5 (, ,
lines 931–976) and Table 1 Row 4 of `main.tex`
(`arXiv:2204.08936`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section Pattern1324

private lemma not_four_ne_pos_1324 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))} {pos : Fin (m + 1)}
    (hav : (ω.deletePos pos).AvoidsPosetPattern (nPattern nWord1324))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ pos) (hne1 : j₁ ≠ pos) (hne2 : j₂ ≠ pos) (hne3 : j₃ ≠ pos)
    (hc1 : ω j₀ < ω j₂) (hc2 : ω j₁ < ω j₂) (hc3 : ω j₁ < ω j₃) : False := by
  have hw0 : nWord1324 0 = 0 := by decide
  have hw1 : nWord1324 1 = 2 := by decide
  have hw2 : nWord1324 2 = 1 := by decide
  have hw3 : nWord1324 3 = 3 := by decide
  exact not_four_ne_of_avoids_deletePos hav h01 h12 h23 hne0 hne1 hne2 hne3
    (by simpa [hw0, hw1]) (by simpa [hw2, hw1]) (by simpa [hw2, hw3])

private lemma avoids_nWord1324_insertPosVal_zero_last {m : ℕ} {π : Equiv.Perm (Fin m)}
    (hπ : π.AvoidsPosetPattern (nPattern nWord1324)) :
    (Equiv.Perm.insertPosVal 0 (Fin.last m) π).AvoidsPosetPattern (nPattern nWord1324) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1324_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let ω := Equiv.Perm.insertPosVal 0 (Fin.last m) π
  have hdel : (ω.deletePos 0).AvoidsPosetPattern (nPattern nWord1324) := by simpa [ω] using hπ
  by_cases hi0 : i₀ = 0
  · have hw0 : ω 0 = Fin.last m := Equiv.Perm.insertPosVal_self 0 (Fin.last m) π
    change ω i₀ < ω i₂ at hc1
    rw [hi0, hw0] at hc1
    exact not_lt_of_ge (Fin.le_last (ω i₂)) hc1
  · have hp0 : 0 < i₀ := Fin.pos_of_ne_zero hi0
    exact not_four_ne_pos_1324 hdel h01 h12 h23 hi0 (ne_of_gt (hp0.trans h01))
      (ne_of_gt ((hp0.trans h01).trans h12))
      (ne_of_gt (((hp0.trans h01).trans h12).trans h23)) hc1 hc2 hc3

private lemma avoids_nWord1324_insertPosVal_one_last {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (hπ : π.AvoidsPosetPattern (nPattern nWord1324)) :
    (Equiv.Perm.insertPosVal ⟨1, by omega⟩ (Fin.last (m + 1)) π).AvoidsPosetPattern
      (nPattern nWord1324) := by
  let pos₁ : Fin (m + 2) := ⟨1, by omega⟩
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1324_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let ω := Equiv.Perm.insertPosVal pos₁ (Fin.last (m + 1)) π
  have hdel : (ω.deletePos pos₁).AvoidsPosetPattern (nPattern nWord1324) := by
    simpa [ω] using hπ
  have hw1 : ω pos₁ = Fin.last (m + 1) := Equiv.Perm.insertPosVal_self pos₁ _ π
  by_cases hi0 : i₀ = pos₁
  · change ω i₀ < ω i₂ at hc1; rw [hi0, hw1] at hc1
    exact not_lt_of_ge (Fin.le_last (ω i₂)) hc1
  · by_cases hi1 : i₁ = pos₁
    · change ω i₁ < ω i₂ at hc2; rw [hi1, hw1] at hc2
      exact not_lt_of_ge (Fin.le_last (ω i₂)) hc2
    · have hi2 : i₂ ≠ pos₁ := fun heq ↦ by
        have : i₀.val < i₁.val := h01; have : i₁.val < i₂.val := h12
        have hv : i₂.val = 1 := congrArg Fin.val heq; omega
      have hi3 : i₃ ≠ pos₁ := fun heq ↦ by
        have : i₀.val < i₁.val := h01; have : i₁.val < i₂.val := h12
        have : i₂.val < i₃.val := h23
        have hv : i₃.val = 1 := congrArg Fin.val heq; omega
      exact not_four_ne_pos_1324 hdel h01 h12 h23 hi0 hi1 hi2 hi3 hc1 hc2 hc3

private lemma avoids_nWord1324_of_one_eq_pred_last {m : ℕ} {ω : Equiv.Perm (Fin (m + 2))}
    (hw1 : ω ⟨1, by omega⟩ = ⟨m, by omega⟩)
    (hdel : (ω.deletePos ⟨1, by omega⟩).AvoidsPosetPattern (nPattern nWord1324)) :
    ω.AvoidsPosetPattern (nPattern nWord1324) := by
  let pos₁ : Fin (m + 2) := ⟨1, by omega⟩
  have hw1v : (ω pos₁).val = m := congrArg Fin.val hw1
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1324_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  by_cases hi1 : i₁ = pos₁
  · have hlt2 : m < (ω i₂).val := lt_of_eq_of_lt hw1v.symm (Fin.lt_def.mp (hi1 ▸ hc2))
    have hlt3 : m < (ω i₃).val := lt_of_eq_of_lt hw1v.symm (Fin.lt_def.mp (hi1 ▸ hc3))
    have := (ω i₂).isLt; have := (ω i₃).isLt
    exact ne_of_lt h23 (ω.injective (Fin.ext (by omega)))
  · have hi2 : i₂ ≠ pos₁ := fun heq ↦ by
      have : i₀.val < i₁.val := h01; have : i₁.val < i₂.val := h12
      have hv : i₂.val = 1 := congrArg Fin.val heq; omega
    have hi3 : i₃ ≠ pos₁ := fun heq ↦ by
      have : i₀.val < i₁.val := h01; have : i₁.val < i₂.val := h12
      have : i₂.val < i₃.val := h23
      have hv : i₃.val = 1 := congrArg Fin.val heq; omega
    by_cases hi0 : i₀ = pos₁
    · have hlt2 : m < (ω i₂).val := lt_of_eq_of_lt hw1v.symm (Fin.lt_def.mp (hi0 ▸ hc1))
      have := (ω i₂).isLt
      have hi2v : (ω i₂).val = m + 1 := by omega
      have h01' : pos₁ < i₁ := hi0 ▸ h01
      have h0lt : (0 : Fin (m + 2)) < i₁ := Fin.lt_def.mpr (by
        have hp1 : pos₁.val < i₁.val := h01'
        change 1 < i₁.val at hp1; change 0 < i₁.val; omega)
      have h0ne2 : (0 : Fin (m + 2)) ≠ i₂ := Fin.ne_of_val_ne (by
        have hp1 : pos₁.val < i₁.val := h01'; have hp12 : i₁.val < i₂.val := h12
        change 1 < i₁.val at hp1; change 0 ≠ i₂.val; omega)
      have hw02 : ω 0 < ω i₂ := Fin.lt_def.mpr (by
        have := (ω 0).isLt
        have hne : (ω 0).val ≠ (ω i₂).val := fun hv ↦ h0ne2 (ω.injective (Fin.ext hv))
        omega)
      exact not_four_ne_pos_1324 hdel h0lt h12 h23
        (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)) hi1 hi2 hi3 hw02 hc2 hc3
    · exact not_four_ne_pos_1324 hdel h01 h12 h23 hi0 hi1 hi2 hi3 hc1 hc2 hc3

private noncomputable def avoidZeroNeLastFinset (m : ℕ) :
    Finset (Equiv.Perm (Fin (m + 1))) := by
  classical
  exact ((nPattern nWord1324).avoidFinset (m + 1)).filter fun π ↦ π 0 ≠ Fin.last m

private lemma mem_avoidZeroNeLastFinset {m : ℕ} {π : Equiv.Perm (Fin (m + 1))} :
    π ∈ avoidZeroNeLastFinset m ↔
      π.AvoidsPosetPattern (nPattern nWord1324) ∧ π 0 ≠ Fin.last m := by
  classical
  simp [avoidZeroNeLastFinset]

private lemma card_avoidFinset_nWord1324_zero_last (m : ℕ) :
    (((nPattern nWord1324).avoidFinset (m + 1)).filter fun ω ↦ ω 0 = Fin.last m).card =
      (nPattern nWord1324).avoidCount m := by
  classical
  rw [avoidCount_def]
  exact card_eq_of_deletePos _ _ 0 (Fin.last m)
    (fun ω hω ↦ by
      rw [Finset.mem_filter, mem_avoidFinset] at hω
      exact ⟨hω.2, mem_avoidFinset.mpr (hω.1.deletePos 0)⟩)
    (fun π hπ ↦ by
      rw [Finset.mem_filter, mem_avoidFinset]
      exact ⟨avoids_nWord1324_insertPosVal_zero_last (mem_avoidFinset.mp hπ),
        Equiv.Perm.insertPosVal_self 0 (Fin.last m) π⟩)

private lemma card_avoidZeroNeLastFinset (m : ℕ) :
    (avoidZeroNeLastFinset m).card + (nPattern nWord1324).avoidCount m =
      (nPattern nWord1324).avoidCount (m + 1) := by
  classical
  have hpart := card_partition_two ((nPattern nWord1324).avoidFinset (m + 1))
    (fun π ↦ π 0 ≠ Fin.last m) (fun π ↦ π 0 = Fin.last m)
    (fun π _ ↦ ne_or_eq (π 0) (Fin.last m)) (fun _ _ ⟨h1, h2⟩ ↦ h1 h2)
  have hzero : (((nPattern nWord1324).avoidFinset (m + 1)).filter fun π ↦ π 0 ≠ Fin.last m) =
      avoidZeroNeLastFinset m := by
    ext π; simp [mem_avoidZeroNeLastFinset]
  rw [← avoidCount_def, hzero, card_avoidFinset_nWord1324_zero_last m] at hpart
  exact hpart.symm

private lemma front_ge_of_avoids_nWord1324 {m : ℕ} {ω : Equiv.Perm (Fin (m + 2))}
    (hω : ω.AvoidsPosetPattern (nPattern nWord1324)) :
    m ≤ (ω 0).val ∨ m ≤ (ω 1).val := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1⟩
  let r₀ := ω.symm ⟨m, by omega⟩
  let r₁ := ω.symm (Fin.last (m + 1))
  have hr0_val : (ω r₀).val = m := by simp [r₀]
  have hr1_val : (ω r₁).val = m + 1 := by simp [r₁]
  have hr0_0 := symm_val_ne_of_val_ne ω ⟨m, by omega⟩ 0 (show (ω 0).val ≠ m by omega)
  have hr0_1 := symm_val_ne_of_val_ne ω ⟨m, by omega⟩ 1
    (show (ω 1).val ≠ m by change (ω 1).val < m at h1; omega)
  have hr1_0 := symm_val_ne_of_val_ne ω (Fin.last (m + 1)) 0 (show (ω 0).val ≠ m + 1 by omega)
  have hr1_1 := symm_val_ne_of_val_ne ω (Fin.last (m + 1)) 1
    (show (ω 1).val ≠ m + 1 by change (ω 1).val < m at h1; omega)
  have := r₀.isLt; have := r₁.isLt
  change r₀.val ≠ 0 at hr0_0; change r₀.val ≠ 1 at hr0_1
  change r₁.val ≠ 0 at hr1_0; change r₁.val ≠ 1 at hr1_1
  have hne : r₀ ≠ r₁ := fun heq ↦ by rw [heq] at hr0_val; omega
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1324_iff] at hω
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hω ⟨0, 1, r₀, r₁, Fin.lt_def.mpr (by simp),
      Fin.lt_def.mpr (by simp; omega), hlt,
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · exact hω ⟨0, 1, r₁, r₀, Fin.lt_def.mpr (by simp),
      Fin.lt_def.mpr (by simp; omega), hlt,
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private noncomputable def bad1324Finset (m : ℕ) : Finset (Equiv.Perm (Fin (m + 2))) := by
  classical
  exact Finset.univ.filter fun ω ↦
    ((ω 0).val = m ∨ (ω 1).val = m) ∧
      (ω 0).val ≠ m + 1 ∧ (ω 1).val ≠ m + 1 ∧
      ω.ContainsPosetPattern (nPattern nWord1324) ∧
      (ω.deleteVal ⟨m, by omega⟩).AvoidsPosetPattern (nPattern nWord1324)

private noncomputable def b1324Count : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 => (bad1324Finset m).card

private lemma mem_bad1324Finset {m : ℕ} {ω : Equiv.Perm (Fin (m + 2))} :
    ω ∈ bad1324Finset m ↔
      ((ω 0).val = m ∨ (ω 1).val = m) ∧
        (ω 0).val ≠ m + 1 ∧ (ω 1).val ≠ m + 1 ∧
        ω.ContainsPosetPattern (nPattern nWord1324) ∧
        (ω.deleteVal ⟨m, by omega⟩).AvoidsPosetPattern (nPattern nWord1324) := by
  classical
  simp [bad1324Finset]

private lemma b1324Count_add_two (m : ℕ) : b1324Count (m + 2) = (bad1324Finset m).card := rfl

private lemma succAbove_one_zero {m : ℕ} :
    ((⟨1, by omega⟩ : Fin (m + 2))).succAbove (0 : Fin (m + 1)) = 0 :=
  Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp))

private lemma succAbove_val_last {m : ℕ} :
    ((⟨m, by omega⟩ : Fin (m + 2))).succAbove (Fin.last m) = Fin.last (m + 1) :=
  Fin.succAbove_of_le_castSucc _ _ le_rfl

private lemma succAbove_last_pred {m : ℕ} :
    (Fin.last (m + 1)).succAbove (Fin.last m) = ⟨m, by omega⟩ :=
  Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp))

private lemma succAbove_val_ne_last_iff {m : ℕ} (x : Fin (m + 1)) :
    ((⟨m, by omega⟩ : Fin (m + 2))).succAbove x ≠ Fin.last (m + 1) ↔ x ≠ Fin.last m := by
  rw [← succAbove_val_last (m := m)]
  exact (Fin.strictMono_succAbove ⟨m, by omega⟩).injective.ne_iff

private noncomputable def predLastInsertSet (m : ℕ) (pos other : Fin (m + 2)) :
    Finset (Equiv.Perm (Fin (m + 2))) := by
  classical
  exact Finset.univ.filter fun ω ↦
    (ω pos).val = m ∧ (ω other).val ≠ m + 1 ∧
      (ω.deleteVal ⟨m, by omega⟩).AvoidsPosetPattern (nPattern nWord1324)

private lemma mem_predLastInsertSet {m : ℕ} {pos other : Fin (m + 2)}
    {ω : Equiv.Perm (Fin (m + 2))} :
    ω ∈ predLastInsertSet m pos other ↔
      (ω pos).val = m ∧ (ω other).val ≠ m + 1 ∧
        (ω.deleteVal ⟨m, by omega⟩).AvoidsPosetPattern (nPattern nWord1324) := by
  classical
  simp [predLastInsertSet]

private lemma card_predLastInsertSet {m : ℕ} {pos other : Fin (m + 2)}
    (hother : pos.succAbove 0 = other) :
    (predLastInsertSet m pos other).card = (avoidZeroNeLastFinset m).card := by
  let valM : Fin (m + 2) := ⟨m, by omega⟩
  refine card_eq_of_deletePos _ (avoidZeroNeLastFinset m) pos valM (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
  · rcases mem_predLastInsertSet.mp hω with ⟨hp, ho, hdel⟩
    have hwp : ω pos = valM := Fin.ext hp
    have hdelp : (ω.deletePos pos).AvoidsPosetPattern (nPattern nWord1324) := by
      rwa [Equiv.Perm.deleteVal_def, ω.symm_apply_eq.mpr hwp.symm] at hdel
    refine ⟨hwp, mem_avoidZeroNeLastFinset.mpr ⟨hdelp, fun hz ↦ ?_⟩⟩
    have hs := Equiv.Perm.succAbove_deletePos ω pos 0
    rw [hwp, hother, hz, succAbove_val_last] at hs
    exact ho (congrArg Fin.val hs.symm)
  · rcases mem_avoidZeroNeLastFinset.mp hπ with ⟨hav, hne⟩
    let ω := Equiv.Perm.insertPosVal pos valM π
    have hwp : (ω pos).val = m := congrArg Fin.val (Equiv.Perm.insertPosVal_self pos valM π)
    have hwo : (ω other).val ≠ m + 1 := fun hval ↦ by
      have hs := Equiv.Perm.insertPosVal_succAbove pos valM π 0
      rw [hother] at hs
      exact (succAbove_val_ne_last_iff (π 0)).mpr hne (hs.symm.trans (Fin.ext hval))
    exact mem_predLastInsertSet.mpr ⟨hwp, hwo,
      (Equiv.Perm.deleteVal_insertPosVal pos valM π).symm ▸ hav⟩

private lemma avoidCount_nWord1324_eq_four_sub_two_sub_b (m : ℕ) :
    ((nPattern nWord1324).avoidCount (m + 2) : ℤ) =
      4 * ((nPattern nWord1324).avoidCount (m + 1) : ℤ) -
        2 * ((nPattern nWord1324).avoidCount m : ℤ) - (b1324Count (m + 2) : ℤ) := by
  classical
  let S := (nPattern nWord1324).avoidFinset (m + 2)
  let P₁ : Equiv.Perm (Fin (m + 2)) → Prop := fun ω ↦ ω 0 = Fin.last (m + 1)
  let P₂ : Equiv.Perm (Fin (m + 2)) → Prop := fun ω ↦ ω 1 = Fin.last (m + 1)
  let P₃ : Equiv.Perm (Fin (m + 2)) → Prop := fun ω ↦
    ((ω 0).val = m ∨ (ω 1).val = m) ∧ (ω 0).val ≠ m + 1 ∧ (ω 1).val ≠ m + 1
  have hpart := card_partition_three S P₁ P₂ P₃
    (fun ω hω ↦ by
      have hge := front_ge_of_avoids_nWord1324 (mem_avoidFinset.mp hω)
      have hlt0 := (ω 0).isLt; have hlt1 := (ω 1).isLt
      by_cases hv0 : (ω 0).val = m + 1
      · exact Or.inl (Fin.ext hv0)
      · by_cases hv1 : (ω 1).val = m + 1
        · exact Or.inr (Or.inl (Fin.ext hv1))
        · exact Or.inr (Or.inr ⟨by omega, hv0, hv1⟩))
    (fun ω _ ⟨h1, h2⟩ ↦ by
      have : (0 : Fin (m + 2)).val = (1 : Fin (m + 2)).val :=
        congrArg Fin.val (ω.injective (h1.trans h2.symm))
      simp at this)
    (fun _ _ ⟨h1, _, h2, _⟩ ↦ h2 (congrArg Fin.val h1))
    (fun _ _ ⟨h1, _, _, h2⟩ ↦ h2 (congrArg Fin.val h1))
  have hc1 : (S.filter P₁).card = (nPattern nWord1324).avoidCount (m + 1) :=
    card_avoidFinset_nWord1324_zero_last (m + 1)
  have hc2 : (S.filter P₂).card = (nPattern nWord1324).avoidCount (m + 1) := by
    rw [avoidCount_def]
    exact card_eq_of_deletePos _ _ ⟨1, by omega⟩ (Fin.last (m + 1))
      (fun ω hω ↦ by
        rw [Finset.mem_filter, mem_avoidFinset] at hω
        exact ⟨hω.2, mem_avoidFinset.mpr (hω.1.deletePos _)⟩)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord1324_insertPosVal_one_last (mem_avoidFinset.mp hπ)),
        Equiv.Perm.insertPosVal_self ⟨1, by omega⟩ (Fin.last (m + 1)) π⟩)
  let U₀ := predLastInsertSet m 0 1
  let U₁ := predLastInsertSet m 1 0
  have hU0 : U₀.card = (avoidZeroNeLastFinset m).card :=
    card_predLastInsertSet (by simp)
  have hU1 : U₁.card = (avoidZeroNeLastFinset m).card :=
    card_predLastInsertSet (by simp)
  have hdisj : Disjoint U₀ U₁ := Finset.disjoint_left.mpr fun ω h0 h1 ↦ by
    have hv0 := (mem_predLastInsertSet.mp h0).1
    have hv1 := (mem_predLastInsertSet.mp h1).1
    have : (0 : Fin (m + 2)).val = (1 : Fin (m + 2)).val :=
      congrArg Fin.val (ω.injective (Fin.ext (hv0.trans hv1.symm)))
    simp at this
  have hU_card : (U₀ ∪ U₁).card = 2 * (avoidZeroNeLastFinset m).card := by
    rw [Finset.card_union_of_disjoint hdisj, hU0, hU1, two_mul]
  have hU_part := card_partition_two (U₀ ∪ U₁)
    (fun ω ↦ ω.AvoidsPosetPattern (nPattern nWord1324))
    (fun ω ↦ ω.ContainsPosetPattern (nPattern nWord1324))
    (fun ω _ ↦ by rw [Equiv.Perm.avoidsPosetPattern_iff]; exact em' _)
    (fun ω _ ⟨hav, hcont⟩ ↦ (Equiv.Perm.avoidsPosetPattern_iff _ _).mp hav hcont)
  have hU_av : (U₀ ∪ U₁).filter (fun ω ↦ ω.AvoidsPosetPattern (nPattern nWord1324)) =
      S.filter P₃ := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_union, mem_avoidFinset, mem_predLastInsertSet, S, P₃,
      U₀, U₁]
    constructor
    · rintro ⟨hmem | hmem, hav⟩
      · exact ⟨hav, Or.inl hmem.1, by omega, hmem.2.1⟩
      · exact ⟨hav, Or.inr hmem.1, hmem.2.1, by omega⟩
    · rintro ⟨hav, h0 | h1, hne0, hne1⟩
      · exact ⟨Or.inl ⟨h0, hne1, hav.deleteVal ⟨m, by omega⟩⟩, hav⟩
      · exact ⟨Or.inr ⟨h1, hne0, hav.deleteVal ⟨m, by omega⟩⟩, hav⟩
  have hU_bad : (U₀ ∪ U₁).filter (fun ω ↦ ω.ContainsPosetPattern (nPattern nWord1324)) =
      bad1324Finset m := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_union, mem_predLastInsertSet, mem_bad1324Finset,
      U₀, U₁]
    constructor
    · rintro ⟨hmem | hmem, hcont⟩
      · exact ⟨Or.inl hmem.1, by omega, hmem.2.1, hcont, hmem.2.2⟩
      · exact ⟨Or.inr hmem.1, hmem.2.1, by omega, hcont, hmem.2.2⟩
    · rintro ⟨h0 | h1, hne0, hne1, hcont, hdel⟩
      · exact ⟨Or.inl ⟨h0, hne1, hdel⟩, hcont⟩
      · exact ⟨Or.inr ⟨h1, hne0, hdel⟩, hcont⟩
  rw [hU_card, hU_av, hU_bad, ← b1324Count_add_two m] at hU_part
  have hT := card_avoidZeroNeLastFinset m
  have hS : S.card = (nPattern nWord1324).avoidCount (m + 2) := (avoidCount_def _ _).symm
  rw [hS, hc1, hc2] at hpart
  omega

private lemma pos_zero_of_mem_bad1324Finset {m : ℕ} {ω : Equiv.Perm (Fin (m + 2))}
    (hω : ω ∈ bad1324Finset m) : (ω 0).val = m := by
  rcases mem_bad1324Finset.mp hω with ⟨h01, _, _, hcont, hdel⟩
  rcases h01 with h0 | h1
  · exact h0
  · have hw1 : ω ⟨1, by omega⟩ = ⟨m, by omega⟩ := Fin.ext h1
    have hdel_pos : (ω.deletePos ⟨1, by omega⟩).AvoidsPosetPattern (nPattern nWord1324) := by
      rwa [← ω.symm_apply_eq.mpr hw1.symm, ← Equiv.Perm.deleteVal_def]
    exact absurd hcont ((Equiv.Perm.avoidsPosetPattern_iff _ _).mp
      (avoids_nWord1324_of_one_eq_pred_last hw1 hdel_pos))

private noncomputable def rBad1324Finset : (k : ℕ) → Finset (Equiv.Perm (Fin k))
  | 0 => ∅
  | k + 1 => by
    classical
    exact ((nPattern nWord1324).avoidFinset (k + 1)).filter fun π ↦
      ∃ i₁ i₃ : Fin (k + 1),
        i₁ < π.symm (Fin.last k) ∧ π.symm (Fin.last k) < i₃ ∧ π i₁ < π i₃

private noncomputable def rBad1324Count (k : ℕ) : ℕ := (rBad1324Finset k).card

private lemma mem_rBad1324Finset_succ {k : ℕ} {π : Equiv.Perm (Fin (k + 1))} :
    π ∈ rBad1324Finset (k + 1) ↔
      π.AvoidsPosetPattern (nPattern nWord1324) ∧
        ∃ i₁ i₃ : Fin (k + 1),
          i₁ < π.symm (Fin.last k) ∧ π.symm (Fin.last k) < i₃ ∧ π i₁ < π i₃ := by
  classical
  simp [rBad1324Finset]

private lemma b1324Count_eq_rBad1324Count (m : ℕ) :
    b1324Count (m + 2) = rBad1324Count (m + 1) := by
  rw [b1324Count_add_two, rBad1324Count]
  let valM : Fin (m + 2) := ⟨m, by omega⟩
  refine card_eq_of_deletePos (bad1324Finset m) (rBad1324Finset (m + 1)) 0 valM
    (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
  · have hw0 : ω 0 = valM := Fin.ext (pos_zero_of_mem_bad1324Finset hω)
    have hbad := mem_bad1324Finset.mp hω
    have hdel : (ω.deletePos 0).AvoidsPosetPattern (nPattern nWord1324) := by
      rw [← ω.symm_apply_eq.mpr hw0.symm, ← Equiv.Perm.deleteVal_def]; exact hbad.2.2.2.2
    refine ⟨hw0, mem_rBad1324Finset_succ.mpr ⟨hdel, ?_⟩⟩
    have hcont := hbad.2.2.2.1
    rw [containsPosetPattern_nWord1324_iff] at hcont
    rcases hcont with ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, _, hc3⟩
    have hi0 : i₀ = 0 := by
      by_contra hne0
      have hp0 : 0 < i₀ := Fin.pos_of_ne_zero hne0
      exact not_four_ne_pos_1324 hdel h01 h12 h23 hne0 (ne_of_gt (hp0.trans h01))
        (ne_of_gt ((hp0.trans h01).trans h12))
        (ne_of_gt (((hp0.trans h01).trans h12).trans h23)) hc1 (by assumption) hc3
    have hlt2 : m < (ω i₂).val := by simpa [hi0, hw0, valM] using Fin.lt_def.mp hc1
    have := (ω i₂).isLt
    have hwi2 : ω i₂ = Fin.last (m + 1) := Fin.ext (by simp; omega)
    have h01' : 0 < i₁ := hi0 ▸ h01
    obtain ⟨j₁, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt h01')
    obtain ⟨j₂, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt (h01'.trans h12))
    obtain ⟨j₃, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt ((h01'.trans h12).trans h23))
    have hj12 : j₁ < j₂ := (Fin.strictMono_succAbove 0).lt_iff_lt.mp h12
    have hj23 : j₂ < j₃ := (Fin.strictMono_succAbove 0).lt_iff_lt.mp h23
    have hdel2 : ω.deletePos 0 j₂ = Fin.last m := by
      apply (Fin.strictMono_succAbove valM).injective
      rw [← hw0, Equiv.Perm.succAbove_deletePos, hw0, hwi2, succAbove_val_last]
    rw [(ω.deletePos 0).symm_apply_eq.mpr hdel2.symm]
    exact ⟨j₁, j₃, hj12, hj23, (Equiv.Perm.deletePos_lt_iff ω 0 j₁ j₃).mpr hc3⟩
  · rcases mem_rBad1324Finset_succ.mp hπ with ⟨hav, j₁, j₃, hj1, hj3, hlt⟩
    let ω := Equiv.Perm.insertPosVal 0 valM π
    have hw0 : (ω 0).val = m := congrArg Fin.val (Equiv.Perm.insertPosVal_self 0 valM π)
    have hpi0 : π 0 ≠ Fin.last m := fun heq ↦
      ne_of_gt (lt_of_le_of_lt (Fin.zero_le j₁) hj1) (π.symm_apply_eq.mpr heq.symm)
    have hw1 : (ω 1).val ≠ m + 1 := fun hval ↦ by
      have hs := Equiv.Perm.insertPosVal_succAbove 0 valM π 0
      rw [Fin.succAbove_zero] at hs
      exact (succAbove_val_ne_last_iff (π 0)).mpr hpi0 (hs.symm.trans (Fin.ext hval))
    have hdel : (ω.deleteVal valM).AvoidsPosetPattern (nPattern nWord1324) := by
      rw [show ω.deleteVal valM = π from Equiv.Perm.deleteVal_insertPosVal 0 valM π]; exact hav
    refine mem_bad1324Finset.mpr ⟨Or.inl hw0, by rw [hw0]; omega, hw1, ?_, hdel⟩
    rw [containsPosetPattern_nWord1324_iff]
    let k := π.symm (Fin.last m)
    have hj1s : j₁.succ < k.succ := (Fin.strictMono_succAbove 0) hj1
    have hj3s : k.succ < j₃.succ := (Fin.strictMono_succAbove 0) hj3
    have hwk : ω k.succ = Fin.last (m + 1) := by
      have hs := Equiv.Perm.insertPosVal_succAbove 0 valM π k
      rw [Fin.succAbove_zero] at hs
      rw [hs, show π k = Fin.last m from π.apply_symm_apply _, succAbove_val_last]
    have hwj1 : ω j₁.succ < ω k.succ := by
      rw [hwk]
      exact lt_of_le_of_ne (Fin.le_last _) (hwk ▸ ω.injective.ne (ne_of_lt hj1s))
    have hw0k : ω 0 < ω k.succ := by
      rw [hwk]
      exact Fin.lt_def.mpr (by rw [hw0]; simp)
    have hw13 : ω j₁.succ < ω j₃.succ := by
      have h1 := Equiv.Perm.insertPosVal_succAbove 0 valM π j₁
      have h3 := Equiv.Perm.insertPosVal_succAbove 0 valM π j₃
      rw [Fin.succAbove_zero] at h1 h3
      rw [h1, h3]
      exact (Fin.strictMono_succAbove valM) hlt
    exact ⟨0, j₁.succ, k.succ, j₃.succ, Fin.succ_pos j₁, hj1s, hj3s, hw0k, hwj1, hw13⟩

private lemma rBad1324Count_one : rBad1324Count 1 = 0 := by
  rw [rBad1324Count, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  rcases (mem_rBad1324Finset_succ.mp hπ).2 with ⟨i₁, _, hi1, _⟩
  have h1 := i₁.isLt; have hk := (π.symm (Fin.last 0)).isLt
  have hlt : i₁.val < (π.symm (Fin.last 0)).val := hi1
  omega

private lemma rBad1324Count_two : rBad1324Count 2 = 0 := by
  rw [rBad1324Count, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  rcases (mem_rBad1324Finset_succ.mp hπ).2 with ⟨i₁, i₃, hi1, hi3, _⟩
  have h3 := i₃.isLt
  have hlt1 : i₁.val < (π.symm (Fin.last 1)).val := hi1
  have hlt3 : (π.symm (Fin.last 1)).val < i₃.val := hi3
  omega

private lemma rBad1324Count_three : rBad1324Count 3 = 1 := by
  let π₀ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hset : rBad1324Finset 3 = {π₀} := by
    ext π
    rw [Finset.mem_singleton, mem_rBad1324Finset_succ]
    constructor
    · rintro ⟨_, i₁, i₃, hi1, hi3, hlt⟩
      have hlt1 : i₁.val < (π.symm (Fin.last 2)).val := hi1
      have hlt3 : (π.symm (Fin.last 2)).val < i₃.val := hi3
      have := (π.symm (Fin.last 2)).isLt; have := i₁.isLt; have := i₃.isLt
      have hk_eq : π.symm (Fin.last 2) = 1 := Fin.ext (by change _ = 1; omega)
      have hp1 : π 1 = 2 := hk_eq ▸ π.apply_symm_apply (Fin.last 2)
      have hlt' : (π 0).val < (π 2).val := by
        rw [show i₁ = 0 from Fin.ext (by change i₁.val = 0; omega),
          show i₃ = 2 from Fin.ext (by change i₃.val = 2; omega)] at hlt
        exact hlt
      have hp0_ne : (π 0).val ≠ 2 := Fin.val_ne_of_ne fun heq ↦
        absurd (π.injective (heq.trans hp1.symm)) (by decide)
      have hp2_ne : (π 2).val ≠ 2 := Fin.val_ne_of_ne fun heq ↦
        absurd (π.injective (heq.trans hp1.symm)) (by decide)
      have := (π 0).isLt; have := (π 2).isLt
      have hp0 : π 0 = 0 := Fin.ext (by omega)
      have hp2 : π 2 = 1 := Fin.ext (by omega)
      ext x; fin_cases x
      · simpa using congrArg Fin.val (hp0.trans (by decide : (0 : Fin 3) = π₀ 0))
      · simpa using congrArg Fin.val (hp1.trans (by decide : (2 : Fin 3) = π₀ 1))
      · simpa using congrArg Fin.val (hp2.trans (by decide : (1 : Fin 3) = π₀ 2))
    · rintro rfl
      refine ⟨π₀.avoidsPosetPattern_of_lt (by rw [size_nPattern]; decide), 0, 2, ?_, ?_, ?_⟩ <;>
        decide
  rw [rBad1324Count, hset, Finset.card_singleton]

private lemma rBad1324Count_rec (k : ℕ) :
    rBad1324Count (k + 4) + (nPattern nWord1324).avoidCount (k + 2) =
      (nPattern nWord1324).avoidCount (k + 3) + rBad1324Count (k + 3) := by
  classical
  let B := rBad1324Finset (k + 4)
  let pos₁ : Fin (k + 4) := ⟨1, by omega⟩
  have hpart := card_partition_two B
    (fun π ↦ π.symm (Fin.last (k + 3)) = pos₁)
    (fun π ↦ 2 ≤ (π.symm (Fin.last (k + 3))).val)
    (fun π hπ ↦ by
      rcases (mem_rBad1324Finset_succ.mp hπ).2 with ⟨i₁, _, hi1, _⟩
      have hlt : i₁.val < (π.symm (Fin.last (k + 3))).val := hi1
      by_cases h1 : (π.symm (Fin.last (k + 3))).val = 1
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (by omega))
    (fun _ _ ⟨h1, h2⟩ ↦ by rw [h1] at h2; simp [pos₁] at h2)
  have hc1 : (B.filter fun π ↦ π.symm (Fin.last (k + 3)) = pos₁).card =
      (avoidZeroNeLastFinset (k + 2)).card := by
    refine card_eq_of_deletePos _ (avoidZeroNeLastFinset (k + 2)) pos₁ (Fin.last (k + 3))
      (fun π hπ ↦ ?_) (fun τ hτ ↦ ?_)
    · rw [Finset.mem_filter] at hπ
      have hB := mem_rBad1324Finset_succ.mp hπ.1
      have hp1 : π pos₁ = Fin.last (k + 3) := (π.symm_apply_eq.mp hπ.2).symm
      refine ⟨hp1, mem_avoidZeroNeLastFinset.mpr ⟨hB.1.deletePos pos₁, fun hz ↦ ?_⟩⟩
      rcases hB.2 with ⟨i₁, i₃, hi1, hi3, hlt⟩
      rw [hπ.2] at hi1 hi3
      have hi1_zero : i₁ = 0 := Fin.ext (by
        have : i₁.val < pos₁.val := hi1; change i₁.val < 1 at this; change i₁.val = 0; omega)
      have h0 : π 0 = ⟨k + 2, by omega⟩ := by
        have hs := Equiv.Perm.succAbove_deletePos π pos₁ 0
        rw [hp1, succAbove_one_zero, hz, succAbove_last_pred] at hs; exact hs.symm
      have hlt3 : k + 2 < (π i₃).val :=
        lt_of_eq_of_lt (congrArg Fin.val h0).symm (Fin.lt_def.mp (hi1_zero ▸ hlt))
      have := (π i₃).isLt
      exact ne_of_gt hi3 (π.injective (Fin.ext (by rw [hp1]; simp; omega)))
    · rcases mem_avoidZeroNeLastFinset.mp hτ with ⟨havτ, hneτ⟩
      let π := Equiv.Perm.insertPosVal pos₁ (Fin.last (k + 3)) τ
      have hsymm : π.symm (Fin.last (k + 3)) = pos₁ :=
        Equiv.Perm.insertPosVal_symm_self pos₁ _ τ
      let j := τ.symm (Fin.last (k + 2))
      have hj0 : j ≠ 0 := fun heq ↦ hneτ (τ.symm_apply_eq.mp heq).symm
      have hp0 : (π 0).val < k + 2 := by
        have hs := Equiv.Perm.insertPosVal_succAbove pos₁ (Fin.last (k + 3)) τ 0
        rw [succAbove_one_zero] at hs
        change π 0 = (Fin.last (k + 3)).succAbove (τ 0) at hs
        rw [hs, val_succAbove]
        have hlt2 : (τ 0).val < k + 2 :=
          lt_of_le_of_ne (Nat.le_of_lt_succ (τ 0).isLt) (Fin.val_ne_of_ne hneτ)
        change (if (τ 0).val < k + 3 then (τ 0).val else (τ 0).val + 1) < k + 2
        split_ifs <;> omega
      have hpj : π j.succ = ⟨k + 2, by omega⟩ := by
        have hs := Equiv.Perm.insertPosVal_succAbove pos₁ (Fin.last (k + 3)) τ j
        rw [Fin.succAbove_of_le_castSucc pos₁ j (Fin.le_def.mpr (by
          have := Fin.pos_of_ne_zero hj0; change 1 ≤ j.val; omega)),
          show τ j = Fin.last (k + 2) from τ.apply_symm_apply _] at hs
        exact hs.trans succAbove_last_pred
      refine Finset.mem_filter.mpr ⟨mem_rBad1324Finset_succ.mpr
        ⟨avoids_nWord1324_insertPosVal_one_last havτ, 0, j.succ, ?_, ?_, ?_⟩, hsymm⟩
      · rw [hsymm]; exact Fin.lt_def.mpr (by simp [pos₁])
      · rw [hsymm]; exact Fin.lt_def.mpr (by
          have := Fin.pos_of_ne_zero hj0; change 1 < j.val + 1; omega)
      · rw [hpj]; exact Fin.lt_def.mpr hp0
  let valK : Fin (k + 4) := ⟨k + 2, by omega⟩
  have hc2 : (B.filter fun π ↦ 2 ≤ (π.symm (Fin.last (k + 3))).val).card =
      rBad1324Count (k + 3) := by
    rw [rBad1324Count]
    refine card_eq_of_deletePos _ (rBad1324Finset (k + 3)) pos₁ valK
      (fun π hπ ↦ ?_) (fun τ hτ ↦ ?_)
    · rw [Finset.mem_filter] at hπ
      have hB := mem_rBad1324Finset_succ.mp hπ.1
      have hge := front_ge_of_avoids_nWord1324 hB.1
      have hne0 : (π 0).val ≠ k + 3 := fun hv ↦ by
        have h0 : (π.symm (Fin.last (k + 3))).val = 0 :=
          (congrArg Fin.val (π.symm_apply_eq.mpr
            (Fin.ext (hv.trans (Fin.val_last _).symm)).symm)).trans (Fin.val_zero _)
        have : 2 ≤ (π.symm (Fin.last (k + 3))).val := hπ.2; omega
      have hne1 : (π 1).val ≠ k + 3 := fun hv ↦ by
        have h1 : (π.symm (Fin.last (k + 3))).val = 1 :=
          (congrArg Fin.val (π.symm_apply_eq.mpr
            (Fin.ext (hv.trans (Fin.val_last _).symm)).symm)).trans (Fin.val_one _)
        have : 2 ≤ (π.symm (Fin.last (k + 3))).val := hπ.2; omega
      rcases hB.2 with ⟨i₁, i₃, hi1, hi3, hlt⟩
      let i := π.symm (Fin.last (k + 3))
      have hi_ge : 2 ≤ i.val := hπ.2
      have hpi : π i = Fin.last (k + 3) := π.apply_symm_apply _
      have hpiv : (π i).val = k + 3 := congrArg Fin.val hpi
      have h0_ne_k2 : (π 0).val ≠ k + 2 := fun hv0 ↦ by
        have hi1_ne0 : i₁ ≠ 0 := fun hz ↦ by
          have hlt3 : k + 2 < (π i₃).val := by rw [← hv0]; exact hz ▸ hlt
          have := (π i₃).isLt
          have hi3v : (π i₃).val = k + 3 := by omega
          exact ne_of_gt hi3 (π.injective (Fin.ext (hi3v.trans hpiv.symm)))
        have hw0i : π 0 < π i := Fin.lt_def.mpr (by have := (π 0).isLt; omega)
        have hw1i : π i₁ < π i := by
          rw [hpi]; exact lt_of_le_of_ne (Fin.le_last _) (hpi ▸ π.injective.ne (ne_of_lt hi1))
        exact (Equiv.Perm.avoidsPosetPattern_iff _ _).mp hB.1
          ((containsPosetPattern_nWord1324_iff π).mpr
            ⟨0, i₁, i, i₃, Fin.pos_of_ne_zero hi1_ne0, hi1, hi3, hw0i, hw1i, hlt⟩)
      have := (π 0).isLt; have := (π 1).isLt
      have hp1 : π pos₁ = valK := Fin.ext (by change (π 1).val = k + 2; omega)
      have hi1_ne1 : i₁ ≠ pos₁ := fun heq ↦ by
        have hpi1v : (π i₁).val = k + 2 := congrArg Fin.val (heq ▸ hp1)
        have hlt3 : k + 2 < (π i₃).val := by rw [← hpi1v]; exact hlt
        have := (π i₃).isLt
        have hi3v : (π i₃).val = k + 3 := by omega
        exact ne_of_gt hi3 (π.injective (Fin.ext (hi3v.trans hpiv.symm)))
      obtain ⟨j₁, rfl⟩ := Fin.exists_succAbove_eq hi1_ne1
      obtain ⟨j₂, hj2⟩ := Fin.exists_succAbove_eq
        (Fin.ne_of_val_ne (show i.val ≠ pos₁.val by change i.val ≠ 1; omega))
      obtain ⟨j₃, rfl⟩ := Fin.exists_succAbove_eq (Fin.ne_of_val_ne (by
        have : i.val < i₃.val := hi3; change i₃.val ≠ pos₁.val; change i₃.val ≠ 1; omega))
      have hdel2 : π.deletePos pos₁ j₂ = Fin.last (k + 2) := by
        apply (Fin.strictMono_succAbove valK).injective
        rw [← hp1, Equiv.Perm.succAbove_deletePos, hj2, hpi, hp1]
        exact succAbove_val_last.symm
      have hsymm2 : (π.deletePos pos₁).symm (Fin.last (k + 2)) = j₂ :=
        (π.deletePos pos₁).symm_apply_eq.mpr hdel2.symm
      refine ⟨hp1, mem_rBad1324Finset_succ.mpr ⟨hB.1.deletePos pos₁, j₁, j₃, ?_, ?_, ?_⟩⟩
      · rw [hsymm2]; exact (Fin.strictMono_succAbove pos₁).lt_iff_lt.mp (hj2.symm ▸ hi1)
      · rw [hsymm2]; exact (Fin.strictMono_succAbove pos₁).lt_iff_lt.mp (hj2.symm ▸ hi3)
      · exact (Equiv.Perm.deletePos_lt_iff π pos₁ j₁ j₃).mpr hlt
    · rcases mem_rBad1324Finset_succ.mp hτ with ⟨hav, j₁, j₃, hj1, hj3, hlt⟩
      let π := Equiv.Perm.insertPosVal pos₁ valK τ
      let j₂ := τ.symm (Fin.last (k + 2))
      have hsj2 : pos₁.succAbove j₂ = j₂.succ := Fin.succAbove_of_le_castSucc pos₁ j₂
        (Fin.le_def.mpr (by have : j₁.val < j₂.val := hj1; change 1 ≤ j₂.val; omega))
      have hpi2 : π j₂.succ = Fin.last (k + 3) := by
        have hs := Equiv.Perm.insertPosVal_succAbove pos₁ valK τ j₂
        rw [hsj2, show τ j₂ = Fin.last (k + 2) from τ.apply_symm_apply _] at hs
        exact hs.trans succAbove_val_last
      have hsymm : π.symm (Fin.last (k + 3)) = j₂.succ := π.symm_apply_eq.mpr hpi2.symm
      have hdel_eq : π.deletePos ⟨1, by omega⟩ = τ := Equiv.Perm.deletePos_insertPosVal pos₁ valK τ
      have hav_π : π.AvoidsPosetPattern (nPattern nWord1324) :=
        avoids_nWord1324_of_one_eq_pred_last (m := k + 2)
          (Equiv.Perm.insertPosVal_self pos₁ valK τ) (hdel_eq ▸ hav)
      have hltp : π (pos₁.succAbove j₁) < π (pos₁.succAbove j₃) := by
        rw [Equiv.Perm.insertPosVal_succAbove, Equiv.Perm.insertPosVal_succAbove]
        exact (Fin.strictMono_succAbove valK) hlt
      refine Finset.mem_filter.mpr ⟨mem_rBad1324Finset_succ.mpr
        ⟨hav_π, pos₁.succAbove j₁, pos₁.succAbove j₃, ?_, ?_, hltp⟩, ?_⟩
      · rw [hsymm]; exact hsj2 ▸ (Fin.strictMono_succAbove pos₁) hj1
      · rw [hsymm]; exact hsj2 ▸ (Fin.strictMono_succAbove pos₁) hj3
      · rw [hsymm]; change 2 ≤ j₂.val + 1; have : j₁.val < j₂.val := hj1; omega
  have hT := card_avoidZeroNeLastFinset (k + 2)
  have hcnt : (nPattern nWord1324).avoidCount (k + 2 + 1) =
      (nPattern nWord1324).avoidCount (k + 3) := rfl
  rw [hcnt] at hT
  have hB : B.card = rBad1324Count (k + 4) := rfl
  rw [hB, hc1, hc2] at hpart
  omega

private lemma one_le_avoidCount_nWord1324 (k : ℕ) : 1 ≤ (nPattern nWord1324).avoidCount k := by
  rw [avoidCount_def]
  refine Finset.card_pos.mpr ⟨Fin.revPerm, mem_avoidFinset.mpr ?_⟩
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1324_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, _, hc1, _, _⟩
  exact lt_asymm (h01.trans h12) (Fin.rev_lt_rev.mp hc1)

private lemma rBad1324Count_succ_add_one (k : ℕ) :
    rBad1324Count (k + 1) + 1 = (nPattern nWord1324).avoidCount k := by
  match k with
  | 0 => simp [rBad1324Count_one]
  | 1 => simp [rBad1324Count_two]
  | 2 => simp [rBad1324Count_three]
  | m + 3 =>
    have ih := rBad1324Count_succ_add_one (m + 2)
    have hrec := rBad1324Count_rec m
    have h1 : rBad1324Count (m + 2 + 1) = rBad1324Count (m + 3) := rfl
    have h2 : rBad1324Count (m + 3 + 1) = rBad1324Count (m + 4) := rfl
    rw [h1] at ih; rw [h2]; omega

private lemma b1324Count_add_two_eq_int (m : ℕ) :
    (b1324Count (m + 2) : ℤ) = ((nPattern nWord1324).avoidCount m : ℤ) - 1 := by
  have h1 := one_le_avoidCount_nWord1324 m
  have h2 : rBad1324Count (m + 1) = (nPattern nWord1324).avoidCount m - 1 := by
    have := rBad1324Count_succ_add_one m; omega
  rw [b1324Count_eq_rBad1324Count, h2, Int.ofNat_sub h1]
  simp

/-- Linear avoidance recurrence `a(n) = 4 a(n - 1) - 3 a(n - 2) + 1` (`n ≥ 2`) for the
N-pattern `nPattern nWord1324`. -/
theorem avoidCount_nWord1324_rec {n : ℕ} (hn : 2 ≤ n) :
    ((nPattern nWord1324).avoidCount n : ℤ) =
      4 * ((nPattern nWord1324).avoidCount (n - 1) : ℤ) -
        3 * ((nPattern nWord1324).avoidCount (n - 2) : ℤ) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  linarith [avoidCount_nWord1324_eq_four_sub_two_sub_b m, b1324Count_add_two_eq_int m]

/-- Closed-form avoidance count `a(n) = (3 ^ n + 3 - 2 * n) / 4` for `nPattern nWord1324`. -/
theorem avoidCount_nWord1324 (n : ℕ) :
    (nPattern nWord1324).avoidCount n = (3 ^ n + 3 - 2 * n) / 4 :=
  avoidCount_classOne (avoidCount_nPattern_one nWord1324) (fun _ hk ↦ avoidCount_nWord1324_rec hk) n

/-- Rational closed-form avoidance count `a(n) = (3 ^ n - 2 * n + 3) / 4` for
`nPattern nWord1324`. -/
theorem avoidCount_nWord1324_rat (n : ℕ) :
    ((nPattern nWord1324).avoidCount n : ℚ) = ((3 : ℚ) ^ n - 2 * (n : ℚ) + 3) / 4 :=
  avoidCount_classOne_rat (avoidCount_nPattern_one nWord1324)
    (fun _ hk ↦ avoidCount_nWord1324_rec hk) n

/-- Polynomial ordinary generating function identity
`(1 - 3 X) (1 - X)^2 A(X) = (1 - 2 X)^2` for `nPattern nWord1324`. -/
theorem mul_avoidOgf_nWord1324 :
    (1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2 * (nPattern nWord1324).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 :=
  mul_avoidOgf_classOne (avoidCount_nPattern_one nWord1324) (fun _ hk ↦ avoidCount_nWord1324_rec hk)

/-- Rational ordinary generating function `A(X) = (1 - 2 X)^2 * ((1 - 3 X) (1 - X)^2)⁻¹` for
`nPattern nWord1324`. -/
theorem avoidOgf_nWord1324 :
    (nPattern nWord1324).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 * ((1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2)⁻¹ :=
  avoidOgf_classOne (avoidCount_nPattern_one nWord1324) (fun _ hk ↦ avoidCount_nWord1324_rec hk)

/-- Non-trivial Wilf-equivalence between `nPattern nWord1324` and `nPattern nWord2134`. -/
theorem isWilfEquivalent_nWord1324_nWord2134 :
    (nPattern nWord1324).IsWilfEquivalent (nPattern nWord2134) := by
  rw [isWilfEquivalent_def]
  intro n
  exact (avoidCount_nWord1324 n).trans (avoidCount_nWord2134 n).symm

/-- Every N-word in the dihedral orbit `{1324, 4231}` of `nWord1324` defines an N-pattern
Wilf-equivalent to `nPattern nWord1324`. -/
theorem isWilfEquivalent_of_mem_nWordOrbit_nWord1324 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord1324, nWord4231} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).IsWilfEquivalent (nPattern nWord1324) := by
  rw [← nWordOrbit_tableOne_rows.2.2.2.1] at hw
  exact isWilfEquivalent_of_mem_nWordOrbit hw

/-- Closed-form avoidance count `(3 ^ n + 3 - 2 * n) / 4` for every N-word in `{1324, 4231}`. -/
theorem avoidCount_of_mem_nWordOrbit_nWord1324 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord1324, nWord4231} : Finset (Equiv.Perm (Fin 4)))) (n : ℕ) :
    (nPattern w).avoidCount n = (3 ^ n + 3 - 2 * n) / 4 := by
  rw [(isWilfEquivalent_def _ _).mp (isWilfEquivalent_of_mem_nWordOrbit_nWord1324 hw) n,
    avoidCount_nWord1324]

/-- Rational ordinary generating function `(1 - 2 X)^2 * ((1 - 3 X) (1 - X)^2)⁻¹` for every
N-word in `{1324, 4231}`. -/
theorem avoidOgf_of_mem_nWordOrbit_nWord1324 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord1324, nWord4231} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 * ((1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2)⁻¹ := by
  rw [(isWilfEquivalent_iff_avoidOgf_eq _ _).mp
    (isWilfEquivalent_of_mem_nWordOrbit_nWord1324 hw), avoidOgf_nWord1324]

end Pattern1324

end Papers.arxiv_2204_08936
