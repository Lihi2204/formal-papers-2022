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
# Wilf-Equivalence Class 2 of N-Patterns: `1423`

Bijective enumeration, closed-form binomial sum, ordinary generating function, dihedral
symmetry-orbit corollaries, and the `n = 2` boundary erratum for the N-pattern `nPattern nWord1423`
(`{1423, 4132, 2314, 3241}`) from Section 3 (Theorem 3.7, , lines 1020–1056;
Table 1 Wilf-class 2 row 2, lines 751–807) of Sergey Kitaev and Artem Pyatkin, *On permutations
avoiding partially ordered patterns defined by bipartite graphs* (`arXiv:2204.08936`,
`main.tex`), formalized under standard Lean axioms.

## Main declarations

- `avoidCount_nWord1423_rec`: linear recurrence
  `a(n) = 4 a(n - 1) - 3 a(n - 2) + a(n - 3)` for all `n ≥ 3`.
- `avoidCount_nWord1423_erratum_two`: explicit disproof of the paper's `n ≥ 2` bound at `n = 2`
  under `a(-1) = 0` (`4 a(1) - 3 a(0) + a(-1) = 1 ≠ 2 = a(2)`).
- `avoidCount_nWord1423`, `avoidCount_nWord1423_init`, `mul_avoidOgf_nWord1423`,
  `avoidOgf_nWord1423`: binomial-sum closed form $\sum_{i=0}^{n-1} \binom{n+2i-1}{3i}$
  (`n ≥ 1`), initial counts `1, 1, 2, 6, 19, 60`, and rational ordinary generating function
  `(1 - 3 X + X^2) / (1 - 4 X + 3 X^2 - X^3)` for `nPattern nWord1423`.
- `isWilfEquivalent_of_mem_nWordOrbit_nWord1423`, `avoidCount_of_mem_nWordOrbit_nWord1423`,
  `avoidOgf_of_mem_nWordOrbit_nWord1423`: dihedral orbit corollaries for
  `{1423, 4132, 2314, 3241}`.

## Source correspondence

Corresponds to Section 3 Theorem 3.7 (, lines 1020–1056), Theorem 1.2
(, lines 454–460), and Table 1 Wilf-class 2 row 2 (,
lines 751–807) of `main.tex` (`arXiv:2204.08936`).

## Formalization Notes

Theorem 3.7 (, line 1035) states `a(n) = 4 a(n - 1) - 3 a(n - 2) + a(n - 3)`
for `n ≥ 2`. At `n = 2`, the true avoidance count is `a(2) = 2`, whereas under the standard
combinatorial boundary convention `a(k) = 0` for `k < 0` the right-hand side evaluates to
`4 a(1) - 3 a(0) + a(-1) = 4 - 3 + 0 = 1 ≠ 2`. The recurrence holds for all `n ≥ 3`
(`avoidCount_nWord1423_rec`), and the `n = 2` failure is recorded in
`avoidCount_nWord1423_erratum_two`.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section Pattern1423

private noncomputable def b1423FinsetTwo (m : ℕ) : Finset (Equiv.Perm (Fin (m + 2))) := by
  classical
  exact ((nPattern nWord1423).avoidFinset (m + 2)).filter fun ω ↦
    (ω 0).val = m ∧ ω 1 ≠ Fin.last (m + 1)

private noncomputable def b1423CountTwo (m : ℕ) : ℕ := (b1423FinsetTwo m).card

private lemma b1423CountTwo_zero : b1423CountTwo 0 = 0 := by
  classical
  unfold b1423CountTwo b1423FinsetTwo
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _ ⟨h0, h1⟩
  have := (ω 1).isLt
  have hne : (ω 1).val ≠ (ω 0).val := fun heq ↦
    absurd (ω.injective (Fin.ext heq)) (by decide)
  exact h1 (Fin.ext (by change (ω 1).val = 1; omega))

private lemma val_succAbove_last {k : ℕ} (x : Fin (k + 1)) :
    ((Fin.last (k + 1)).succAbove x).val = x.val := by
  rw [val_succAbove, Fin.val_last]
  simp [x.isLt]

private lemma succ_zero_eq_one (k : ℕ) : Fin.succ (0 : Fin (k + 1)) = 1 := by
  ext; simp

private lemma succ_one_eq_two (k : ℕ) : Fin.succ (1 : Fin (k + 2)) = ⟨2, by omega⟩ := by
  ext; simp

private lemma one_succAbove_zero (m : ℕ) :
    (⟨1, by omega⟩ : Fin (m + 2)).succAbove (0 : Fin (m + 1)) = 0 := by
  ext; rw [val_succAbove]; simp

private lemma not_four_ne_1423 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))} {pos : Fin (m + 1)}
    (hav : (ω.deletePos pos).AvoidsPosetPattern (nPattern nWord1423))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ pos) (hne1 : j₁ ≠ pos) (hne2 : j₂ ≠ pos) (hne3 : j₃ ≠ pos)
    (hc1 : ω j₀ < ω j₃) (hc2 : ω j₁ < ω j₃) (hc3 : ω j₁ < ω j₂) : False := by
  have hw0 : nWord1423 0 = 0 := by decide
  have hw1 : nWord1423 1 = 3 := by decide
  have hw2 : nWord1423 2 = 1 := by decide
  have hw3 : nWord1423 3 = 2 := by decide
  exact not_four_ne_of_avoids_deletePos hav h01 h12 h23 hne0 hne1 hne2 hne3
    (by simpa [hw0, hw1]) (by simpa [hw2, hw1]) (by simpa [hw2, hw3])

private lemma not_four_ne_zero_1423 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    (hav : (ω.deletePos 0).AvoidsPosetPattern (nPattern nWord1423))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ 0) (hc1 : ω j₀ < ω j₃) (hc2 : ω j₁ < ω j₃) (hc3 : ω j₁ < ω j₂) : False := by
  have hp0 : 0 < j₀ := Fin.pos_of_ne_zero hne0
  exact not_four_ne_1423 hav h01 h12 h23 hne0 (ne_of_gt (hp0.trans h01))
    (ne_of_gt ((hp0.trans h01).trans h12))
    (ne_of_gt (((hp0.trans h01).trans h12).trans h23)) hc1 hc2 hc3

private lemma avoids_nWord1423_insertPosVal_zero_last {m : ℕ} {π : Equiv.Perm (Fin m)}
    (hπ : π.AvoidsPosetPattern (nPattern nWord1423)) :
    (Equiv.Perm.insertPosVal 0 (Fin.last m) π).AvoidsPosetPattern (nPattern nWord1423) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1423_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let ω := Equiv.Perm.insertPosVal 0 (Fin.last m) π
  have hdel : (ω.deletePos 0).AvoidsPosetPattern (nPattern nWord1423) := by simpa [ω] using hπ
  by_cases hi0 : i₀ = 0
  · have hw0 : (ω 0).val = m := congrArg Fin.val (Equiv.Perm.insertPosVal_self 0 (Fin.last m) π)
    have hlt : (ω 0).val < (ω i₃).val := hi0 ▸ hc1
    have := (ω i₃).isLt
    omega
  · exact not_four_ne_zero_1423 hdel h01 h12 h23 hi0 hc1 hc2 hc3

private lemma avoids_nWord1423_insertPosVal_one_last {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (hπ : π.AvoidsPosetPattern (nPattern nWord1423)) :
    (Equiv.Perm.insertPosVal ⟨1, by omega⟩ (Fin.last (m + 1)) π).AvoidsPosetPattern
      (nPattern nWord1423) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1423_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let pos : Fin (m + 2) := ⟨1, by omega⟩
  let ω := Equiv.Perm.insertPosVal pos (Fin.last (m + 1)) π
  have hdel : (ω.deletePos pos).AvoidsPosetPattern (nPattern nWord1423) := by simpa [ω] using hπ
  have hwpos : (ω pos).val = m + 1 :=
    congrArg Fin.val (Equiv.Perm.insertPosVal_self pos (Fin.last (m + 1)) π)
  have hne2 : i₂ ≠ pos := Fin.ne_of_val_ne (by
    have := Fin.lt_def.mp h01; have := Fin.lt_def.mp h12; change i₂.val ≠ 1; omega)
  have hne3 : i₃ ≠ pos := Fin.ne_of_val_ne (by
    have := Fin.lt_def.mp h01; have := Fin.lt_def.mp h12; have := Fin.lt_def.mp h23
    change i₃.val ≠ 1; omega)
  by_cases hi0 : i₀ = pos
  · have hlt : (ω pos).val < (ω i₃).val := hi0 ▸ hc1
    have := (ω i₃).isLt
    omega
  · by_cases hi1 : i₁ = pos
    · have hlt : (ω pos).val < (ω i₃).val := hi1 ▸ hc2
      have := (ω i₃).isLt
      omega
    · exact not_four_ne_1423 hdel h01 h12 h23 hi0 hi1 hne2 hne3 hc1 hc2 hc3

private lemma avoids_nWord1423_insertPosVal_one_penult {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (hπ : π.AvoidsPosetPattern (nPattern nWord1423)) (h0 : π 0 ≠ Fin.last m) :
    (Equiv.Perm.insertPosVal ⟨1, by omega⟩ ⟨m, by omega⟩ π).AvoidsPosetPattern
      (nPattern nWord1423) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1423_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let pos : Fin (m + 2) := ⟨1, by omega⟩
  let ω := Equiv.Perm.insertPosVal pos ⟨m, by omega⟩ π
  have hdel : (ω.deletePos pos).AvoidsPosetPattern (nPattern nWord1423) := by simpa [ω] using hπ
  have hwpos : (ω pos).val = m :=
    congrArg Fin.val (Equiv.Perm.insertPosVal_self pos ⟨m, by omega⟩ π)
  have hne2 : i₂ ≠ pos := Fin.ne_of_val_ne (by
    have := Fin.lt_def.mp h01; have := Fin.lt_def.mp h12; change i₂.val ≠ 1; omega)
  have hne3 : i₃ ≠ pos := Fin.ne_of_val_ne (by
    have := Fin.lt_def.mp h01; have := Fin.lt_def.mp h12; have := Fin.lt_def.mp h23
    change i₃.val ≠ 1; omega)
  by_cases hi1 : i₁ = pos
  · have hlt2 : (ω pos).val < (ω i₂).val := hi1 ▸ hc3
    have hlt3 : (ω pos).val < (ω i₃).val := hi1 ▸ hc2
    have := (ω i₂).isLt; have := (ω i₃).isLt
    exact absurd (ω.injective (Fin.ext (by omega))) (ne_of_lt h23)
  · by_cases hi0 : i₀ = pos
    · have hw0 : (ω 0).val < m := by
        have hs := congrArg Fin.val (Equiv.Perm.insertPosVal_succAbove pos
          (⟨m, by omega⟩ : Fin (m + 2)) π 0)
        rw [one_succAbove_zero, val_succAbove] at hs
        have hltm : (π 0).val < m :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (π 0).isLt) fun heq ↦ h0 (Fin.ext heq)
        change (ω 0).val = _ at hs
        simp only [hltm, ↓reduceIte] at hs; omega
      have h0_lt1 : (0 : Fin (m + 2)) < i₁ := Fin.lt_def.mpr (by
        have h1 : pos.val < i₁.val := hi0 ▸ h01
        change 0 < i₁.val; omega)
      have h0_ne : (0 : Fin (m + 2)) ≠ pos := Fin.ne_of_val_ne (by change 0 ≠ 1; omega)
      have h0_lt3 : ω 0 < ω i₃ := Fin.lt_def.mpr (by
        have hlt : (ω pos).val < (ω i₃).val := hi0 ▸ hc1
        omega)
      exact not_four_ne_1423 hdel h0_lt1 h12 h23 h0_ne hi1 hne2 hne3 h0_lt3 hc2 hc3
    · exact not_four_ne_1423 hdel h01 h12 h23 hi0 hi1 hne2 hne3 hc1 hc2 hc3

private lemma avoids_nWord1423_insertPosVal_zero_penult {m : ℕ}
    {π : Equiv.Perm (Fin (m + 2))} (hπ : π ∈ b1423FinsetTwo m) :
    (Equiv.Perm.insertPosVal 0 ⟨m + 1, by omega⟩ π).AvoidsPosetPattern (nPattern nWord1423) := by
  classical
  unfold b1423FinsetTwo at hπ
  rw [Finset.mem_filter, mem_avoidFinset] at hπ
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1423_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let ω := Equiv.Perm.insertPosVal 0 (⟨m + 1, by omega⟩ : Fin (m + 3)) π
  have hdel : (ω.deletePos 0).AvoidsPosetPattern (nPattern nWord1423) := by simpa [ω] using hπ.1
  by_cases hi0 : i₀ = 0
  · have hw0 : (ω 0).val = m + 1 := congrArg Fin.val (Equiv.Perm.insertPosVal_self 0 _ π)
    have hlt3 : (ω 0).val < (ω i₃).val := hi0 ▸ hc1
    have := (ω i₃).isLt
    have hwl : (ω i₃).val = m + 2 := by omega
    have hw1 : (ω ⟨1, by omega⟩).val = m := by
      have hs := congrArg Fin.val (Equiv.Perm.insertPosVal_succAbove 0
        (⟨m + 1, by omega⟩ : Fin (m + 3)) π 0)
      change (ω ⟨1, by omega⟩).val = _ at hs
      rw [val_succAbove] at hs
      simp only [hπ.2.1] at hs; split_ifs at hs <;> omega
    by_cases hi1 : i₁ = ⟨1, by omega⟩
    · have hlt2 : (ω ⟨1, by omega⟩).val < (ω i₂).val := hi1 ▸ hc3
      have := (ω i₂).isLt
      have h0_lt2 : 0 < i₂.val := Nat.lt_trans (by simpa using Fin.lt_def.mp (hi0 ▸ h01)) h12
      have h2_lt3 : i₂.val < i₃.val := h23
      have hne0 : (ω i₂).val ≠ m + 1 := fun heq ↦
        absurd (congrArg Fin.val (ω.injective (Fin.ext (heq.trans hw0.symm)))) (by omega)
      have hne3 : (ω i₂).val ≠ m + 2 := fun heq ↦
        absurd (congrArg Fin.val (ω.injective (Fin.ext (heq.trans hwl.symm)))) (by omega)
      omega
    · have h1_lt : (⟨1, by omega⟩ : Fin (m + 3)) < i₁ := Fin.lt_def.mpr (by
        have h0v : 0 < i₁.val := by simpa using Fin.lt_def.mp (hi0 ▸ h01)
        have hne1 : i₁.val ≠ 1 := fun heq ↦ hi1 (Fin.ext heq)
        change 1 < i₁.val; omega)
      have h1_lt3 : ω ⟨1, by omega⟩ < ω i₃ := Fin.lt_def.mpr (by omega)
      exact not_four_ne_zero_1423 hdel h1_lt h12 h23
        (Fin.ne_of_val_ne (by change 1 ≠ 0; omega)) h1_lt3 hc2 hc3
  · exact not_four_ne_zero_1423 hdel h01 h12 h23 hi0 hc1 hc2 hc3

private lemma avoids_nWord1423_insertPosVal_two_last {m : ℕ} {π : Equiv.Perm (Fin (m + 2))}
    (hπ : π.AvoidsPosetPattern (nPattern nWord1423)) (h0 : π 0 = Fin.last (m + 1)) :
    (Equiv.Perm.insertPosVal ⟨2, by omega⟩ (Fin.last (m + 2)) π).AvoidsPosetPattern
      (nPattern nWord1423) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1423_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let pos : Fin (m + 3) := ⟨2, by omega⟩
  let ω := Equiv.Perm.insertPosVal pos (Fin.last (m + 2)) π
  have hdel : (ω.deletePos pos).AvoidsPosetPattern (nPattern nWord1423) := by simpa [ω] using hπ
  have hwpos : (ω pos).val = m + 2 :=
    congrArg Fin.val (Equiv.Perm.insertPosVal_self pos (Fin.last (m + 2)) π)
  have hne3 : i₃ ≠ pos := Fin.ne_of_val_ne (by
    have := Fin.lt_def.mp h01; have := Fin.lt_def.mp h12; have := Fin.lt_def.mp h23
    change i₃.val ≠ 2; omega)
  by_cases hi0 : i₀ = pos
  · have : (ω pos).val < (ω i₃).val := hi0 ▸ hc1; have := (ω i₃).isLt; omega
  · by_cases hi1 : i₁ = pos
    · have : (ω pos).val < (ω i₃).val := hi1 ▸ hc2; have := (ω i₃).isLt; omega
    · by_cases hi2 : i₂ = pos
      · have h0v : i₀.val < i₁.val := h01
        have h1v : i₁.val < 2 := Fin.lt_def.mp (hi2 ▸ h12)
        have hi0z : i₀ = 0 := Fin.ext (show i₀.val = 0 by omega)
        have hw0 : (ω 0).val = m + 1 := by
          have hs := congrArg Fin.val (Equiv.Perm.insertPosVal_succAbove pos
            (Fin.last (m + 2)) π 0)
          change (ω 0).val = _ at hs
          rw [h0, val_succAbove_last, Fin.val_last] at hs
          exact hs
        have h2v : 2 < i₃.val := Fin.lt_def.mp (hi2 ▸ h23)
        have hne0 : (ω i₃).val ≠ m + 1 := fun heq ↦
          absurd (congrArg Fin.val (ω.injective (Fin.ext (heq.trans hw0.symm)))) (by omega)
        have hne2 : (ω i₃).val ≠ m + 2 := fun heq ↦
          absurd (congrArg Fin.val (ω.injective (Fin.ext (heq.trans hwpos.symm)))) (by omega)
        have hlt3 : (ω 0).val < (ω i₃).val := hi0z ▸ hc1
        have := (ω i₃).isLt
        omega
      · exact not_four_ne_1423 hdel h01 h12 h23 hi0 hi1 hi2 hne3 hc1 hc2 hc3

private lemma first_two_ge_of_avoids_nWord1423 {m : ℕ}
    {ω : Equiv.Perm (Fin (m + 2))} (hω : ω.AvoidsPosetPattern (nPattern nWord1423)) :
    m ≤ (ω 0).val ∨ m ≤ (ω 1).val := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1⟩
  let i := ω.symm (Fin.last (m + 1))
  let j := ω.symm ⟨m, by omega⟩
  have hi_val : (ω i).val = m + 1 := by simp [i]
  have hj_val : (ω j).val = m := by simp [j]
  have hi0 := symm_val_ne_of_val_ne ω (Fin.last (m + 1)) 0 (show _ ≠ m + 1 by omega)
  have hi1 := symm_val_ne_of_val_ne ω (Fin.last (m + 1)) 1 (show (ω 1).val ≠ m + 1 by omega)
  have hj0 := symm_val_ne_of_val_ne ω ⟨m, by omega⟩ 0 (show _ ≠ m by omega)
  have hj1 := symm_val_ne_of_val_ne ω ⟨m, by omega⟩ 1 (show (ω 1).val ≠ m by omega)
  have := i.isLt; have := j.isLt
  have hne : j ≠ i := fun heq ↦ by rw [heq] at hj_val; omega
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1423_iff] at hω
  have h01 : (0 : Fin (m + 2)) < 1 := Fin.lt_def.mpr (by simp)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hω ⟨0, 1, j, i, h01,
      Fin.lt_def.mpr (by
        change j.val ≠ 0 at hj0; change j.val ≠ 1 at hj1; simp; omega), hlt,
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · exact hω ⟨0, 1, i, j, h01,
      Fin.lt_def.mpr (by
        change i.val ≠ 0 at hi0; change i.val ≠ 1 at hi1; simp; omega), hlt,
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private lemma card_avoidFinset_nWord1423_zero_last (m : ℕ) :
    (((nPattern nWord1423).avoidFinset (m + 1)).filter fun ω ↦ ω 0 = Fin.last m).card =
      (nPattern nWord1423).avoidCount m := by
  classical
  rw [avoidCount_def]
  exact card_eq_of_deletePos _ _ 0 (Fin.last m)
    (fun ω hω ↦ by
      rw [Finset.mem_filter, mem_avoidFinset] at hω
      exact ⟨hω.2, mem_avoidFinset.mpr (hω.1.deletePos 0)⟩)
    (fun π hπ ↦ by
      rw [Finset.mem_filter, mem_avoidFinset]
      exact ⟨avoids_nWord1423_insertPosVal_zero_last (mem_avoidFinset.mp hπ),
        Equiv.Perm.insertPosVal_self 0 (Fin.last m) π⟩)

private lemma avoidCount_nWord1423_eq_three_sub_add_b (m : ℕ) :
    ((nPattern nWord1423).avoidCount (m + 2) : ℤ) =
      3 * ((nPattern nWord1423).avoidCount (m + 1) : ℤ) -
        ((nPattern nWord1423).avoidCount m : ℤ) + (b1423CountTwo m : ℤ) := by
  classical
  let S := (nPattern nWord1423).avoidFinset (m + 2)
  have hpart := card_partition_four S
    (fun ω ↦ ω 0 = Fin.last (m + 1))
    (fun ω ↦ ω 1 = Fin.last (m + 1))
    (fun ω ↦ ω 0 ≠ Fin.last (m + 1) ∧ ω 1 = ⟨m, by omega⟩)
    (fun ω ↦ (ω 0).val = m ∧ ω 1 ≠ Fin.last (m + 1))
    (fun ω hω ↦ by
      rcases first_two_ge_of_avoids_nWord1423 (mem_avoidFinset.mp hω) with h0 | h1
      · by_cases heq0 : ω 0 = Fin.last (m + 1)
        · exact Or.inl heq0
        · by_cases heq1 : ω 1 = Fin.last (m + 1)
          · exact Or.inr (Or.inl heq1)
          · have hlt0 : (ω 0).val < m + 1 :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (ω 0).isLt) fun hv ↦ heq0 (Fin.ext hv)
            exact Or.inr (Or.inr (Or.inr ⟨by omega, heq1⟩))
      · by_cases heq0 : ω 0 = Fin.last (m + 1)
        · exact Or.inl heq0
        · by_cases heq1 : ω 1 = Fin.last (m + 1)
          · exact Or.inr (Or.inl heq1)
          · have hlt1 : (ω 1).val < m + 1 :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (ω 1).isLt) fun hv ↦ heq1 (Fin.ext hv)
            exact Or.inr (Or.inr (Or.inl ⟨heq0, Fin.ext (by change (ω 1).val = m; omega)⟩)))
    (fun ω _ ⟨h1, h2⟩ ↦
      absurd (ω.injective (h1.trans h2.symm)) (Fin.ne_of_val_ne (by simp)))
    (fun _ _ ⟨h1, h2, _⟩ ↦ h2 h1)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by have := congrArg Fin.val h1; simp at this; omega)
    (fun _ _ ⟨h1, _, h2⟩ ↦ by
      have := congrArg Fin.val (h1.symm.trans h2); simp at this)
    (fun _ _ ⟨h1, _, h2⟩ ↦ h2 h1)
    (fun ω _ ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ by
      have : (ω 0).val = (ω 1).val := h2.trans (congrArg Fin.val h1).symm
      exact absurd (ω.injective (Fin.ext this)) (Fin.ne_of_val_ne (by simp)))
  have hc1 := card_avoidFinset_nWord1423_zero_last (m + 1)
  have hc2 : (S.filter fun ω ↦ ω 1 = Fin.last (m + 1)).card =
      (nPattern nWord1423).avoidCount (m + 1) := by
    rw [avoidCount_def]
    exact card_eq_of_deletePos _ _ ⟨1, by omega⟩ (Fin.last (m + 1))
      (fun ω hω ↦ ⟨(Finset.mem_filter.mp hω).2,
        mem_avoidFinset.mpr ((mem_avoidFinset.mp (Finset.mem_filter.mp hω).1).deletePos _)⟩)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord1423_insertPosVal_one_last (mem_avoidFinset.mp hπ)),
        Equiv.Perm.insertPosVal_self _ _ π⟩)
  let T := ((nPattern nWord1423).avoidFinset (m + 1)).filter fun π ↦ π 0 ≠ Fin.last m
  have hc3 : (S.filter fun ω ↦ ω 0 ≠ Fin.last (m + 1) ∧ ω 1 = ⟨m, by omega⟩).card = T.card := by
    refine card_eq_of_deletePos _ _ ⟨1, by omega⟩ ⟨m, by omega⟩ (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      refine ⟨hω.2.2, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        ((mem_avoidFinset.mp hω.1).deletePos _), fun h0 ↦ ?_⟩⟩
      have hw1' : ω ⟨1, by omega⟩ = ⟨m, by omega⟩ :=
        (Fin.ext (by simp) : (⟨1, by omega⟩ : Fin (m + 2)) = 1) ▸ hω.2.2
      have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos ω ⟨1, by omega⟩ 0)
      rw [hw1', h0, one_succAbove_zero, val_succAbove] at hs
      change _ = (ω 0).val at hs
      simp only [Fin.val_last] at hs
      split_ifs at hs with hlt
      · omega
      · exact hω.2.1 (Fin.ext (by change (ω 0).val = m + 1; omega))
    · rw [Finset.mem_filter, mem_avoidFinset] at hπ ⊢
      refine ⟨avoids_nWord1423_insertPosVal_one_penult hπ.1 hπ.2, fun h0 ↦ ?_,
        Equiv.Perm.insertPosVal_self _ _ _⟩
      have hs := congrArg Fin.val (Equiv.Perm.insertPosVal_succAbove (⟨1, by omega⟩ : Fin (m + 2))
        (⟨m, by omega⟩ : Fin (m + 2)) π 0)
      rw [one_succAbove_zero, h0, val_succAbove] at hs
      have := (π 0).isLt
      simp only [Fin.val_last] at hs
      split_ifs at hs with hlt
      · omega
      · exact hπ.2 (Fin.ext (by change (π 0).val = m; omega))
  have hT : T.card + (((nPattern nWord1423).avoidFinset (m + 1)).filter fun π ↦
      π 0 = Fin.last m).card = (nPattern nWord1423).avoidCount (m + 1) := by
    rw [avoidCount_def]
    exact (card_partition_two ((nPattern nWord1423).avoidFinset (m + 1))
      (fun π ↦ π 0 ≠ Fin.last m) (fun π ↦ π 0 = Fin.last m)
      (fun π _ ↦ ne_or_eq (π 0) (Fin.last m)) (fun _ _ ⟨h1, h2⟩ ↦ h1 h2)).symm
  rw [card_avoidFinset_nWord1423_zero_last m] at hT
  have hc4 : (S.filter fun ω ↦ (ω 0).val = m ∧ ω 1 ≠ Fin.last (m + 1)).card =
      b1423CountTwo m := rfl
  have hS : S.card = (nPattern nWord1423).avoidCount (m + 2) := (avoidCount_def _ _).symm
  rw [hS, hc1, hc2, hc3, hc4] at hpart; omega

private lemma mem_b1423FinsetTwo_succ_cases {m : ℕ} {ω : Equiv.Perm (Fin (m + 3))}
    (hω : ω ∈ b1423FinsetTwo (m + 1)) :
    (ω 1 = ⟨m, by omega⟩ ∧ ω ⟨2, by omega⟩ = Fin.last (m + 2)) ∨
      (ω 1 = ⟨m, by omega⟩ ∧ ω ⟨2, by omega⟩ ≠ Fin.last (m + 2)) ∨
      (ω ⟨2, by omega⟩ = Fin.last (m + 2) ∧ ω 1 ≠ ⟨m, by omega⟩) := by
  classical
  unfold b1423FinsetTwo at hω
  rw [Finset.mem_filter, mem_avoidFinset] at hω
  rcases hω with ⟨hav, h0_eq, h1_ne⟩
  let i := ω.symm (Fin.last (m + 2))
  let j := ω.symm ⟨m, by omega⟩
  have hi_val : (ω i).val = m + 2 := by simp [i]
  have hj_val : (ω j).val = m := by simp [j]
  have hi0 := symm_val_ne_of_val_ne ω (Fin.last (m + 2)) 0 (show _ ≠ m + 2 by omega)
  have hi1 := symm_val_ne_of_val_ne ω (Fin.last (m + 2)) 1 fun heq ↦
    h1_ne (Fin.ext (by change (ω 1).val = m + 2; exact heq))
  have hj0 := symm_val_ne_of_val_ne ω ⟨m, by omega⟩ 0 (show _ ≠ m by omega)
  have hi_ge : 2 ≤ i.val := by change i.val ≠ 0 at hi0; change i.val ≠ 1 at hi1; omega
  have hj_ge : 1 ≤ j.val := by change j.val ≠ 0 at hj0; omega
  have hji : j ≠ i := fun heq ↦ by rw [heq] at hj_val; omega
  have := i.isLt; have := j.isLt
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1423_iff] at hav
  by_cases hj1 : j.val = 1
  · have hj_eq : j = 1 := Fin.ext (by simp [hj1])
    have hw1 : ω 1 = ⟨m, by omega⟩ := by rw [← hj_eq]; simp [j]
    by_cases hi2 : i.val = 2
    · exact Or.inl ⟨hw1, by have hi_eq : i = ⟨2, by omega⟩ := Fin.ext hi2; rw [← hi_eq]; simp [i]⟩
    · exact Or.inr (Or.inl ⟨hw1, fun heq ↦ hi2 (congrArg Fin.val
        (ω.symm_apply_eq.mpr heq.symm))⟩)
  · have hj_gt1 : 1 < j.val := by omega
    have h_lt_m : ∀ x : Fin (m + 3), x.val ≠ 0 → x.val ≠ i.val → x.val ≠ j.val →
        (ω x).val < m := fun x hx0 hxi hxj ↦ by
      have := (ω x).isLt
      have hn0 : (ω x).val ≠ m + 1 := fun heq ↦
        hx0 (congrArg Fin.val (ω.injective (Fin.ext (heq.trans h0_eq.symm))))
      have hni : (ω x).val ≠ m + 2 := fun heq ↦
        hxi (congrArg Fin.val (ω.injective (Fin.ext (heq.trans hi_val.symm))))
      have hnj : (ω x).val ≠ m := fun heq ↦
        hxj (congrArg Fin.val (ω.injective (Fin.ext (heq.trans hj_val.symm))))
      omega
    rcases lt_or_gt_of_ne hji with hlt | hlt
    · exfalso
      have h1_lt_m := h_lt_m 1 (by simp) (by simp; omega) (by simp; omega)
      exact hav ⟨0, 1, j, i, Fin.lt_def.mpr (by simp),
        Fin.lt_def.mpr (by simp; omega), hlt,
        Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    · by_cases hi2 : i.val = 2
      · have hi_eq : i = ⟨2, by omega⟩ := Fin.ext hi2
        refine Or.inr (Or.inr ⟨by rw [← hi_eq]; simp [i], fun heq ↦ hj1 ?_⟩)
        have hjeq : j = 1 := ω.symm_apply_eq.mpr heq.symm
        simpa using congrArg Fin.val hjeq
      · exfalso
        have hi_gt2 : 2 < i.val := by omega
        have h1_lt_m := h_lt_m 1 (by simp) (by simp; omega) (by simp; omega)
        have h2_lt_m := h_lt_m ⟨2, by omega⟩ (by simp) (by simp; omega) (by simp; omega)
        exact hav ⟨1, ⟨2, by omega⟩, i, j, Fin.lt_def.mpr (by simp),
          Fin.lt_def.mpr (by simp; omega), hlt,
          Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private lemma insertPosVal_two_last_apply {m : ℕ} (π₁ : Equiv.Perm (Fin (m + 2)))
    (h0 : π₁ 0 = Fin.last (m + 1)) :
    let ω := Equiv.Perm.insertPosVal ⟨2, by omega⟩ (Fin.last (m + 2)) π₁
    (ω 0).val = m + 1 ∧ ω ⟨2, by omega⟩ = Fin.last (m + 2) ∧ (ω 1).val = (π₁ 1).val := by
  intro ω
  refine ⟨?_, Equiv.Perm.insertPosVal_self _ _ _, ?_⟩
  · have hs := congrArg Fin.val (Equiv.Perm.insertPosVal_succAbove
      (⟨2, by omega⟩ : Fin (m + 3)) (Fin.last (m + 2)) π₁ 0)
    change (ω 0).val = _ at hs
    rw [h0, val_succAbove_last, Fin.val_last] at hs
    exact hs
  · have hs := congrArg Fin.val (Equiv.Perm.insertPosVal_succAbove
      (⟨2, by omega⟩ : Fin (m + 3)) (Fin.last (m + 2)) π₁ 1)
    change (ω 1).val = _ at hs
    rw [val_succAbove_last] at hs
    exact hs

private lemma insertPosVal_zero_last_one_val {m : ℕ} (π₂ : Equiv.Perm (Fin (m + 1))) :
    (Equiv.Perm.insertPosVal 0 (Fin.last (m + 1)) π₂ 1).val = (π₂ 0).val := by
  have hs := congrArg Fin.val (Equiv.Perm.insertPosVal_succAbove 0 (Fin.last (m + 1)) π₂ 0)
  change (Equiv.Perm.insertPosVal 0 (Fin.last (m + 1)) π₂ 1).val = _ at hs
  rw [val_succAbove_last] at hs
  exact hs

private lemma deletePos_two_last_apply {m : ℕ} {ω : Equiv.Perm (Fin (m + 3))}
    (h0 : (ω 0).val = m + 1) (h2 : ω ⟨2, by omega⟩ = Fin.last (m + 2)) :
    ω.deletePos ⟨2, by omega⟩ 0 = Fin.last (m + 1) ∧
      (ω.deletePos ⟨2, by omega⟩ 1).val = (ω 1).val := by
  have hz : (⟨2, by omega⟩ : Fin (m + 3)).succAbove (0 : Fin (m + 2)) = 0 := by
    ext; rw [val_succAbove]; simp
  have ho : (⟨2, by omega⟩ : Fin (m + 3)).succAbove (1 : Fin (m + 2)) = 1 := by
    ext; rw [val_succAbove]; simp
  refine ⟨?_, ?_⟩
  · have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos ω ⟨2, by omega⟩ 0)
    rw [h2, hz, val_succAbove_last, h0] at hs
    exact Fin.ext (by simp [hs])
  · have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos ω ⟨2, by omega⟩ 1)
    rw [h2, ho, val_succAbove_last] at hs
    exact hs

private lemma b1423CountTwo_rec (m : ℕ) :
    b1423CountTwo (m + 1) = b1423CountTwo m + (nPattern nWord1423).avoidCount (m + 1) := by
  classical
  let B := b1423FinsetTwo (m + 1)
  have hpart := card_partition_three B
    (fun ω ↦ ω 1 = ⟨m, by omega⟩ ∧ ω ⟨2, by omega⟩ = Fin.last (m + 2))
    (fun ω ↦ ω 1 = ⟨m, by omega⟩ ∧ ω ⟨2, by omega⟩ ≠ Fin.last (m + 2))
    (fun ω ↦ ω ⟨2, by omega⟩ = Fin.last (m + 2) ∧ ω 1 ≠ ⟨m, by omega⟩)
    (fun _ hω ↦ mem_b1423FinsetTwo_succ_cases hω)
    (fun _ _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1)
    (fun _ _ ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ ↦ h2 h1)
    (fun _ _ ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ h1 h2)
  let C₁ := ((nPattern nWord1423).avoidFinset (m + 2)).filter fun π₁ ↦
    π₁ 0 = Fin.last (m + 1) ∧ π₁ 1 = ⟨m, by omega⟩
  have hc1a : (B.filter fun ω ↦
      ω 1 = ⟨m, by omega⟩ ∧ ω ⟨2, by omega⟩ = Fin.last (m + 2)).card = C₁.card := by
    refine card_eq_of_deletePos _ C₁ ⟨2, by omega⟩ (Fin.last (m + 2))
      (fun ω hω ↦ ?_) (fun π₁ hπ₁ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      have hB := Finset.mem_filter.mp hω.1
      obtain ⟨hdel0, hdel1⟩ := deletePos_two_last_apply hB.2.1 hω.2.2
      exact ⟨hω.2.2, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        ((mem_avoidFinset.mp hB.1).deletePos _), hdel0, Fin.ext (by rw [hdel1, hω.2.1])⟩⟩
    · rw [Finset.mem_filter, mem_avoidFinset] at hπ₁
      obtain ⟨hw0, hwpos, hw1v⟩ := insertPosVal_two_last_apply π₁ hπ₁.2.1
      have hw1 : (Equiv.Perm.insertPosVal ⟨2, by omega⟩ (Fin.last (m + 2)) π₁) 1 =
          ⟨m, by omega⟩ := Fin.ext (by rw [hw1v, hπ₁.2.2])
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord1423_insertPosVal_two_last hπ₁.1 hπ₁.2.1), hw0, ?_⟩, hw1, hwpos⟩
      intro heq; have := congrArg Fin.val (hw1.symm.trans heq); simp at this; omega
  let C₂ := ((nPattern nWord1423).avoidFinset (m + 1)).filter fun π₂ ↦ π₂ 0 = Fin.last m
  have hc1b : C₁.card = C₂.card := by
    refine card_eq_of_deletePos C₁ C₂ 0 (Fin.last (m + 1)) (fun π₁ hπ₁ ↦ ?_) (fun π₂ hπ₂ ↦ ?_)
    · rw [Finset.mem_filter] at hπ₁
      refine ⟨hπ₁.2.1, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        ((mem_avoidFinset.mp hπ₁.1).deletePos 0), ?_⟩⟩
      have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos π₁ 0 0)
      rw [hπ₁.2.1, Fin.succAbove_zero, succ_zero_eq_one, val_succAbove_last, hπ₁.2.2] at hs
      exact Fin.ext (by simp [hs])
    · rw [Finset.mem_filter, mem_avoidFinset] at hπ₂
      have hw1 : (Equiv.Perm.insertPosVal 0 (Fin.last (m + 1)) π₂) 1 = ⟨m, by omega⟩ :=
        Fin.ext (by simp [insertPosVal_zero_last_one_val π₂, hπ₂.2])
      exact Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord1423_insertPosVal_zero_last hπ₂.1),
        Equiv.Perm.insertPosVal_self 0 _ π₂, hw1⟩
  have hc1 : (B.filter fun ω ↦
      ω 1 = ⟨m, by omega⟩ ∧ ω ⟨2, by omega⟩ = Fin.last (m + 2)).card =
      (nPattern nWord1423).avoidCount m := by
    rw [hc1a, hc1b, card_avoidFinset_nWord1423_zero_last m]
  have hc2 : (B.filter fun ω ↦
      ω 1 = ⟨m, by omega⟩ ∧ ω ⟨2, by omega⟩ ≠ Fin.last (m + 2)).card = b1423CountTwo m := by
    refine card_eq_of_deletePos _ (b1423FinsetTwo m) 0 ⟨m + 1, by omega⟩
      (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      have hB := Finset.mem_filter.mp hω.1
      have hw0 : ω 0 = (⟨m + 1, by omega⟩ : Fin (m + 3)) := Fin.ext hB.2.1
      refine ⟨hw0, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        ((mem_avoidFinset.mp hB.1).deletePos 0), ?_, ?_⟩⟩
      · have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos ω 0 0)
        rw [hw0, Fin.succAbove_zero, succ_zero_eq_one, hω.2.1, val_succAbove] at hs
        dsimp only at hs; split_ifs at hs <;> omega
      · intro heq
        have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos ω 0 1)
        rw [hw0, Fin.succAbove_zero, succ_one_eq_two, heq, val_succAbove] at hs
        simp only [Fin.val_last] at hs
        have hlt2 : (ω ⟨2, by omega⟩).val = m + 2 := by split_ifs at hs <;> omega
        exact hω.2.2 (Fin.ext hlt2)
    · have hπ' := hπ
      unfold b1423FinsetTwo at hπ'
      rw [Finset.mem_filter, mem_avoidFinset] at hπ'
      let ω := Equiv.Perm.insertPosVal 0 (⟨m + 1, by omega⟩ : Fin (m + 3)) π
      have hw0 : (ω 0).val = m + 1 := congrArg Fin.val (Equiv.Perm.insertPosVal_self 0 _ π)
      have hw1 : ω 1 = ⟨m, by omega⟩ := by
        have hs := congrArg Fin.val (Equiv.Perm.insertPosVal_succAbove 0
          (⟨m + 1, by omega⟩ : Fin (m + 3)) π 0)
        change (ω 1).val = _ at hs
        rw [val_succAbove] at hs
        simp only [hπ'.2.1] at hs
        exact Fin.ext (by change (ω 1).val = m; split_ifs at hs <;> omega)
      have hw2 : ω ⟨2, by omega⟩ ≠ Fin.last (m + 2) := by
        intro heq
        have hs := congrArg Fin.val (Equiv.Perm.insertPosVal_succAbove 0
          (⟨m + 1, by omega⟩ : Fin (m + 3)) π 1)
        change (ω ⟨2, by omega⟩).val = _ at hs
        rw [heq, val_succAbove] at hs
        have := (π 1).isLt
        simp only [Fin.val_last] at hs
        split_ifs at hs with hlt
        · omega
        · exact hπ'.2.2 (Fin.ext (by change (π 1).val = m + 1; omega))
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord1423_insertPosVal_zero_penult hπ), hw0, ?_⟩, hw1, hw2⟩
      intro heq; have := congrArg Fin.val (hw1.symm.trans heq); simp at this; omega
  let C₅ := ((nPattern nWord1423).avoidFinset (m + 2)).filter fun π₁ ↦
    π₁ 0 = Fin.last (m + 1) ∧ π₁ 1 ≠ ⟨m, by omega⟩
  have hc3a : (B.filter fun ω ↦
      ω ⟨2, by omega⟩ = Fin.last (m + 2) ∧ ω 1 ≠ ⟨m, by omega⟩).card = C₅.card := by
    refine card_eq_of_deletePos _ C₅ ⟨2, by omega⟩ (Fin.last (m + 2))
      (fun ω hω ↦ ?_) (fun π₁ hπ₁ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      have hB := Finset.mem_filter.mp hω.1
      obtain ⟨hdel0, hdel1⟩ := deletePos_two_last_apply hB.2.1 hω.2.1
      exact ⟨hω.2.1, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        ((mem_avoidFinset.mp hB.1).deletePos _), hdel0, fun heq ↦
        hω.2.2 (Fin.ext (by rw [← hdel1, heq]))⟩⟩
    · rw [Finset.mem_filter, mem_avoidFinset] at hπ₁
      obtain ⟨hw0, hwpos, hw1v⟩ := insertPosVal_two_last_apply π₁ hπ₁.2.1
      have hw1_nel : (Equiv.Perm.insertPosVal ⟨2, by omega⟩ (Fin.last (m + 2)) π₁) 1 ≠
          Fin.last (m + 2) := fun heq ↦ absurd
        ((Equiv.Perm.insertPosVal ⟨2, by omega⟩ (Fin.last (m + 2)) π₁).injective
          (heq.trans hwpos.symm)) (Fin.ne_of_val_ne (by simp))
      have hw1_nem : (Equiv.Perm.insertPosVal ⟨2, by omega⟩ (Fin.last (m + 2)) π₁) 1 ≠
          ⟨m, by omega⟩ := fun heq ↦
        hπ₁.2.2 (Fin.ext (by rw [← hw1v, congrArg Fin.val heq]))
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord1423_insertPosVal_two_last hπ₁.1 hπ₁.2.1), hw0, hw1_nel⟩, hwpos, hw1_nem⟩
  let T := ((nPattern nWord1423).avoidFinset (m + 1)).filter fun π₂ ↦ π₂ 0 ≠ Fin.last m
  have hc3b : C₅.card = T.card := by
    refine card_eq_of_deletePos C₅ T 0 (Fin.last (m + 1)) (fun π₁ hπ₁ ↦ ?_) (fun π₂ hπ₂ ↦ ?_)
    · rw [Finset.mem_filter] at hπ₁
      refine ⟨hπ₁.2.1, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        ((mem_avoidFinset.mp hπ₁.1).deletePos 0), fun heq ↦ ?_⟩⟩
      have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos π₁ 0 0)
      rw [hπ₁.2.1, Fin.succAbove_zero, succ_zero_eq_one, heq, val_succAbove_last,
        Fin.val_last] at hs
      exact hπ₁.2.2 (Fin.ext hs.symm)
    · rw [Finset.mem_filter, mem_avoidFinset] at hπ₂
      have hw1 : (Equiv.Perm.insertPosVal 0 (Fin.last (m + 1)) π₂) 1 ≠ ⟨m, by omega⟩ :=
        fun heq ↦ hπ₂.2 (Fin.ext (by
          have h1 := insertPosVal_zero_last_one_val π₂
          rw [heq] at h1
          simp [← h1]))
      exact Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord1423_insertPosVal_zero_last hπ₂.1),
        Equiv.Perm.insertPosVal_self 0 _ π₂, hw1⟩
  have hT : T.card + (((nPattern nWord1423).avoidFinset (m + 1)).filter fun π ↦
      π 0 = Fin.last m).card = (nPattern nWord1423).avoidCount (m + 1) := by
    rw [avoidCount_def]
    exact (card_partition_two ((nPattern nWord1423).avoidFinset (m + 1))
      (fun π ↦ π 0 ≠ Fin.last m) (fun π ↦ π 0 = Fin.last m)
      (fun π _ ↦ ne_or_eq (π 0) (Fin.last m)) (fun _ _ ⟨h1, h2⟩ ↦ h1 h2)).symm
  rw [card_avoidFinset_nWord1423_zero_last m] at hT
  have hBcard : B.card = b1423CountTwo (m + 1) := rfl
  rw [hBcard, hc1, hc2, hc3a, hc3b] at hpart
  omega

/-- Linear avoidance recurrence `a(n) = 4 a(n - 1) - 3 a(n - 2) + a(n - 3)` (`n ≥ 3`) for
`nPattern nWord1423`. -/
theorem avoidCount_nWord1423_rec {n : ℕ} (hn : 3 ≤ n) :
    ((nPattern nWord1423).avoidCount n : ℤ) =
      4 * ((nPattern nWord1423).avoidCount (n - 1) : ℤ) -
        3 * ((nPattern nWord1423).avoidCount (n - 2) : ℤ) +
        ((nPattern nWord1423).avoidCount (n - 3) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 m, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega]
  have ha0 := avoidCount_nWord1423_eq_three_sub_add_b m
  have ha1 := avoidCount_nWord1423_eq_three_sub_add_b (m + 1)
  have hb : (b1423CountTwo (m + 1) : ℤ) =
      (b1423CountTwo m : ℤ) + ((nPattern nWord1423).avoidCount (m + 1) : ℤ) := by
    exact_mod_cast b1423CountTwo_rec m
  linarith

/-- Erratum disproof at `n = 2` for Theorem 3.7 (, line 1035): under the
standard boundary convention `a(-1) = 0`, the right-hand side `4 a(1) - 3 a(0) + a(-1)` equals `1`
whereas the true avoidance count is `a(2) = 2`. -/
theorem avoidCount_nWord1423_erratum_two :
    let aInt : ℤ → ℤ := fun k ↦
      if 0 ≤ k then ((nPattern nWord1423).avoidCount k.toNat : ℤ) else 0
    4 * aInt 1 - 3 * aInt 0 + aInt (-1) = 1 ∧ aInt 2 = 2 := by
  intro aInt
  have ha0 : aInt 0 = 1 := by simp [aInt]
  have ha1 : aInt 1 = 1 := by simp [aInt]
  have ha2 : aInt 2 = 2 := by simp [aInt]
  have ham1 : aInt (-1) = 0 := by simp [aInt]
  rw [ha1, ha0, ham1, ha2]
  exact ⟨rfl, rfl⟩

/-- Closed-form binomial sum `a(n) = ∑_{i=0}^{n-1} C(n + 2i - 1, 3i)` (`n ≥ 1`) for
`nPattern nWord1423`. -/
theorem avoidCount_nWord1423 {n : ℕ} (hn : 1 ≤ n) :
    (nPattern nWord1423).avoidCount n = ∑ i ∈ Finset.range n, (n + 2 * i - 1).choose (3 * i) :=
  avoidCount_classTwo (avoidCount_nPattern_one nWord1423) (avoidCount_nPattern_two nWord1423)
    (fun _ hk ↦ avoidCount_nWord1423_rec hk) hn

/-- Initial avoidance counts `1, 1, 2, 6, 19, 60` for `nPattern nWord1423`. -/
theorem avoidCount_nWord1423_init :
    (nPattern nWord1423).avoidCount 0 = 1 ∧
      (nPattern nWord1423).avoidCount 1 = 1 ∧
      (nPattern nWord1423).avoidCount 2 = 2 ∧
      (nPattern nWord1423).avoidCount 3 = 6 ∧
      (nPattern nWord1423).avoidCount 4 = 19 ∧
      (nPattern nWord1423).avoidCount 5 = 60 :=
  avoidCount_classTwo_init (avoidCount_nPattern_one nWord1423) (avoidCount_nPattern_two nWord1423)
    (fun _ hk ↦ avoidCount_nWord1423_rec hk)

/-- Polynomial ordinary generating function identity
`(1 - 4 X + 3 X^2 - X^3) A(X) = 1 - 3 X + X^2` for `nPattern nWord1423`. -/
theorem mul_avoidOgf_nWord1423 :
    (1 - 4 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) *
        (nPattern nWord1423).avoidOgf =
      1 - 3 * PowerSeries.X + PowerSeries.X ^ 2 :=
  mul_avoidOgf_classTwo (avoidCount_nPattern_one nWord1423) (avoidCount_nPattern_two nWord1423)
    (fun _ hk ↦ avoidCount_nWord1423_rec hk)

/-- Rational ordinary generating function `A(X) = (1 - 3 X + X^2) * (1 - 4 X + 3 X^2 - X^3)⁻¹`
for `nPattern nWord1423`. -/
theorem avoidOgf_nWord1423 :
    (nPattern nWord1423).avoidOgf =
      (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) *
        (1 - 4 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3)⁻¹ :=
  avoidOgf_classTwo (avoidCount_nPattern_one nWord1423) (avoidCount_nPattern_two nWord1423)
    (fun _ hk ↦ avoidCount_nWord1423_rec hk)

/-- Every N-word in the dihedral orbit `{1423, 4132, 2314, 3241}` of `nWord1423` defines an
N-pattern Wilf-equivalent to `nPattern nWord1423`. -/
theorem isWilfEquivalent_of_mem_nWordOrbit_nWord1423 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord1423, nWord4132, nWord2314, nWord3241} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).IsWilfEquivalent (nPattern nWord1423) := by
  rw [← nWordOrbit_tableOne_rows.2.2.2.2.2.2.1] at hw
  exact isWilfEquivalent_of_mem_nWordOrbit hw

/-- Closed-form binomial sum `∑_{i=0}^{n-1} C(n + 2i - 1, 3i)` (`n ≥ 1`) for every N-word in
`{1423, 4132, 2314, 3241}`. -/
theorem avoidCount_of_mem_nWordOrbit_nWord1423 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord1423, nWord4132, nWord2314, nWord3241} : Finset (Equiv.Perm (Fin 4))))
    {n : ℕ} (hn : 1 ≤ n) :
    (nPattern w).avoidCount n = ∑ i ∈ Finset.range n, (n + 2 * i - 1).choose (3 * i) := by
  rw [(isWilfEquivalent_def _ _).mp (isWilfEquivalent_of_mem_nWordOrbit_nWord1423 hw) n,
    avoidCount_nWord1423 hn]

/-- Rational ordinary generating function `(1 - 3 X + X^2) * (1 - 4 X + 3 X^2 - X^3)⁻¹` for
every N-word in `{1423, 4132, 2314, 3241}`. -/
theorem avoidOgf_of_mem_nWordOrbit_nWord1423 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord1423, nWord4132, nWord2314, nWord3241} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).avoidOgf =
      (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) *
        (1 - 4 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3)⁻¹ := by
  rw [(isWilfEquivalent_iff_avoidOgf_eq _ _).mp
    (isWilfEquivalent_of_mem_nWordOrbit_nWord1423 hw), avoidOgf_nWord1423]

end Pattern1423

end Papers.arxiv_2204_08936
