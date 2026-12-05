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
# Wilf-Equivalence Class 1 of N-Patterns: `1432`

Bijective enumeration via auxiliary boundary-separated permutations `b(n)`, linear recurrence,
closed-form formula, ordinary generating function, and dihedral symmetry-orbit corollaries for the
N-pattern `nPattern nWord1432` (`{1432, 4123, 3214, 2341}`) from Section 3 (Theorem 3.6,
, lines 978–1016; Table 1 Row 5) of Sergey Kitaev and Artem Pyatkin,
*On permutations avoiding partially ordered patterns defined by bipartite graphs*
(`arXiv:2204.08936`, `main.tex`), formalized under standard Lean
axioms.

## Main declarations

- `avoidB1432Finset`, `avoidB1432Count`, `avoidB1432Count_def`, `avoidB1432Count_rec`,
  `avoidB1432Count_eq_avoidCount`: auxiliary count $b(n)$ of `1432`-avoiding permutations with
  $\pi_n \neq 1$ and all entries left of $1$ exceeding all entries right of $1$, its recurrence
  $b(n) = 2 b(n - 1) + a(n - 2)$, and closed identity $b(n) = a(n) - 2 a(n - 1) + 1$.
- `avoidCount_nWord1432_rec`, `avoidCount_nWord1432`, `avoidCount_nWord1432_rat`,
  `mul_avoidOgf_nWord1432`, `avoidOgf_nWord1432`: avoidance recurrence
  $a(n) = 4 a(n - 1) - 3 a(n - 2) + 1$ ($n \ge 2$), closed form $(3^n - 2n + 3)/4$, and rational
  ordinary generating function for `1432`.
- `isWilfEquivalent_nWord1432_nWord2134`: Wilf-equivalence of `nPattern nWord1432` and
  `nPattern nWord2134`.
- `isWilfEquivalent_of_mem_nWordOrbit_nWord1432`, `avoidCount_of_mem_nWordOrbit_nWord1432`,
  `avoidOgf_of_mem_nWordOrbit_nWord1432`: orbit corollaries for `{1432, 4123, 3214, 2341}`.

## Source correspondence

Corresponds to Section 3 Theorem 3.6 (, ,
lines 978–1016) and Table 1 Row 5 of `main.tex`
(`arXiv:2204.08936`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section Pattern1432

/-- The finset of `(nPattern nWord1432)`-avoiding `n`-permutations whose minimum element `0` is
not at the rightmost position and in which every entry to the left of `0` exceeds every entry to
the right of `0`. -/
noncomputable def avoidB1432Finset : (n : ℕ) → Finset (Equiv.Perm (Fin n))
  | 0 => ∅
  | m + 1 => by
    classical
    exact ((nPattern nWord1432).avoidFinset (m + 1)).filter fun ω ↦
      ω.symm 0 < Fin.last m ∧
        ∀ k j : Fin (m + 1), k < ω.symm 0 → ω.symm 0 < j → ω j < ω k

/-- The count `b(n)` of `(nPattern nWord1432)`-avoiding `n`-permutations whose minimum element is
not rightmost and whose entries to the left of the minimum exceed all entries to its right. -/
noncomputable def avoidB1432Count (n : ℕ) : ℕ := (avoidB1432Finset n).card

/-- Unfolding equation for `avoidB1432Count`. -/
theorem avoidB1432Count_def (n : ℕ) : avoidB1432Count n = (avoidB1432Finset n).card := by rfl

/-- Zero-length base case `b(0) = 0` for `avoidB1432Count`. -/
@[simp, grind =] theorem avoidB1432Count_zero : avoidB1432Count 0 = 0 := by rfl

/-- Length-one base case `b(1) = 0` for `avoidB1432Count`. -/
@[simp, grind =] theorem avoidB1432Count_one : avoidB1432Count 1 = 0 := by
  classical
  change (((nPattern nWord1432).avoidFinset 1).filter _).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro _ _ ⟨hlt, _⟩; exact Fin.not_lt_zero _ hlt

private lemma mem_avoidB1432Finset_succ {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))} :
    ω ∈ avoidB1432Finset (m + 1) ↔
      ω.AvoidsPosetPattern (nPattern nWord1432) ∧
        ω.symm 0 < Fin.last m ∧
        ∀ k j : Fin (m + 1), k < ω.symm 0 → ω.symm 0 < j → ω j < ω k := by
  classical
  change ω ∈ ((nPattern nWord1432).avoidFinset (m + 1)).filter _ ↔ _
  rw [Finset.mem_filter, mem_avoidFinset]

private lemma one_lt_val_of_ne {m : ℕ} (ω : Equiv.Perm (Fin (m + 2)))
    (x : Fin (m + 2)) (hx0 : x ≠ ω.symm 0) (hx1 : x ≠ ω.symm ⟨1, by omega⟩) :
    1 < (ω x).val := by
  have hn0 := val_ne_of_symm_val_ne ω 0 x (Fin.val_ne_of_ne hx0.symm)
  have hn1 := val_ne_of_symm_val_ne ω ⟨1, by omega⟩ x (Fin.val_ne_of_ne hx1.symm)
  change (ω x).val ≠ 0 at hn0; change (ω x).val ≠ 1 at hn1; omega

private lemma not_four_ne_last_1432 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    (hav : (ω.deletePos (Fin.last m)).AvoidsPosetPattern (nPattern nWord1432))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne3 : j₃ ≠ Fin.last m)
    (hc1 : ω j₀ < ω j₃) (hc2 : ω j₂ < ω j₃) (hc3 : ω j₂ < ω j₁) : False := by
  have hw : nWord1432 0 = 0 ∧ nWord1432 1 = 3 ∧ nWord1432 2 = 2 ∧ nWord1432 3 = 1 := by decide
  have hlt3 : j₃ < Fin.last m := lt_of_le_of_ne (Fin.le_last j₃) hne3
  exact not_four_ne_of_avoids_deletePos hav h01 h12 h23
    (ne_of_lt (h01.trans (h12.trans (h23.trans hlt3))))
    (ne_of_lt (h12.trans (h23.trans hlt3))) (ne_of_lt (h23.trans hlt3)) hne3
    (by simpa [hw.1, hw.2.1]) (by simpa [hw.2.2.1, hw.2.1]) (by simpa [hw.2.2.1, hw.2.2.2])

private lemma not_four_ne_val_1432 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))} {val pos : Fin (m + 1)}
    (hpos : ω.symm val = pos)
    (hav : (ω.deleteVal val).AvoidsPosetPattern (nPattern nWord1432))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ pos) (hne1 : j₁ ≠ pos) (hne2 : j₂ ≠ pos) (hne3 : j₃ ≠ pos)
    (hc1 : ω j₀ < ω j₃) (hc2 : ω j₂ < ω j₃) (hc3 : ω j₂ < ω j₁) : False := by
  have hw : nWord1432 0 = 0 ∧ nWord1432 1 = 3 ∧ nWord1432 2 = 2 ∧ nWord1432 3 = 1 := by decide
  exact not_four_ne_of_avoids_deleteVal hav h01 h12 h23
    (hpos.symm ▸ hne0) (hpos.symm ▸ hne1) (hpos.symm ▸ hne2) (hpos.symm ▸ hne3)
    (by simpa [hw.1, hw.2.1]) (by simpa [hw.2.2.1, hw.2.1]) (by simpa [hw.2.2.1, hw.2.2.2])

private lemma avoids_nWord1432_insertPosVal_last_le_one {k : ℕ} {v : Fin (k + 1)} (hv : v.val ≤ 1)
    {π : Equiv.Perm (Fin k)} (hπ : π.AvoidsPosetPattern (nPattern nWord1432)) :
    (Equiv.Perm.insertPosVal (Fin.last k) v π).AvoidsPosetPattern (nPattern nWord1432) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1432_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let ω := Equiv.Perm.insertPosVal (Fin.last k) v π
  have hdel : (ω.deletePos (Fin.last k)).AvoidsPosetPattern (nPattern nWord1432) := by
    simpa [ω] using hπ
  by_cases hi3 : i₃ = Fin.last k
  · subst hi3
    have hwl : (ω (Fin.last k)).val = v.val :=
      congrArg Fin.val (Equiv.Perm.insertPosVal_self (Fin.last k) v π)
    have hlt0 : (ω i₀).val < (ω (Fin.last k)).val := hc1
    have hlt2 : (ω i₂).val < (ω (Fin.last k)).val := hc2
    exact absurd (ω.injective (Fin.ext (by omega))) (ne_of_lt (h01.trans h12))
  · exact not_four_ne_last_1432 hdel h01 h12 h23 hi3 hc1 hc2 hc3

private lemma card_avoidFinset_nWord1432_last_zero (m : ℕ) :
    (((nPattern nWord1432).avoidFinset (m + 1)).filter fun ω ↦ ω (Fin.last m) = 0).card =
      (nPattern nWord1432).avoidCount m := by
  classical
  rw [avoidCount_def]
  exact card_eq_of_deletePos _ _ (Fin.last m) 0
    (fun ω hω ↦ by
      rw [Finset.mem_filter, mem_avoidFinset] at hω
      exact ⟨hω.2, mem_avoidFinset.mpr (hω.1.deletePos (Fin.last m))⟩)
    (fun π hπ ↦ Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
      (avoids_nWord1432_insertPosVal_last_le_one (Nat.zero_le 1) (mem_avoidFinset.mp hπ)),
      Equiv.Perm.insertPosVal_self _ _ _⟩)

private lemma adj_zero_one_of_avoids_nWord1432 {m : ℕ} {ω : Equiv.Perm (Fin (m + 2))}
    (hav : ω.AvoidsPosetPattern (nPattern nWord1432))
    (hl : 1 < (ω (Fin.last (m + 1))).val) :
    let i₀ := ω.symm 0
    let i₁ := ω.symm ⟨1, by omega⟩
    i₀.val < m + 1 ∧ i₁.val < m + 1 ∧ (i₀.val + 1 = i₁.val ∨ i₁.val + 1 = i₀.val) := by
  intro i₀ i₁
  have hi0_val : (ω i₀).val = 0 := congrArg Fin.val (ω.apply_symm_apply 0)
  have hi1_val : (ω i₁).val = 1 := congrArg Fin.val (ω.apply_symm_apply ⟨1, by omega⟩)
  have hi0_nel : i₀ ≠ Fin.last (m + 1) := fun h ↦ by
    have := congrArg (fun x ↦ (ω x).val) h; omega
  have hi1_nel : i₁ ≠ Fin.last (m + 1) := fun h ↦ by
    have := congrArg (fun x ↦ (ω x).val) h; omega
  have hi0_lt : i₀.val < m + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ i₀.isLt)
    (Fin.val_ne_of_ne hi0_nel)
  have hi1_lt : i₁.val < m + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ i₁.isLt)
    (Fin.val_ne_of_ne hi1_nel)
  have hne : i₀.val ≠ i₁.val := fun heq ↦ by
    have : (ω i₀).val = (ω i₁).val := congrArg (fun x ↦ (ω x).val) (Fin.ext heq); omega
  refine ⟨hi0_lt, hi1_lt, ?_⟩
  by_contra hnad
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1432_iff] at hav
  rcases (show i₀.val + 1 < i₁.val ∨ i₁.val + 1 < i₀.val by omega) with hgap | hgap
  · let r : Fin (m + 2) := ⟨i₀.val + 1, by omega⟩
    have hr := one_lt_val_of_ne ω r
      (show r ≠ i₀ from Fin.ne_of_val_ne (by change i₀.val + 1 ≠ i₀.val; omega))
      (show r ≠ i₁ from Fin.ne_of_val_ne (by change i₀.val + 1 ≠ i₁.val; omega))
    exact hav ⟨i₀, r, i₁, Fin.last (m + 1), Fin.lt_def.mpr (by change i₀.val < i₀.val + 1; omega),
      Fin.lt_def.mpr (by change i₀.val + 1 < i₁.val; omega), Fin.lt_def.mpr hi1_lt,
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · let r : Fin (m + 2) := ⟨i₁.val + 1, by omega⟩
    have hr := one_lt_val_of_ne ω r
      (show r ≠ i₀ from Fin.ne_of_val_ne (by change i₁.val + 1 ≠ i₀.val; omega))
      (show r ≠ i₁ from Fin.ne_of_val_ne (by change i₁.val + 1 ≠ i₁.val; omega))
    exact hav ⟨i₁, r, i₀, Fin.last (m + 1), Fin.lt_def.mpr (by change i₁.val < i₁.val + 1; omega),
      Fin.lt_def.mpr (by change i₁.val + 1 < i₀.val; omega), Fin.lt_def.mpr hi0_lt,
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private lemma succAbove_zero_zero (m : ℕ) :
    (0 : Fin (m + 2)).succAbove (0 : Fin (m + 1)) = ⟨1, by omega⟩ := by
  rw [Fin.succAbove_zero]; rfl

private lemma succAbove_one_zero (m : ℕ) :
    (⟨1, by omega⟩ : Fin (m + 2)).succAbove (0 : Fin (m + 1)) = 0 :=
  Fin.succAbove_of_castSucc_lt _ 0 (Fin.lt_def.mpr (by simp))

private lemma lt_succ_of_lt_ne {m : ℕ} {x : Fin (m + 2)} {k : Fin (m + 1)}
    (h1 : k.castSucc < x) (h2 : x ≠ k.succ) : k.succ < x := by
  have := Fin.val_ne_of_ne h2; change k.val < x.val at h1; change x.val ≠ k.val + 1 at this
  exact Fin.lt_def.mpr (by change k.val + 1 < x.val; omega)

private lemma lt_castSucc_of_lt_ne {m : ℕ} {x : Fin (m + 2)} {k : Fin (m + 1)}
    (h1 : x < k.succ) (h2 : x ≠ k.castSucc) : x < k.castSucc := by
  have := Fin.val_ne_of_ne h2; change x.val < k.val + 1 at h1; change x.val ≠ k.val at this
  exact Fin.lt_def.mpr (by change x.val < k.val; omega)

private lemma deleteZero_castSucc_eq {m : ℕ} (ω : Equiv.Perm (Fin (m + 2)))
    (hadj : (ω.symm 0).val + 1 = (ω.symm ⟨1, by omega⟩).val) :
    ((ω.deleteVal 0).symm 0).castSucc = ω.symm 0 ∧
      ((ω.deleteVal 0).symm 0).val = (ω.symm 0).val := by
  have hs := congrArg Fin.val (Equiv.Perm.symm_succAbove_deleteVal_symm ω 0 0)
  rw [succAbove_zero_zero, val_succAbove] at hs
  have hk : ((ω.deleteVal 0).symm 0).val = (ω.symm 0).val := by split_ifs at hs <;> omega
  exact ⟨Fin.ext hk, hk⟩

private lemma deleteZero_succ_eq {m : ℕ} (ω : Equiv.Perm (Fin (m + 2)))
    (hadj : (ω.symm ⟨1, by omega⟩).val + 1 = (ω.symm 0).val) :
    ((ω.deleteVal 0).symm 0).succ = ω.symm 0 ∧
      ((ω.deleteVal 0).symm 0).val = (ω.symm ⟨1, by omega⟩).val := by
  have hs := congrArg Fin.val (Equiv.Perm.symm_succAbove_deleteVal_symm ω 0 0)
  rw [succAbove_zero_zero, val_succAbove] at hs
  have hk : ((ω.deleteVal 0).symm 0).val = (ω.symm ⟨1, by omega⟩).val := by
    split_ifs at hs <;> omega
  exact ⟨Fin.ext (show ((ω.deleteVal 0).symm 0).val + 1 = (ω.symm 0).val by omega), hk⟩

private lemma deleteOne_succ_eq {m : ℕ} (ω : Equiv.Perm (Fin (m + 2)))
    (hadj : (ω.symm 0).val + 1 = (ω.symm ⟨1, by omega⟩).val) :
    ((ω.deleteVal ⟨1, by omega⟩).symm 0).succ = ω.symm ⟨1, by omega⟩ ∧
      ((ω.deleteVal ⟨1, by omega⟩).symm 0).val = (ω.symm 0).val := by
  have hs := congrArg Fin.val (Equiv.Perm.symm_succAbove_deleteVal_symm ω ⟨1, by omega⟩ 0)
  rw [succAbove_one_zero, val_succAbove] at hs
  have hk : ((ω.deleteVal ⟨1, by omega⟩).symm 0).val = (ω.symm 0).val := by
    split_ifs at hs <;> omega
  exact ⟨Fin.ext (show ((ω.deleteVal ⟨1, by omega⟩).symm 0).val + 1 =
    (ω.symm ⟨1, by omega⟩).val by omega), hk⟩

private lemma deleteOne_last_eq {m : ℕ} (ω : Equiv.Perm (Fin (m + 2)))
    (hlast : ω.symm ⟨1, by omega⟩ = Fin.last (m + 1)) :
    ((ω.deleteVal ⟨1, by omega⟩).symm 0).castSucc = ω.symm 0 ∧
      ((ω.deleteVal ⟨1, by omega⟩).symm 0).val = (ω.symm 0).val := by
  have hs := Equiv.Perm.symm_succAbove_deleteVal_symm ω ⟨1, by omega⟩ 0
  rw [succAbove_one_zero, hlast, Fin.succAbove_last] at hs
  exact ⟨hs, congrArg Fin.val hs⟩

private lemma insertZero_before_props {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    {k : Fin (m + 1)} (hk : k = π.symm 0) {ω : Equiv.Perm (Fin (m + 2))}
    (hω : ω = Equiv.Perm.insertPosVal k.castSucc 0 π) :
    ω.symm 0 = k.castSucc ∧ ω.symm ⟨1, by omega⟩ = k.succ ∧
      (ω k.castSucc).val = 0 ∧ (ω k.succ).val = 1 := by
  subst hk; subst hω
  have hu : (Equiv.Perm.insertPosVal (π.symm 0).castSucc 0 π).symm 0 = (π.symm 0).castSucc :=
    Equiv.Perm.insertPosVal_symm_self _ 0 π
  have hv : (Equiv.Perm.insertPosVal (π.symm 0).castSucc 0 π).symm ⟨1, by omega⟩ =
      (π.symm 0).succ := by
    have hs := Equiv.Perm.insertPosVal_symm_succAbove (π.symm 0).castSucc 0 π 0
    rw [succAbove_zero_zero] at hs
    exact hs.trans (Fin.succAbove_of_le_castSucc (π.symm 0).castSucc (π.symm 0) le_rfl)
  exact ⟨hu, hv, congrArg Fin.val (Equiv.Perm.insertPosVal_self _ 0 π),
    congrArg Fin.val (hv ▸ (Equiv.Perm.insertPosVal _ 0 π).apply_symm_apply ⟨1, by omega⟩)⟩

private lemma insertZero_after_props {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    {k : Fin (m + 1)} (hk : k = π.symm 0) {ω : Equiv.Perm (Fin (m + 2))}
    (hω : ω = Equiv.Perm.insertPosVal k.succ 0 π) :
    ω.symm 0 = k.succ ∧ ω.symm ⟨1, by omega⟩ = k.castSucc ∧
      (ω k.succ).val = 0 ∧ (ω k.castSucc).val = 1 := by
  subst hk; subst hω
  have hu : (Equiv.Perm.insertPosVal (π.symm 0).succ 0 π).symm 0 = (π.symm 0).succ :=
    Equiv.Perm.insertPosVal_symm_self _ 0 π
  have hv : (Equiv.Perm.insertPosVal (π.symm 0).succ 0 π).symm ⟨1, by omega⟩ =
      (π.symm 0).castSucc := by
    have hs := Equiv.Perm.insertPosVal_symm_succAbove (π.symm 0).succ 0 π 0
    rw [succAbove_zero_zero] at hs
    exact hs.trans (Fin.succAbove_of_castSucc_lt (π.symm 0).succ (π.symm 0) Fin.castSucc_lt_succ)
  exact ⟨hu, hv, congrArg Fin.val (Equiv.Perm.insertPosVal_self _ 0 π),
    congrArg Fin.val (hv ▸ (Equiv.Perm.insertPosVal _ 0 π).apply_symm_apply ⟨1, by omega⟩)⟩

private lemma avoids_nWord1432_insertZero_before_zero {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (hπ : π.AvoidsPosetPattern (nPattern nWord1432)) :
    let k := π.symm 0
    (Equiv.Perm.insertPosVal k.castSucc 0 π).AvoidsPosetPattern (nPattern nWord1432) := by
  intro k; set ω := Equiv.Perm.insertPosVal k.castSucc 0 π
  rcases insertZero_before_props π (k := k) rfl (ω := ω) rfl with ⟨hsymm0, hsymm1, hω0, hω1⟩
  have hdel : (ω.deleteVal 0).AvoidsPosetPattern (nPattern nWord1432) := by simpa [ω] using hπ
  have hck : k.castSucc < k.succ := Fin.castSucc_lt_succ
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1432_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  have hne1 : i₁ ≠ k.castSucc := fun h ↦ by
    subst h; have : (ω i₂).val < (ω k.castSucc).val := hc3; omega
  have hne3 : i₃ ≠ k.castSucc := fun h ↦ by
    subst h; have : (ω i₀).val < (ω k.castSucc).val := hc1; omega
  by_cases hi0 : i₀ = k.castSucc
  · subst hi0
    have hks_lt1 := lt_succ_of_lt_ne h01 fun h ↦ by
      subst h; have : (ω i₂).val < (ω k.succ).val := hc3
      exact absurd (ω.injective (Fin.ext (by omega))) (ne_of_lt (h01.trans h12))
    have h3o := one_lt_val_of_ne ω i₃ (hsymm0.symm ▸ hne3)
      (hsymm1.symm ▸ ne_of_gt ((hks_lt1.trans h12).trans h23))
    exact not_four_ne_val_1432 hsymm0 hdel hks_lt1 h12 h23
      (ne_of_gt hck) hne1 (ne_of_gt (h01.trans h12)) hne3 (Fin.lt_def.mpr (by omega)) hc2 hc3
  · by_cases hi2 : i₂ = k.castSucc
    · subst hi2
      have hks_lt3 := lt_succ_of_lt_ne h23 fun h ↦ by
        subst h; have : (ω i₀).val < (ω k.succ).val := hc1
        exact absurd (ω.injective (Fin.ext (by omega))) (ne_of_lt (h01.trans h12))
      have h1o := one_lt_val_of_ne ω i₁ (hsymm0.symm ▸ hne1)
        (hsymm1.symm ▸ ne_of_lt ((lt_of_le_of_ne (le_of_lt h12) hne1).trans hck))
      have h3o := one_lt_val_of_ne ω i₃ (hsymm0.symm ▸ hne3) (hsymm1.symm ▸ ne_of_gt hks_lt3)
      exact not_four_ne_val_1432 hsymm0 hdel h01 (h12.trans hck) hks_lt3 hi0 hne1
        (ne_of_gt hck) hne3 hc1 (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
    · exact not_four_ne_val_1432 hsymm0 hdel h01 h12 h23 hi0 hne1 hi2 hne3 hc1 hc2 hc3

private lemma avoids_nWord1432_insertZero_after_zero_of_B {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (hπ : π ∈ avoidB1432Finset (m + 1)) :
    let k := π.symm 0
    (Equiv.Perm.insertPosVal k.succ 0 π).AvoidsPosetPattern (nPattern nWord1432) := by
  rcases mem_avoidB1432Finset_succ.mp hπ with ⟨hav, _, hsep⟩
  intro k; set ω := Equiv.Perm.insertPosVal k.succ 0 π
  rcases insertZero_after_props π (k := k) rfl (ω := ω) rfl with ⟨hsymm0, hsymm1, hω0, hω1⟩
  have hdel : (ω.deleteVal 0).AvoidsPosetPattern (nPattern nWord1432) := by simpa [ω] using hav
  have hck : k.castSucc < k.succ := Fin.castSucc_lt_succ
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1432_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  have hne1 : i₁ ≠ k.succ := fun h ↦ by subst h; have : (ω i₂).val < (ω k.succ).val := hc3; omega
  have hne3 : i₃ ≠ k.succ := fun h ↦ by subst h; have : (ω i₀).val < (ω k.succ).val := hc1; omega
  by_cases hi0 : i₀ = k.succ
  · subst hi0
    have h3o := one_lt_val_of_ne ω i₃ (hsymm0.symm ▸ hne3)
      (hsymm1.symm ▸ ne_of_gt (hck.trans (h01.trans (h12.trans h23))))
    exact not_four_ne_val_1432 hsymm0 hdel (hck.trans h01) h12 h23
      (ne_of_lt hck) hne1 (ne_of_gt (h01.trans h12)) hne3 (Fin.lt_def.mpr (by omega)) hc2 hc3
  · by_cases hi2 : i₂ = k.succ
    · subst hi2
      by_cases hi1 : i₁ = k.castSucc
      · subst hi1
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (ne_of_lt (h01.trans hck))
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hne3
        have hak : a < k := (Fin.strictMono_succAbove k.succ).lt_iff_lt.mp
          (by rw [Fin.succAbove_of_castSucc_lt k.succ k Fin.castSucc_lt_succ, ha]; exact h01)
        have hkb : k < b := (Fin.strictMono_succAbove k.succ).lt_iff_lt.mp
          (by rw [Fin.succAbove_of_castSucc_lt k.succ k Fin.castSucc_lt_succ, hb]
              exact hck.trans h23)
        rw [← ha, ← hb, Equiv.Perm.insertPosVal_succAbove, Equiv.Perm.insertPosVal_succAbove] at hc1
        exact lt_asymm hc1 ((Fin.strictMono_succAbove 0) (hsep a b hak hkb))
      · have h1o := one_lt_val_of_ne ω i₁ (hsymm0.symm ▸ hne1) (hsymm1.symm ▸ hi1)
        have h3o := one_lt_val_of_ne ω i₃ (hsymm0.symm ▸ hne3)
          (hsymm1.symm ▸ ne_of_gt (hck.trans h23))
        exact not_four_ne_val_1432 hsymm0 hdel h01 (lt_castSucc_of_lt_ne h12 hi1) (hck.trans h23)
          hi0 hne1 (ne_of_lt hck) hne3 hc1 (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
    · exact not_four_ne_val_1432 hsymm0 hdel h01 h12 h23 hi0 hne1 hi2 hne3 hc1 hc2 hc3

/-- Auxiliary recurrence `a(n) = 3 a(n - 1) - a(n - 2) + b(n - 1)` (`n ≥ 2`) for
`nPattern nWord1432`. -/
theorem avoidCount_nWord1432_eq_three_sub_add_b {n : ℕ} (hn : 2 ≤ n) :
    ((nPattern nWord1432).avoidCount n : ℤ) =
      3 * ((nPattern nWord1432).avoidCount (n - 1) : ℤ) -
        ((nPattern nWord1432).avoidCount (n - 2) : ℤ) + (avoidB1432Count (n - 1) : ℤ) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  let S := (nPattern nWord1432).avoidFinset (m + 2)
  have hpart := card_partition_four S
    (fun ω ↦ ω (Fin.last (m + 1)) = 0) (fun ω ↦ ω (Fin.last (m + 1)) = ⟨1, by omega⟩)
    (fun ω ↦ 1 < (ω (Fin.last (m + 1))).val ∧ ω.symm 0 < ω.symm ⟨1, by omega⟩)
    (fun ω ↦ 1 < (ω (Fin.last (m + 1))).val ∧ ω.symm ⟨1, by omega⟩ < ω.symm 0)
    (fun ω _ ↦ by
      rcases (show (ω (Fin.last (m + 1))).val = 0 ∨ (ω (Fin.last (m + 1))).val = 1 ∨
          1 < (ω (Fin.last (m + 1))).val by omega) with h0 | h1 | hgt
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Or.inl (Fin.ext h1))
      · have hne : ω.symm 0 ≠ ω.symm ⟨1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (ω.symm.injective h); simp at this
        exact (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inr (Or.inr (Or.inl ⟨hgt, h⟩)))
          (fun h ↦ Or.inr (Or.inr (Or.inr ⟨hgt, h⟩))))
    (fun _ _ ⟨h1, h2⟩ ↦ by have := congrArg Fin.val (h1.symm.trans h2); simp at this)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; simp at h2)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; simp at h2)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; simp at h2)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; simp at h2)
    (fun _ _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ lt_asymm h1 h2)
  have hc1 := card_avoidFinset_nWord1432_last_zero (m + 1)
  have hc2 : (S.filter fun ω ↦ ω (Fin.last (m + 1)) = ⟨1, by omega⟩).card =
      (nPattern nWord1432).avoidCount (m + 1) := by
    rw [avoidCount_def]
    exact card_eq_of_deletePos _ _ (Fin.last (m + 1)) ⟨1, by omega⟩
      (fun ω hω ↦ ⟨(Finset.mem_filter.mp hω).2,
        mem_avoidFinset.mpr ((mem_avoidFinset.mp (Finset.mem_filter.mp hω).1).deletePos _)⟩)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord1432_insertPosVal_last_le_one le_rfl (mem_avoidFinset.mp hπ)),
        Equiv.Perm.insertPosVal_self _ _ _⟩)
  let T := ((nPattern nWord1432).avoidFinset (m + 1)).filter fun π ↦ π (Fin.last m) ≠ 0
  have hc3 : (S.filter fun ω ↦
      1 < (ω (Fin.last (m + 1))).val ∧ ω.symm 0 < ω.symm ⟨1, by omega⟩).card = T.card := by
    refine card_eq_of_deleteVal _ _ 0 (fun π ↦ (π.symm 0).castSucc)
      (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω; have hav := mem_avoidFinset.mp hω.1
      rcases adj_zero_one_of_avoids_nWord1432 hav hω.2.1 with ⟨_, hi1_lt, hadj⟩
      have h01 : (ω.symm 0).val < (ω.symm ⟨1, by omega⟩).val := hω.2.2
      rcases deleteZero_castSucc_eq ω (by omega) with ⟨hkc, hkv⟩
      refine ⟨hkc.symm, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr (hav.deleteVal 0), fun h0 ↦ ?_⟩⟩
      have : ((ω.deleteVal 0).symm 0).val = m :=
        congrArg Fin.val ((ω.deleteVal 0).symm_apply_eq.mpr h0.symm)
      omega
    · rw [Finset.mem_filter, mem_avoidFinset] at hπ
      let k := π.symm 0
      have hk_lt : k.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) fun heq ↦
        hπ.2 ((Fin.ext heq : k = Fin.last m) ▸ π.apply_symm_apply 0)
      set ω := Equiv.Perm.insertPosVal k.castSucc 0 π
      rcases insertZero_before_props π (k := k) rfl (ω := ω) rfl with ⟨hu, hv, _, _⟩
      have hlast := one_lt_val_of_ne ω (Fin.last (m + 1))
        (by rw [hu]; exact Fin.ne_of_val_ne (by change m + 1 ≠ k.val; omega))
        (by rw [hv]; exact Fin.ne_of_val_ne (by change m + 1 ≠ k.val + 1; omega))
      refine Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord1432_insertZero_before_zero hπ.1), hlast, ?_⟩
      rw [hu, hv]; exact Fin.castSucc_lt_succ
  have hc4 : (S.filter fun ω ↦
      1 < (ω (Fin.last (m + 1))).val ∧ ω.symm ⟨1, by omega⟩ < ω.symm 0).card =
      avoidB1432Count (m + 1) := by
    rw [avoidB1432Count_def]
    refine card_eq_of_deleteVal _ _ 0 (fun π ↦ (π.symm 0).succ) (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω; have hav := mem_avoidFinset.mp hω.1
      rcases adj_zero_one_of_avoids_nWord1432 hav hω.2.1 with ⟨hi0_lt, _, hadj⟩
      have h10 : (ω.symm ⟨1, by omega⟩).val < (ω.symm 0).val := hω.2.2
      rcases deleteZero_succ_eq ω (by omega) with ⟨hks, hkv⟩
      refine ⟨hks.symm, mem_avoidB1432Finset_succ.mpr ⟨hav.deleteVal 0,
        Fin.lt_def.mpr (show ((ω.deleteVal 0).symm 0).val < m by omega), fun k j hk hj ↦ ?_⟩⟩
      rw [Equiv.Perm.deleteVal_lt_iff]; by_contra hge
      have hne_kj := (Fin.strictMono_succAbove (ω.symm 0)).injective.ne (ne_of_lt (hk.trans hj))
      have hlt : ω ((ω.symm 0).succAbove k) < ω ((ω.symm 0).succAbove j) :=
        lt_of_le_of_ne (not_lt.mp hge) (ω.injective.ne hne_kj)
      have hkc : (ω.symm 0).succAbove k < ω.symm ⟨1, by omega⟩ := by
        rw [Fin.lt_def, val_succAbove]; have : k.val < ((ω.deleteVal 0).symm 0).val := hk
        split_ifs <;> omega
      have h0j : ω.symm 0 < (ω.symm 0).succAbove j := by
        rw [Fin.lt_def, val_succAbove]; have : ((ω.deleteVal 0).symm 0).val < j.val := hj
        split_ifs <;> omega
      have hjv := one_lt_val_of_ne ω ((ω.symm 0).succAbove j) (Fin.succAbove_ne _ _)
        (ne_of_gt (hω.2.2.trans h0j))
      have hi0v : (ω (ω.symm 0)).val = 0 := congrArg Fin.val (ω.apply_symm_apply 0)
      have hi1v : (ω (ω.symm ⟨1, by omega⟩)).val = 1 :=
        congrArg Fin.val (ω.apply_symm_apply ⟨1, by omega⟩)
      rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1432_iff] at hav
      exact hav ⟨(ω.symm 0).succAbove k, ω.symm ⟨1, by omega⟩, ω.symm 0,
        (ω.symm 0).succAbove j, hkc, hω.2.2, h0j, hlt,
        Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    · rcases mem_avoidB1432Finset_succ.mp hπ with ⟨_, hk_lt, _⟩
      let k := π.symm 0; set ω := Equiv.Perm.insertPosVal k.succ 0 π
      rcases insertZero_after_props π (k := k) rfl (ω := ω) rfl with ⟨hu, hv, _, _⟩
      have hkv : k.val < m := hk_lt
      have hlast := one_lt_val_of_ne ω (Fin.last (m + 1))
        (by rw [hu]; exact Fin.ne_of_val_ne (by change m + 1 ≠ k.val + 1; omega))
        (by rw [hv]; exact Fin.ne_of_val_ne (by change m + 1 ≠ k.val; omega))
      refine Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord1432_insertZero_after_zero_of_B hπ), hlast, ?_⟩
      rw [hv, hu]; exact Fin.castSucc_lt_succ
  have hT : T.card + (((nPattern nWord1432).avoidFinset (m + 1)).filter fun π ↦
      π (Fin.last m) = 0).card = (nPattern nWord1432).avoidCount (m + 1) := by
    rw [avoidCount_def]
    exact (card_partition_two ((nPattern nWord1432).avoidFinset (m + 1))
      (fun π ↦ π (Fin.last m) ≠ 0) (fun π ↦ π (Fin.last m) = 0)
      (fun π _ ↦ ne_or_eq (π (Fin.last m)) 0) (fun _ _ ⟨h1, h2⟩ ↦ h1 h2)).symm
  rw [card_avoidFinset_nWord1432_last_zero m] at hT
  have hS : S.card = (nPattern nWord1432).avoidCount (m + 2) := (avoidCount_def _ _).symm
  rw [hS, hc1, hc2, hc3, hc4] at hpart; omega

private lemma insertOne_after_props {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    {k : Fin (m + 1)} (hk : k = π.symm 0) {ω : Equiv.Perm (Fin (m + 2))}
    (hω : ω = Equiv.Perm.insertPosVal k.succ (⟨1, by omega⟩ : Fin (m + 2)) π) :
    ω.symm ⟨1, by omega⟩ = k.succ ∧ ω.symm 0 = k.castSucc ∧
      (ω k.succ).val = 1 ∧ (ω k.castSucc).val = 0 := by
  subst hk; subst hω
  have hv : (Equiv.Perm.insertPosVal (π.symm 0).succ (⟨1, by omega⟩ : Fin (m + 2)) π).symm
      ⟨1, by omega⟩ = (π.symm 0).succ := Equiv.Perm.insertPosVal_symm_self _ _ π
  have hu : (Equiv.Perm.insertPosVal (π.symm 0).succ (⟨1, by omega⟩ : Fin (m + 2)) π).symm 0 =
      (π.symm 0).castSucc := by
    have hs := Equiv.Perm.insertPosVal_symm_succAbove (π.symm 0).succ
      (⟨1, by omega⟩ : Fin (m + 2)) π 0
    rw [succAbove_one_zero] at hs
    exact hs.trans (Fin.succAbove_of_castSucc_lt (π.symm 0).succ (π.symm 0) Fin.castSucc_lt_succ)
  exact ⟨hv, hu, congrArg Fin.val (Equiv.Perm.insertPosVal_self _ _ π),
    congrArg Fin.val (hu ▸ (Equiv.Perm.insertPosVal _ _ π).apply_symm_apply 0)⟩

private lemma avoids_nWord1432_insertOne_after_zero {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (hπ : π.AvoidsPosetPattern (nPattern nWord1432)) :
    let k := π.symm 0
    (Equiv.Perm.insertPosVal k.succ ⟨1, by omega⟩ π).AvoidsPosetPattern
      (nPattern nWord1432) := by
  intro k; set ω := Equiv.Perm.insertPosVal k.succ (⟨1, by omega⟩ : Fin (m + 2)) π
  rcases insertOne_after_props π (k := k) rfl (ω := ω) rfl with ⟨hsymm1, hsymm0, hω1, hω0⟩
  have hdel : (ω.deleteVal ⟨1, by omega⟩).AvoidsPosetPattern (nPattern nWord1432) := by
    simpa [ω] using hπ
  have hck : k.castSucc < k.succ := Fin.castSucc_lt_succ
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1432_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  have hne1 : i₁ ≠ k.succ := fun heq ↦ by
    subst heq; have : (ω i₂).val < (ω k.succ).val := hc3
    have hi2_eq : i₂ = k.castSucc := by
      rw [← hsymm0]; exact (ω.symm_apply_eq.mpr (Fin.ext (by simp only [Fin.val_zero]; omega))).symm
    exact absurd (hi2_eq ▸ h12) (lt_asymm hck)
  have hne3 : i₃ ≠ k.succ := fun heq ↦ by
    subst heq; have : (ω i₀).val < (ω k.succ).val := hc1
    have : (ω i₂).val < (ω k.succ).val := hc2
    exact absurd (ω.injective (Fin.ext (by omega))) (ne_of_lt (h01.trans h12))
  by_cases hi0 : i₀ = k.succ
  · subst hi0
    exact not_four_ne_val_1432 hsymm1 hdel (hck.trans h01) h12 h23
      (ne_of_lt hck) hne1 (ne_of_gt (h01.trans h12)) hne3
      (Fin.lt_def.mpr (by have : (ω k.succ).val < (ω i₃).val := hc1; omega)) hc2 hc3
  · by_cases hi2 : i₂ = k.succ
    · subst hi2
      have hi1_ne : i₁ ≠ k.castSucc := fun h ↦ by
        subst h; have : (ω k.succ).val < (ω k.castSucc).val := hc3; omega
      exact not_four_ne_val_1432 hsymm1 hdel h01 (lt_castSucc_of_lt_ne h12 hi1_ne)
        (hck.trans h23) hi0 hne1 (ne_of_lt hck) hne3 hc1
        (Fin.lt_def.mpr (by have : (ω k.succ).val < (ω i₃).val := hc2; omega))
        (Fin.lt_def.mpr (by have : (ω k.succ).val < (ω i₁).val := hc3; omega))
    · exact not_four_ne_val_1432 hsymm1 hdel h01 h12 h23 hi0 hne1 hi2 hne3 hc1 hc2 hc3

private lemma deleteOne_mem_avoidB1432Finset {m : ℕ} {ω : Equiv.Perm (Fin (m + 2))}
    (hω : ω ∈ avoidB1432Finset (m + 2))
    (hkv : ((ω.deleteVal ⟨1, by omega⟩).symm 0).val < m) :
    ω.deleteVal ⟨1, by omega⟩ ∈ avoidB1432Finset (m + 1) := by
  rcases mem_avoidB1432Finset_succ.mp hω with ⟨hav, _, hsep⟩
  refine mem_avoidB1432Finset_succ.mpr ⟨hav.deleteVal ⟨1, by omega⟩, hkv, fun k j hk hj ↦ ?_⟩
  rw [Equiv.Perm.deleteVal_lt_iff]
  have hs := Equiv.Perm.symm_succAbove_deleteVal_symm ω ⟨1, by omega⟩ 0
  rw [succAbove_one_zero] at hs
  exact hsep _ _ (hs ▸ (Fin.strictMono_succAbove (ω.symm ⟨1, by omega⟩)) hk)
    (hs ▸ (Fin.strictMono_succAbove (ω.symm ⟨1, by omega⟩)) hj)

private lemma insertOne_mem_avoidB1432Finset {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    {p : Fin (m + 2)} (hkp : (π.symm 0).castSucc < p)
    (hav : (Equiv.Perm.insertPosVal p ⟨1, by omega⟩ π).AvoidsPosetPattern (nPattern nWord1432))
    (hsep : ∀ a b : Fin (m + 1), a < π.symm 0 → π.symm 0 < b → π b < π a) :
    let ω := Equiv.Perm.insertPosVal p ⟨1, by omega⟩ π
    ω ∈ avoidB1432Finset (m + 2) ∧ ω.symm 0 = (π.symm 0).castSucc ∧ ω.symm ⟨1, by omega⟩ = p := by
  intro ω
  have hv : ω.symm ⟨1, by omega⟩ = p := Equiv.Perm.insertPosVal_symm_self p _ π
  have hu : ω.symm 0 = (π.symm 0).castSucc := by
    have hs := Equiv.Perm.insertPosVal_symm_succAbove p (⟨1, by omega⟩ : Fin (m + 2)) π 0
    rw [succAbove_one_zero] at hs
    exact hs.trans (Fin.succAbove_of_castSucc_lt p (π.symm 0) hkp)
  have hu_lt : ω.symm 0 < Fin.last (m + 1) := by
    rw [hu]; exact Fin.lt_def.mpr (by change (π.symm 0).val < m + 1; exact (π.symm 0).isLt)
  refine ⟨mem_avoidB1432Finset_succ.mpr ⟨hav, hu_lt, fun a b ha hb ↦ ?_⟩, hu, hv⟩
  rw [hu] at ha hb
  by_cases hbp : b = p
  · subst hbp
    have hwl : (ω b).val = 1 := congrArg Fin.val (Equiv.Perm.insertPosVal_self b _ π)
    have ha1 := one_lt_val_of_ne ω a (by rw [hu]; exact ne_of_lt ha)
      (by rw [hv]; exact ne_of_lt (ha.trans hkp))
    exact Fin.lt_def.mpr (by omega)
  · obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq (ne_of_lt (ha.trans hkp))
    obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hbp
    have hak : a' < π.symm 0 := by
      rw [← Fin.succAbove_of_castSucc_lt p (π.symm 0) hkp, ← ha'] at ha
      exact (Fin.strictMono_succAbove p).lt_iff_lt.mp ha
    have hkb : π.symm 0 < b' := (Fin.strictMono_succAbove p).lt_iff_lt.mp
      (by rw [Fin.succAbove_of_castSucc_lt p (π.symm 0) hkp, hb']; exact hb)
    rw [← ha', ← hb', Equiv.Perm.insertPosVal_succAbove, Equiv.Perm.insertPosVal_succAbove]
    exact (Fin.strictMono_succAbove (⟨1, by omega⟩ : Fin (m + 2))) (hsep a' b' hak hkb)

private lemma mem_avoidB1432Finset_succ_cases {m : ℕ} {ω : Equiv.Perm (Fin (m + 2))}
    (hω : ω ∈ avoidB1432Finset (m + 2)) :
    let i := ω.symm 0
    let j := ω.symm ⟨1, by omega⟩
    (i.val = m ∧ j = Fin.last (m + 1)) ∨
      (i.val < m ∧ j.val = i.val + 1) ∨
      (i.val < m ∧ j = Fin.last (m + 1)) := by
  rcases mem_avoidB1432Finset_succ.mp hω with ⟨hav, hi_lt, hsep⟩
  intro i j
  have hi_val_lt : i.val < m + 1 := hi_lt
  have hi0v : (ω i).val = 0 := congrArg Fin.val (ω.apply_symm_apply 0)
  have hj1v : (ω j).val = 1 := congrArg Fin.val (ω.apply_symm_apply ⟨1, by omega⟩)
  have hne : i ≠ j := fun h ↦ by have := congrArg (fun x ↦ (ω x).val) h; omega
  have hij : i < j := by
    by_contra hle
    have hlt := hsep j (Fin.last (m + 1)) (lt_of_le_of_ne (not_lt.mp hle) hne.symm) hi_lt
    have hlv : (ω (Fin.last (m + 1))).val = 0 := by
      have : (ω (Fin.last (m + 1))).val < (ω j).val := hlt; omega
    have hi_eq : i = Fin.last (m + 1) := ω.symm_apply_eq.mpr (Fin.ext hlv.symm)
    exact lt_irrefl _ (hi_eq ▸ hi_lt)
  have hij_v : i.val < j.val := hij
  rcases (show i.val = m ∨ i.val < m by omega) with him | him
  · have := j.isLt; exact Or.inl ⟨him, Fin.ext (by change j.val = m + 1; omega)⟩
  · by_cases hjm : j = Fin.last (m + 1)
    · exact Or.inr (Or.inr ⟨him, hjm⟩)
    · by_cases hadj : j.val = i.val + 1
      · exact Or.inr (Or.inl ⟨him, hadj⟩)
      · exfalso
        have hj_lt : j.val < m + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt)
          (Fin.val_ne_of_ne hjm)
        let r : Fin (m + 2) := ⟨i.val + 1, by omega⟩
        have hr := one_lt_val_of_ne ω r
          (show r ≠ i from Fin.ne_of_val_ne (by change i.val + 1 ≠ i.val; omega))
          (show r ≠ j from Fin.ne_of_val_ne (by change i.val + 1 ≠ j.val; omega))
        have hl := one_lt_val_of_ne ω (Fin.last (m + 1))
          (show Fin.last (m + 1) ≠ i from Fin.ne_of_val_ne (by change m + 1 ≠ i.val; omega))
          (Ne.symm hjm)
        rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1432_iff] at hav
        exact hav ⟨i, r, j, Fin.last (m + 1), Fin.lt_def.mpr (by change i.val < i.val + 1; omega),
          Fin.lt_def.mpr (by change i.val + 1 < j.val; omega), Fin.lt_def.mpr hj_lt,
          Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

/-- Auxiliary recurrence `b(n) = 2 b(n - 1) + a(n - 2)` (`n ≥ 2`) for `avoidB1432Count`. -/
theorem avoidB1432Count_rec {n : ℕ} (hn : 2 ≤ n) :
    avoidB1432Count n =
      2 * avoidB1432Count (n - 1) + (nPattern nWord1432).avoidCount (n - 2) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  let B := avoidB1432Finset (m + 2)
  have hpart := card_partition_three B
    (fun ω ↦ (ω.symm 0).val = m ∧ ω.symm ⟨1, by omega⟩ = Fin.last (m + 1))
    (fun ω ↦ (ω.symm 0).val < m ∧ (ω.symm ⟨1, by omega⟩).val = (ω.symm 0).val + 1)
    (fun ω ↦ (ω.symm 0).val < m ∧ ω.symm ⟨1, by omega⟩ = Fin.last (m + 1))
    (fun _ hω ↦ mem_avoidB1432Finset_succ_cases hω)
    (fun _ _ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ by omega)
    (fun _ _ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ by omega)
    (fun ω _ ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ ↦ by
      have : (ω.symm ⟨1, by omega⟩).val = m + 1 := congrArg Fin.val h3; omega)
  let M := ((nPattern nWord1432).avoidFinset (m + 1)).filter fun π ↦ π (Fin.last m) = 0
  have hc1 : (B.filter fun ω ↦
      (ω.symm 0).val = m ∧ ω.symm ⟨1, by omega⟩ = Fin.last (m + 1)).card = M.card := by
    refine card_eq_of_deletePos _ _ (Fin.last (m + 1)) ⟨1, by omega⟩
      (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω; have hB := mem_avoidB1432Finset_succ.mp hω.1
      have hwl : ω (Fin.last (m + 1)) = ⟨1, by omega⟩ := (ω.symm_apply_eq.mp hω.2.2).symm
      have hwm : ω ⟨m, by omega⟩ = 0 :=
        (ω.symm_apply_eq.mp (Fin.ext hω.2.1 : ω.symm 0 = ⟨m, by omega⟩)).symm
      refine ⟨hwl, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr (hB.1.deletePos _), ?_⟩⟩
      have hs := Equiv.Perm.succAbove_deletePos ω (Fin.last (m + 1)) (Fin.last m)
      rw [hwl, Fin.succAbove_last] at hs
      change (⟨1, by omega⟩ : Fin (m + 2)).succAbove (ω.deletePos (Fin.last (m + 1)) (Fin.last m)) =
        ω ⟨m, by omega⟩ at hs
      rw [hwm, ← succAbove_one_zero m] at hs
      exact (Fin.strictMono_succAbove (⟨1, by omega⟩ : Fin (m + 2))).injective hs
    · rw [Finset.mem_filter, mem_avoidFinset] at hπ
      have hkm : π.symm 0 = Fin.last m := π.symm_apply_eq.mpr hπ.2.symm
      have hkp : (π.symm 0).castSucc < Fin.last (m + 1) := by
        rw [hkm]; exact Fin.lt_def.mpr (show m < m + 1 by omega)
      rcases insertOne_mem_avoidB1432Finset hkp
        (avoids_nWord1432_insertPosVal_last_le_one le_rfl hπ.1)
        (fun a b _ hb ↦ absurd (hkm ▸ hb) (not_lt.mpr (Fin.le_last b))) with ⟨hmem, hu, hv⟩
      exact Finset.mem_filter.mpr ⟨hmem, by rw [hu, hkm]; rfl, hv⟩
  have hc2 : (B.filter fun ω ↦
      (ω.symm 0).val < m ∧ (ω.symm ⟨1, by omega⟩).val = (ω.symm 0).val + 1).card =
      avoidB1432Count (m + 1) := by
    rw [avoidB1432Count_def]
    refine card_eq_of_deleteVal _ _ ⟨1, by omega⟩ (fun π ↦ (π.symm 0).succ)
      (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      rcases deleteOne_succ_eq ω hω.2.2.symm with ⟨hks, hkv⟩
      exact ⟨hks.symm, deleteOne_mem_avoidB1432Finset hω.1 (by omega)⟩
    · rcases mem_avoidB1432Finset_succ.mp hπ with ⟨hav, hk_lt, hsep⟩
      rcases insertOne_mem_avoidB1432Finset Fin.castSucc_lt_succ
        (avoids_nWord1432_insertOne_after_zero hav) hsep with ⟨hmem, hu, hv⟩
      have hkv : (π.symm 0).val < m := hk_lt
      exact Finset.mem_filter.mpr ⟨hmem, by rw [hu]; exact hkv, by rw [hv, hu]; rfl⟩
  have hc3 : (B.filter fun ω ↦
      (ω.symm 0).val < m ∧ ω.symm ⟨1, by omega⟩ = Fin.last (m + 1)).card =
      avoidB1432Count (m + 1) := by
    rw [avoidB1432Count_def]
    refine card_eq_of_deleteVal _ _ ⟨1, by omega⟩ (fun _ ↦ Fin.last (m + 1))
      (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      rcases deleteOne_last_eq ω hω.2.2 with ⟨_, hkv⟩
      exact ⟨hω.2.2, deleteOne_mem_avoidB1432Finset hω.1 (by omega)⟩
    · rcases mem_avoidB1432Finset_succ.mp hπ with ⟨hav, hk_lt, hsep⟩
      have hkv : (π.symm 0).val < m := hk_lt
      have hkp : (π.symm 0).castSucc < Fin.last (m + 1) :=
        Fin.lt_def.mpr (show (π.symm 0).val < m + 1 by omega)
      rcases insertOne_mem_avoidB1432Finset hkp
        (avoids_nWord1432_insertPosVal_last_le_one le_rfl hav) hsep with ⟨hmem, hu, hv⟩
      exact Finset.mem_filter.mpr ⟨hmem, by rw [hu]; exact hkv, hv⟩
  have hM : M.card = (nPattern nWord1432).avoidCount m := card_avoidFinset_nWord1432_last_zero m
  have hB : B.card = avoidB1432Count (m + 2) := rfl
  rw [hB, hc1, hc2, hc3, hM] at hpart
  omega

/-- Length-two base case `b(2) = 1` for `avoidB1432Count`. -/
@[simp, grind =] theorem avoidB1432Count_two : avoidB1432Count 2 = 1 := by
  rw [avoidB1432Count_rec (by decide)]; simp

private lemma avoidB1432Count_succ_eq (m : ℕ) :
    (avoidB1432Count (m + 1) : ℤ) =
      ((nPattern nWord1432).avoidCount (m + 1) : ℤ) -
        2 * ((nPattern nWord1432).avoidCount m : ℤ) + 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hb : (avoidB1432Count (k + 2) : ℤ) =
        2 * (avoidB1432Count (k + 1) : ℤ) + ((nPattern nWord1432).avoidCount k : ℤ) := by
      simpa [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] using
        (by exact_mod_cast avoidB1432Count_rec (n := k + 2) (by omega) :
          (avoidB1432Count (k + 2) : ℤ) = _)
    have ha := avoidCount_nWord1432_eq_three_sub_add_b (n := k + 2) (by omega)
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at ha
    linarith

/-- Exact formula `b(n) = a(n) - 2 a(n - 1) + 1` (`n ≥ 1`) relating `avoidB1432Count` to
`avoidCount` for `nPattern nWord1432`. -/
theorem avoidB1432Count_eq_avoidCount {n : ℕ} (hn : 1 ≤ n) :
    (avoidB1432Count n : ℤ) =
      ((nPattern nWord1432).avoidCount n : ℤ) -
        2 * ((nPattern nWord1432).avoidCount (n - 1) : ℤ) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm 1 m] using avoidB1432Count_succ_eq m

/-- Linear avoidance recurrence `a(n) = 4 a(n - 1) - 3 a(n - 2) + 1` (`n ≥ 2`) for the
N-pattern `nPattern nWord1432`. -/
theorem avoidCount_nWord1432_rec {n : ℕ} (hn : 2 ≤ n) :
    ((nPattern nWord1432).avoidCount n : ℤ) =
      4 * ((nPattern nWord1432).avoidCount (n - 1) : ℤ) -
        3 * ((nPattern nWord1432).avoidCount (n - 2) : ℤ) + 1 := by
  have ha := avoidCount_nWord1432_eq_three_sub_add_b hn
  have hb := avoidB1432Count_eq_avoidCount (n := n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at hb
  linarith

/-- Closed-form avoidance count `a(n) = (3 ^ n + 3 - 2 * n) / 4` for `nPattern nWord1432`. -/
theorem avoidCount_nWord1432 (n : ℕ) :
    (nPattern nWord1432).avoidCount n = (3 ^ n + 3 - 2 * n) / 4 :=
  avoidCount_classOne (avoidCount_nPattern_one nWord1432) (fun _ hk ↦ avoidCount_nWord1432_rec hk) n

/-- Rational closed-form avoidance count `a(n) = (3 ^ n - 2 * n + 3) / 4` for
`nPattern nWord1432`. -/
theorem avoidCount_nWord1432_rat (n : ℕ) :
    ((nPattern nWord1432).avoidCount n : ℚ) = ((3 : ℚ) ^ n - 2 * (n : ℚ) + 3) / 4 :=
  avoidCount_classOne_rat (avoidCount_nPattern_one nWord1432)
    (fun _ hk ↦ avoidCount_nWord1432_rec hk) n

/-- Polynomial ordinary generating function identity
`(1 - 3 X) (1 - X)^2 A(X) = (1 - 2 X)^2` for `nPattern nWord1432`. -/
theorem mul_avoidOgf_nWord1432 :
    (1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2 * (nPattern nWord1432).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 :=
  mul_avoidOgf_classOne (avoidCount_nPattern_one nWord1432) (fun _ hk ↦ avoidCount_nWord1432_rec hk)

/-- Rational ordinary generating function `A(X) = (1 - 2 X)^2 * ((1 - 3 X) (1 - X)^2)⁻¹` for
`nPattern nWord1432`. -/
theorem avoidOgf_nWord1432 :
    (nPattern nWord1432).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 * ((1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2)⁻¹ :=
  avoidOgf_classOne (avoidCount_nPattern_one nWord1432) (fun _ hk ↦ avoidCount_nWord1432_rec hk)

/-- Non-trivial Wilf-equivalence between `nPattern nWord1432` and `nPattern nWord2134`. -/
theorem isWilfEquivalent_nWord1432_nWord2134 :
    (nPattern nWord1432).IsWilfEquivalent (nPattern nWord2134) := by
  rw [isWilfEquivalent_def]
  intro n
  rw [avoidCount_nWord1432, avoidCount_nWord2134]

/-- Every N-word in the dihedral orbit `{1432, 4123, 3214, 2341}` of `nWord1432` defines an
N-pattern Wilf-equivalent to `nPattern nWord1432`. -/
theorem isWilfEquivalent_of_mem_nWordOrbit_nWord1432 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord1432, nWord4123, nWord3214, nWord2341} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).IsWilfEquivalent (nPattern nWord1432) := by
  rw [← nWordOrbit_tableOne_rows.2.2.2.2.1] at hw
  exact isWilfEquivalent_of_mem_nWordOrbit hw

/-- Closed-form avoidance count `(3 ^ n + 3 - 2 * n) / 4` for every N-word in
`{1432, 4123, 3214, 2341}`. -/
theorem avoidCount_of_mem_nWordOrbit_nWord1432 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord1432, nWord4123, nWord3214, nWord2341} : Finset (Equiv.Perm (Fin 4))))
    (n : ℕ) :
    (nPattern w).avoidCount n = (3 ^ n + 3 - 2 * n) / 4 := by
  rw [(isWilfEquivalent_def _ _).mp (isWilfEquivalent_of_mem_nWordOrbit_nWord1432 hw) n,
    avoidCount_nWord1432]

/-- Rational ordinary generating function `(1 - 2 X)^2 * ((1 - 3 X) (1 - X)^2)⁻¹` for every
N-word in `{1432, 4123, 3214, 2341}`. -/
theorem avoidOgf_of_mem_nWordOrbit_nWord1432 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord1432, nWord4123, nWord3214, nWord2341} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 * ((1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2)⁻¹ := by
  rw [(isWilfEquivalent_iff_avoidOgf_eq _ _).mp
    (isWilfEquivalent_of_mem_nWordOrbit_nWord1432 hw), avoidOgf_nWord1432]

end Pattern1432

end Papers.arxiv_2204_08936
