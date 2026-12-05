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
# Wilf-Equivalence Class 2 of N-Patterns: `3124`

Bijective enumeration, three-term recurrence for $n \ge 3$ (with explicit `n = 2` recurrence
erratum counterexample), closed-form binomial sum, ordinary generating function, and dihedral
symmetry-orbit corollaries for the N-pattern `nPattern nWord3124` (`{3124, 2431, 1342, 4213}`)
from Section 3 (Theorem 3.2, , lines 439–460; Table 1 Row 6) of Sergey Kitaev and
Artem Pyatkin, *On permutations avoiding partially ordered patterns defined by bipartite graphs*
(`arXiv:2204.08936`, `main.tex`), formalized under standard Lean
axioms.

## Main declarations

- `avoidCount_nWord3124_rec`, `avoidCount_nWord3124_erratum_two`: three-term recurrence
  $a(n) = 4a(n - 1) - 3a(n - 2) + a(n - 3)$ for $n \ge 3$, and the genuine-carrier
  counterexample showing failure at $n = 2$ under $a(-1) = 0$.
- `avoidCount_nWord3124`, `avoidCount_nWord3124_init`, `mul_avoidOgf_nWord3124`,
  `avoidOgf_nWord3124`: closed form $\sum_{i=0}^{n-1} \binom{n+2i-1}{3i}$ ($n \ge 1$), initial
  terms $(1, 1, 2, 6, 19, 60)$, and rational ordinary generating function for `3124`.
- `isWilfEquivalent_of_mem_nWordOrbit_nWord3124`, `avoidCount_of_mem_nWordOrbit_nWord3124`,
  `avoidOgf_of_mem_nWordOrbit_nWord3124`: orbit corollaries for `{3124, 2431, 1342, 4213}`.

## Source correspondence

Corresponds to Section 3 Theorem 3.2 (, , lines 439–460)
and Table 1 Row 6 (, lines 690–749) of
`main.tex` (`arXiv:2204.08936`).

## Formalization Notes

Theorem 3.2 states the three-term recurrence
$a(n) = 4a(n - 1) - 3a(n - 2) + a(n - 3)$ for $n \ge 2$ together with $a(0) = a(1) = 1$. Under the
standard generating-function convention $a(k) = 0$ for $k < 0$, the right-hand side at $n = 2$
evaluates to $4 a(1) - 3 a(0) + a(-1) = 1$, whereas $a(2) = 2$
(`avoidCount_nWord3124_erratum_two`). The recurrence holds for all $n \ge 3$
(`avoidCount_nWord3124_rec`).
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section Pattern3124

private noncomputable def b3124FinsetTwo (m : ℕ) : Finset (Equiv.Perm (Fin (m + 2))) := by
  classical
  exact ((nPattern nWord3124).avoidFinset (m + 2)).filter fun ω ↦
    1 < (ω 0).val ∧ (ω (Fin.last (m + 1))).val = 1

private noncomputable def b3124CountTwo (m : ℕ) : ℕ := (b3124FinsetTwo m).card

private lemma mem_b3124FinsetTwo {m : ℕ} {ω : Equiv.Perm (Fin (m + 2))} :
    ω ∈ b3124FinsetTwo m ↔
      ω.AvoidsPosetPattern (nPattern nWord3124) ∧
        1 < (ω 0).val ∧ (ω (Fin.last (m + 1))).val = 1 := by
  classical
  change ω ∈ ((nPattern nWord3124).avoidFinset (m + 2)).filter _ ↔ _
  rw [Finset.mem_filter, mem_avoidFinset]

private lemma b3124CountTwo_zero : b3124CountTwo 0 = 0 := by
  classical
  change (b3124FinsetTwo 0).card = 0
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ω hω; have := (mem_b3124FinsetTwo.mp hω).2.1; have := (ω 0).isLt; omega

private lemma not_four_ne_3124 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))} {pos : Fin (m + 1)}
    (hav : (ω.deletePos pos).AvoidsPosetPattern (nPattern nWord3124))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ pos) (hne1 : j₁ ≠ pos) (hne2 : j₂ ≠ pos) (hne3 : j₃ ≠ pos)
    (hc1 : ω j₂ < ω j₀) (hc2 : ω j₁ < ω j₀) (hc3 : ω j₁ < ω j₃) : False :=
  not_four_ne_of_avoids_deletePos hav h01 h12 h23 hne0 hne1 hne2 hne3
    (by simpa [show nWord3124 0 = 2 by decide, show nWord3124 1 = 0 by decide])
    (by simpa [show nWord3124 2 = 1 by decide, show nWord3124 1 = 0 by decide])
    (by simpa [show nWord3124 2 = 1 by decide, show nWord3124 3 = 3 by decide])

private lemma not_four_ne_zero_3124 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    (hav : (ω.deletePos 0).AvoidsPosetPattern (nPattern nWord3124))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ 0) (hc1 : ω j₂ < ω j₀) (hc2 : ω j₁ < ω j₀) (hc3 : ω j₁ < ω j₃) : False :=
  have hp0 : 0 < j₀ := Fin.pos_of_ne_zero hne0
  not_four_ne_3124 hav h01 h12 h23 hne0 (ne_of_gt (hp0.trans h01))
    (ne_of_gt ((hp0.trans h01).trans h12)) (ne_of_gt (((hp0.trans h01).trans h12).trans h23))
    hc1 hc2 hc3

private lemma not_four_ne_last_3124 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    (hav : (ω.deletePos (Fin.last m)).AvoidsPosetPattern (nPattern nWord3124))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne3 : j₃ ≠ Fin.last m)
    (hc1 : ω j₂ < ω j₀) (hc2 : ω j₁ < ω j₀) (hc3 : ω j₁ < ω j₃) : False :=
  have hlt3 : j₃ < Fin.last m := lt_of_le_of_ne (Fin.le_last j₃) hne3
  not_four_ne_3124 hav h01 h12 h23
    (ne_of_lt (h01.trans (h12.trans (h23.trans hlt3))))
    (ne_of_lt (h12.trans (h23.trans hlt3))) (ne_of_lt (h23.trans hlt3)) hne3 hc1 hc2 hc3

private lemma avoids_nWord3124_insertPosVal_zero_le_one {m : ℕ} {v : Fin (m + 1)}
    (hv : v.val ≤ 1) {π : Equiv.Perm (Fin m)}
    (hπ : π.AvoidsPosetPattern (nPattern nWord3124)) :
    (Equiv.Perm.insertPosVal 0 v π).AvoidsPosetPattern (nPattern nWord3124) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3124_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let ω := Equiv.Perm.insertPosVal 0 v π
  have hdel : (ω.deletePos 0).AvoidsPosetPattern (nPattern nWord3124) := by simpa [ω] using hπ
  by_cases hi0 : i₀ = 0
  · subst hi0
    have hw0 : (ω 0).val = v.val := congrArg Fin.val (Equiv.Perm.insertPosVal_self 0 v π)
    have hlt2 : (ω i₂).val < (ω 0).val := hc1; have hlt1 : (ω i₁).val < (ω 0).val := hc2
    exact absurd (ω.injective (Fin.ext (by omega))) (ne_of_lt h12)
  · exact not_four_ne_zero_3124 hdel h01 h12 h23 hi0 hc1 hc2 hc3

private lemma avoids_nWord3124_insertPosVal_last_zero {m : ℕ} {π : Equiv.Perm (Fin m)}
    (hπ : π.AvoidsPosetPattern (nPattern nWord3124)) :
    (Equiv.Perm.insertPosVal (Fin.last m) 0 π).AvoidsPosetPattern (nPattern nWord3124) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3124_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let ω := Equiv.Perm.insertPosVal (Fin.last m) 0 π
  have hdel : (ω.deletePos (Fin.last m)).AvoidsPosetPattern (nPattern nWord3124) := by
    simpa [ω] using hπ
  by_cases hi3 : i₃ = Fin.last m
  · subst hi3; change ω i₁ < ω (Fin.last m) at hc3
    rw [Equiv.Perm.insertPosVal_self] at hc3; exact Fin.not_lt_zero _ hc3
  · exact not_four_ne_last_3124 hdel h01 h12 h23 hi3 hc1 hc2 hc3

private lemma card_avoidFinset_nWord3124_zero_eq_zero (m : ℕ) :
    (((nPattern nWord3124).avoidFinset (m + 1)).filter fun ω ↦ ω 0 = 0).card =
      (nPattern nWord3124).avoidCount m := by
  classical
  rw [avoidCount_def]
  exact card_eq_of_deletePos _ _ 0 0
    (fun ω hω ↦ ⟨(Finset.mem_filter.mp hω).2,
      mem_avoidFinset.mpr ((mem_avoidFinset.mp (Finset.mem_filter.mp hω).1).deletePos 0)⟩)
    (fun π hπ ↦ Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
      (avoids_nWord3124_insertPosVal_zero_le_one (Nat.zero_le 1) (mem_avoidFinset.mp hπ)),
      Equiv.Perm.insertPosVal_self 0 0 π⟩)

private lemma card_avoidFinset_nWord3124_last_eq_zero (m : ℕ) :
    (((nPattern nWord3124).avoidFinset (m + 1)).filter fun ω ↦ ω (Fin.last m) = 0).card =
      (nPattern nWord3124).avoidCount m := by
  classical
  rw [avoidCount_def]
  exact card_eq_of_deletePos _ _ (Fin.last m) 0
    (fun ω hω ↦ ⟨(Finset.mem_filter.mp hω).2, mem_avoidFinset.mpr
      ((mem_avoidFinset.mp (Finset.mem_filter.mp hω).1).deletePos (Fin.last m))⟩)
    (fun π hπ ↦ Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
      (avoids_nWord3124_insertPosVal_last_zero (mem_avoidFinset.mp hπ)),
      Equiv.Perm.insertPosVal_self (Fin.last m) 0 π⟩)

private lemma endpoint_le_one_of_avoids_nWord3124 {m : ℕ} {ω : Equiv.Perm (Fin (m + 2))}
    (hω : ω.AvoidsPosetPattern (nPattern nWord3124)) :
    (ω 0).val ≤ 1 ∨ (ω (Fin.last (m + 1))).val ≤ 1 := by
  by_contra h; push Not at h; rcases h with ⟨h0, hl⟩
  let r₀ := ω.symm 0; let r₁ := ω.symm ⟨1, by omega⟩
  have hr0_v : (ω r₀).val = 0 := by simp [r₀]
  have hr1_v : (ω r₁).val = 1 := by simp [r₁]
  have h00 := symm_val_ne_of_val_ne ω 0 0 (show (ω 0).val ≠ 0 by omega)
  have h0l := symm_val_ne_of_val_ne ω 0 (Fin.last (m + 1)) (show _ ≠ 0 by omega)
  have h10 := symm_val_ne_of_val_ne ω ⟨1, by omega⟩ 0 (show (ω 0).val ≠ 1 by omega)
  have h1l := symm_val_ne_of_val_ne ω ⟨1, by omega⟩ (Fin.last (m + 1)) (show _ ≠ 1 by omega)
  have := r₀.isLt; have := r₁.isLt
  have hne : r₀ ≠ r₁ := fun heq ↦ by rw [heq] at hr0_v; omega
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3124_iff] at hω
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hω ⟨0, r₀, r₁, Fin.last (m + 1),
      Fin.lt_def.mpr (show 0 < r₀.val by change r₀.val ≠ 0 at h00; omega), hlt,
      Fin.lt_def.mpr (show r₁.val < m + 1 by change r₁.val ≠ m + 1 at h1l; omega),
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · exact hω ⟨0, r₁, r₀, Fin.last (m + 1),
      Fin.lt_def.mpr (show 0 < r₁.val by change r₁.val ≠ 0 at h10; omega), hlt,
      Fin.lt_def.mpr (show r₀.val < m + 1 by change r₀.val ≠ m + 1 at h0l; omega),
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private lemma avoidCount_nWord3124_eq_three_sub_add_b (m : ℕ) :
    ((nPattern nWord3124).avoidCount (m + 2) : ℤ) =
      3 * ((nPattern nWord3124).avoidCount (m + 1) : ℤ) -
        ((nPattern nWord3124).avoidCount m : ℤ) + (b3124CountTwo m : ℤ) := by
  classical
  let S := (nPattern nWord3124).avoidFinset (m + 2)
  have hpart := card_partition_four S
    (fun ω ↦ ω 0 = 0) (fun ω ↦ ω 0 = ⟨1, by omega⟩)
    (fun ω ↦ 1 < (ω 0).val ∧ ω (Fin.last (m + 1)) = 0)
    (fun ω ↦ 1 < (ω 0).val ∧ (ω (Fin.last (m + 1))).val = 1)
    (fun ω hω ↦ by
      by_cases h0 : (ω 0).val ≤ 1
      · exact (Nat.le_one_iff_eq_zero_or_eq_one.mp h0).elim
          (fun hz ↦ Or.inl (Fin.ext hz)) (fun ho ↦ Or.inr (Or.inl (Fin.ext ho)))
      · have hl := (endpoint_le_one_of_avoids_nWord3124 (mem_avoidFinset.mp hω)).resolve_left h0
        exact (Nat.le_one_iff_eq_zero_or_eq_one.mp hl).elim
          (fun hz ↦ Or.inr (Or.inr (Or.inl ⟨by omega, Fin.ext hz⟩)))
          (fun ho ↦ Or.inr (Or.inr (Or.inr ⟨by omega, ho⟩))))
    (fun _ _ ⟨h1, h2⟩ ↦ by have := congrArg Fin.val (h1.symm.trans h2); simp at this)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by simp_all) (fun _ _ ⟨h1, h2, _⟩ ↦ by simp_all)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by simp_all) (fun _ _ ⟨h1, h2, _⟩ ↦ by simp_all)
    (fun _ _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ by simp_all)
  have hc1 := card_avoidFinset_nWord3124_zero_eq_zero (m + 1)
  have hc2 : (S.filter fun ω ↦ ω 0 = ⟨1, by omega⟩).card =
      (nPattern nWord3124).avoidCount (m + 1) := by
    rw [avoidCount_def]
    exact card_eq_of_deletePos _ _ 0 ⟨1, by omega⟩
      (fun ω hω ↦ ⟨(Finset.mem_filter.mp hω).2,
        mem_avoidFinset.mpr ((mem_avoidFinset.mp (Finset.mem_filter.mp hω).1).deletePos 0)⟩)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord3124_insertPosVal_zero_le_one le_rfl (mem_avoidFinset.mp hπ)),
        Equiv.Perm.insertPosVal_self 0 _ π⟩)
  let T := ((nPattern nWord3124).avoidFinset (m + 1)).filter fun π ↦ π 0 ≠ 0
  have hc3 : (S.filter fun ω ↦ 1 < (ω 0).val ∧ ω (Fin.last (m + 1)) = 0).card = T.card := by
    refine card_eq_of_deletePos _ _ (Fin.last (m + 1)) 0 (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      refine ⟨hω.2.2, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        ((mem_avoidFinset.mp hω.1).deletePos _), fun h0 ↦ ?_⟩⟩
      have hs := Equiv.Perm.succAbove_deletePos ω (Fin.last (m + 1)) 0
      rw [hω.2.2, h0, Fin.succAbove_zero, Fin.succAbove_last] at hs
      have := congrArg Fin.val hs.symm; simp at this; omega
    · rw [Finset.mem_filter, mem_avoidFinset] at hπ ⊢
      refine ⟨avoids_nWord3124_insertPosVal_last_zero hπ.1, ?_,
        Equiv.Perm.insertPosVal_self _ _ _⟩
      have hne : 0 < (π 0).val := Nat.pos_of_ne_zero fun hz ↦ hπ.2 (Fin.ext hz)
      have h0 := Equiv.Perm.insertPosVal_succAbove (Fin.last (m + 1)) 0 π 0
      rw [Fin.succAbove_last, Fin.succAbove_zero] at h0
      change 1 < (Equiv.Perm.insertPosVal _ _ _ ((0 : Fin (m + 1)).castSucc)).val
      rw [h0, Fin.val_succ]; omega
  have hT :
      T.card + (nPattern nWord3124).avoidCount m = (nPattern nWord3124).avoidCount (m + 1) := by
    rw [← card_avoidFinset_nWord3124_zero_eq_zero m, avoidCount_def]
    exact (card_partition_two ((nPattern nWord3124).avoidFinset (m + 1)) (fun π ↦ π 0 ≠ 0)
      (fun π ↦ π 0 = 0) (fun π _ ↦ ne_or_eq (π 0) 0) (fun _ _ ⟨h1, h2⟩ ↦ h1 h2)).symm
  have hS : S.card = (nPattern nWord3124).avoidCount (m + 2) := (avoidCount_def _ _).symm
  have hc4 : (S.filter fun ω ↦ 1 < (ω 0).val ∧ (ω (Fin.last (m + 1))).val = 1).card =
      b3124CountTwo m := rfl
  rw [hS, hc1, hc2, hc3, hc4] at hpart; omega

private noncomputable def sep3124Finset (m : ℕ) : Finset (Equiv.Perm (Fin (m + 2))) := by
  classical
  exact ((nPattern nWord3124).avoidFinset (m + 2)).filter fun π ↦
    π 0 ≠ 0 ∧ ∀ i₀ i₂ : Fin (m + 2), i₀ < π.symm 0 → π.symm 0 < i₂ → π i₀ < π i₂

private lemma mem_sep3124Finset {m : ℕ} {π : Equiv.Perm (Fin (m + 2))} :
    π ∈ sep3124Finset m ↔
      π.AvoidsPosetPattern (nPattern nWord3124) ∧ π 0 ≠ 0 ∧
        ∀ i₀ i₂ : Fin (m + 2), i₀ < π.symm 0 → π.symm 0 < i₂ → π i₀ < π i₂ := by
  classical
  change π ∈ ((nPattern nWord3124).avoidFinset (m + 2)).filter _ ↔ _
  rw [Finset.mem_filter, mem_avoidFinset]

private lemma b3124CountTwo_succ_eq_card_sep (m : ℕ) :
    b3124CountTwo (m + 1) = (sep3124Finset m).card := by
  classical
  change (b3124FinsetTwo (m + 1)).card = (sep3124Finset m).card
  let val1 : Fin (m + 3) := ⟨1, by omega⟩
  refine card_eq_of_deletePos _ _ (Fin.last (m + 2)) val1 (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
  · rcases mem_b3124FinsetTwo.mp hω with ⟨hav, h0_gt, hl_eq⟩
    have hwl : ω (Fin.last (m + 2)) = val1 := Fin.ext hl_eq
    let π := ω.deletePos (Fin.last (m + 2))
    have hπ0 : π 0 ≠ 0 := fun hz ↦ by
      have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos ω (Fin.last (m + 2)) 0)
      rw [hwl, hz, Fin.succAbove_last] at hs
      change (val1.succAbove 0).val = (ω 0).val at hs; rw [val_succAbove] at hs
      simp only [val1, Fin.val_zero, Nat.zero_lt_one, ↓reduceIte] at hs; omega
    have hsep : ∀ i₀ i₂ : Fin (m + 2), i₀ < π.symm 0 → π.symm 0 < i₂ → π i₀ < π i₂ := by
      intro i₀ i₂ hi0 hi2; by_contra hnot
      have hlt : π i₂ < π i₀ := lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦
        _root_.ne_of_lt (hi0.trans hi2) (π.injective heq).symm
      let r := π.symm 0
      have hr_zero : ω r.castSucc = 0 := by
        have hs := Equiv.Perm.succAbove_deletePos ω (Fin.last (m + 2)) r
        rw [hwl, Fin.succAbove_last] at hs
        change val1.succAbove (π (π.symm 0)) = ω r.castSucc at hs
        rw [Equiv.apply_symm_apply] at hs
        exact hs.symm.trans (Fin.ext (by rw [val_succAbove]; simp [val1]))
      have hi0_gt : 0 < (ω i₀.castSucc).val := Nat.pos_of_ne_zero fun hz ↦
        _root_.ne_of_lt hi0 (Fin.castSucc_inj.mp (ω.injective ((Fin.ext hz).trans hr_zero.symm)))
      have h20 : ω i₂.castSucc < ω i₀.castSucc := by
        rwa [← Fin.succAbove_last, ← Equiv.Perm.deletePos_lt_iff ω (Fin.last (m + 2)) i₂ i₀]
      rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3124_iff] at hav
      exact hav ⟨i₀.castSucc, r.castSucc, i₂.castSucc, Fin.last (m + 2),
        Fin.castSucc_lt_castSucc_iff.mpr hi0, Fin.castSucc_lt_castSucc_iff.mpr hi2,
        Fin.castSucc_lt_last i₂, h20, Fin.lt_def.mpr (by rw [hr_zero]; exact hi0_gt),
        Fin.lt_def.mpr (by change (ω r.castSucc).val < _; rw [hr_zero, hl_eq]; simp)⟩
    exact ⟨hwl, mem_sep3124Finset.mpr ⟨hav.deletePos _, hπ0, hsep⟩⟩
  · rcases mem_sep3124Finset.mp hπ with ⟨hav, hπ0, hsep⟩
    let ω := Equiv.Perm.insertPosVal (Fin.last (m + 2)) val1 π
    have hωl : (ω (Fin.last (m + 2))).val = 1 :=
      congrArg Fin.val (Equiv.Perm.insertPosVal_self _ _ _)
    have hω0 : 1 < (ω 0).val := by
      have hs := congrArg Fin.val (Equiv.Perm.insertPosVal_succAbove (Fin.last (m + 2)) val1 π 0)
      rw [Fin.succAbove_last, val_succAbove] at hs; change (ω 0).val = _ at hs
      have hne0 : (π 0).val ≠ 0 := fun hz ↦ hπ0 (Fin.ext hz)
      simp only [val1] at hs; split_ifs at hs <;> omega
    refine mem_b3124FinsetTwo.mpr ⟨?_, hω0, hωl⟩
    rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3124_iff]
    rintro ⟨j₀, j₁, j₂, j₃, h01, h12, h23, hc1, hc2, hc3⟩
    have hdel : (ω.deletePos (Fin.last (m + 2))).AvoidsPosetPattern (nPattern nWord3124) := by
      simpa [ω] using hav
    by_cases hj3 : j₃ = Fin.last (m + 2)
    · subst hj3
      have hj1_zero : (ω j₁).val = 0 := by
        have hlt : (ω j₁).val < (ω (Fin.last (m + 2))).val := hc3
        rw [hωl] at hlt; exact Nat.lt_one_iff.mp hlt
      have hj2_lt : j₂.val < m + 2 := Fin.lt_def.mp h23
      let i₀ : Fin (m + 2) :=
        ⟨j₀.val, (Fin.lt_def.mp h01).trans ((Fin.lt_def.mp h12).trans hj2_lt)⟩
      let i₁ : Fin (m + 2) := ⟨j₁.val, (Fin.lt_def.mp h12).trans hj2_lt⟩
      let i₂ : Fin (m + 2) := ⟨j₂.val, hj2_lt⟩
      have hval_eq : ∀ i : Fin (m + 2), ω i.castSucc = val1.succAbove (π i) := fun i ↦ by
        have hs := Equiv.Perm.insertPosVal_succAbove (Fin.last (m + 2)) val1 π i
        rwa [Fin.succAbove_last] at hs
      have hi1_v : (val1.succAbove (π i₁)).val = 0 := by
        rw [← congrArg Fin.val (hval_eq i₁)]; exact hj1_zero
      rw [val_succAbove] at hi1_v
      have hi1_zero : π i₁ = 0 :=
        Fin.ext (by simp only [val1] at hi1_v; split_ifs at hi1_v; simp_all)
      have hi1_symm : i₁ = π.symm 0 := (π.symm_apply_eq.mpr hi1_zero.symm).symm
      exact lt_asymm hc1 (by
        change ω i₀.castSucc < ω i₂.castSucc; rw [hval_eq i₀, hval_eq i₂]
        exact (Fin.strictMono_succAbove val1).lt_iff_lt.mpr
          (hsep i₀ i₂ (hi1_symm ▸ h01) (hi1_symm ▸ h12)))
    · exact not_four_ne_last_3124 hdel h01 h12 h23 hj3 hc1 hc2 hc3

private lemma sep3124_prefix_strictMono {m : ℕ} {π : Equiv.Perm (Fin (m + 2))}
    (hπ : π ∈ sep3124Finset m) {r : Fin (m + 2)} (hr : π.symm 0 = r) (hrm : r.val ≤ m)
    {i₀ j₀ : Fin (m + 2)} (hij : i₀ < j₀) (hj : j₀ < r) : π i₀ < π j₀ := by
  rcases mem_sep3124Finset.mp hπ with ⟨hav, _, hsep⟩
  by_contra hnot
  have hlt : π j₀ < π i₀ := lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦
    _root_.ne_of_lt hij (π.injective heq).symm
  have hr0 : π r = 0 := hr ▸ π.apply_symm_apply 0
  have hi0_gt : 0 < (π i₀).val := Nat.pos_of_ne_zero fun hz ↦
    _root_.ne_of_lt (hij.trans hj) (π.injective (Fin.ext (hz.trans (congrArg Fin.val hr0).symm)))
  have hrl : r < Fin.last (m + 1) := Fin.lt_def.mpr (by change r.val < m + 1; omega)
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3124_iff] at hav
  exact hav ⟨i₀, j₀, r, Fin.last (m + 1), hij, hj, hrl,
    Fin.lt_def.mpr (by rw [hr0]; exact hi0_gt), hlt,
    hsep j₀ (Fin.last (m + 1)) (hr ▸ hj) (hr ▸ hrl)⟩

private lemma sep3124_suffix_gt {m : ℕ} {π : Equiv.Perm (Fin (m + 2))}
    (hπ : π ∈ sep3124Finset m) {r : Fin (m + 2)} (hr : π.symm 0 = r)
    {i₂ : Fin (m + 2)} (hi2 : r < i₂) : r.val < (π i₂).val := by
  rcases mem_sep3124Finset.mp hπ with ⟨_, _, hsep⟩
  by_contra hnot
  have hr0 : π r = 0 := hr ▸ π.apply_symm_apply 0
  let f : Fin r.val → ℕ := fun x ↦ (π ⟨x.val, lt_trans x.isLt r.isLt⟩).val
  have hinj : Function.Injective f := fun x y hxy ↦
    Fin.ext (@congrArg (Fin (m + 2)) ℕ _ _ Fin.val (π.injective (Fin.ext hxy)))
  have hsub : (Finset.univ : Finset (Fin r.val)).image f ⊆ Finset.Ico 1 (π i₂).val := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
    have hx_pos : 0 < (π ⟨x.val, lt_trans x.isLt r.isLt⟩).val := Nat.pos_of_ne_zero fun hz ↦
      _root_.ne_of_lt (Fin.lt_def.mpr x.isLt :
          (⟨x.val, lt_trans x.isLt r.isLt⟩ : Fin (m + 2)) < r)
        (π.injective (Fin.ext (hz.trans (congrArg Fin.val hr0).symm)))
    exact Finset.mem_Ico.mpr ⟨hx_pos, hsep _ i₂ (hr ▸ x.isLt) (hr ▸ hi2)⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    Nat.card_Ico] at hcard
  have hle : (π i₂).val ≤ r.val := not_lt.mp hnot
  have hi2_pos : 1 ≤ (π i₂).val := Nat.pos_of_ne_zero fun hz ↦
    _root_.ne_of_gt hi2 (π.injective (Fin.ext (hz.trans (congrArg Fin.val hr0).symm)))
  omega

private lemma sep3124_prefix_le {m : ℕ} {π : Equiv.Perm (Fin (m + 2))}
    (hπ : π ∈ sep3124Finset m) {r : Fin (m + 2)} (hr : π.symm 0 = r)
    {i₀ : Fin (m + 2)} (hi0 : i₀ < r) : (π i₀).val ≤ r.val := by
  by_contra hnot
  have hgt : r.val < (π i₀).val := not_le.mp hnot
  let g : Fin r.val → ℕ := fun u ↦ (π.symm ⟨u.val + 1, by have := r.isLt; omega⟩).val
  have hginj : Function.Injective g := fun u v huv ↦ Fin.ext (by
    have hv : u.val + 1 = v.val + 1 := by
      simpa using congrArg Fin.val (π.symm.injective (Fin.ext huv))
    omega)
  have hsub : (Finset.univ : Finset (Fin r.val)).image g ⊆ (Finset.range r.val).erase i₀.val := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    let p := π.symm ⟨u.val + 1, by have := r.isLt; omega⟩
    have hp_val : (π p).val = u.val + 1 := congrArg Fin.val (π.apply_symm_apply _)
    have hp_ne_r : p ≠ r := fun heq ↦ by
      have h0 : π r = 0 := hr ▸ π.apply_symm_apply 0; rw [heq, h0] at hp_val; simp at hp_val
    have hp_not_gt : ¬ r < p := fun hlt ↦ by
      have := sep3124_suffix_gt hπ hr hlt; have := u.isLt; omega
    have hp_lt : p.val < r.val :=
      lt_of_le_of_ne (not_lt.mp hp_not_gt) fun hv ↦ hp_ne_r (Fin.ext hv)
    have hp_ne_i0 : p.val ≠ i₀.val := fun heq ↦ by
      rw [Fin.ext heq] at hp_val; have := u.isLt; omega
    exact Finset.mem_erase.mpr ⟨hp_ne_i0, Finset.mem_range.mpr hp_lt⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_range.mpr hi0), Finset.card_range] at hcard
  have : i₀.val < r.val := hi0; omega

private lemma strictMono_nat_range_add_le {f : ℕ → ℕ} {n : ℕ}
    (hf : ∀ x, x + 1 < n → f x < f (x + 1)) : ∀ a b, a ≤ b → b < n → f a + (b - a) ≤ f b
  | _, 0, hab, _ => by rcases Nat.le_zero.mp hab with rfl; simp
  | a, b + 1, hab, hbn => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have := hf b hbn; have := strictMono_nat_range_add_le hf a b (by omega) (by omega); omega

private lemma sep3124_prefix_eq {m : ℕ} {π : Equiv.Perm (Fin (m + 2))}
    (hπ : π ∈ sep3124Finset m) {r : Fin (m + 2)} (hr : π.symm 0 = r) (hrm : r.val ≤ m)
    {i₀ : Fin (m + 2)} (hi0 : i₀ < r) : (π i₀).val = i₀.val + 1 := by
  let f : ℕ → ℕ := fun x ↦ if hx : x < m + 2 then (π ⟨x, hx⟩).val else 0
  have hf : ∀ x, x + 1 < r.val → f x < f (x + 1) := fun x hx ↦ by
    have hrx : x + 1 < m + 2 := lt_trans hx r.isLt
    simp only [f, show x < m + 2 by omega, hrx, ↓reduceDIte]
    exact sep3124_prefix_strictMono hπ hr hrm (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr hx)
  have hr0 : π r = 0 := hr ▸ π.apply_symm_apply 0
  have h0_pos : 1 ≤ f 0 := by
    simp only [f, show 0 < m + 2 by omega, ↓reduceDIte]
    exact Nat.pos_of_ne_zero fun hz ↦ _root_.ne_of_lt (lt_of_le_of_lt (Fin.zero_le i₀) hi0)
      (π.injective (Fin.ext (hz.trans (congrArg Fin.val hr0).symm)))
  have hlow := strictMono_nat_range_add_le hf 0 i₀.val (Nat.zero_le _) hi0
  have hhi := strictMono_nat_range_add_le hf i₀.val (r.val - 1) (by omega) (by omega)
  have hlast_le : f (r.val - 1) ≤ r.val := by
    simp only [f, show r.val - 1 < m + 2 by have := r.isLt; omega, ↓reduceDIte]
    exact sep3124_prefix_le hπ hr (Fin.lt_def.mpr (by change r.val - 1 < r.val; omega))
  have hi0_val : f i₀.val = (π i₀).val := by simp only [f, i₀.isLt, ↓reduceDIte]
  omega

private def glueSuffixPerm {m : ℕ} (r : Fin (m + 2)) (hr1 : 1 ≤ r.val) (hrm : r.val ≤ m)
    (τ : Equiv.Perm (Fin (m + 1 - r.val))) : Equiv.Perm (Fin (m + 2)) where
  toFun i :=
    if hlt : i.val < r.val then ⟨i.val + 1, by omega⟩
    else if heq : i.val = r.val then 0
    else ⟨r.val + 1 + (τ ⟨i.val - (r.val + 1), by omega⟩).val, by omega⟩
  invFun v :=
    if hz : v.val = 0 then r
    else if hle : v.val ≤ r.val then ⟨v.val - 1, by omega⟩
    else ⟨r.val + 1 + (τ.symm ⟨v.val - (r.val + 1), by omega⟩).val, by omega⟩
  left_inv i := by
    dsimp only
    by_cases hlt : i.val < r.val
    · simp only [hlt, ↓reduceDIte, show i.val + 1 ≠ 0 by omega, show i.val + 1 ≤ r.val by omega]
      exact Fin.ext (by simp)
    · by_cases heq : i.val = r.val
      · simp only [heq, Nat.lt_irrefl, ↓reduceDIte, Fin.val_zero]; exact Fin.ext heq.symm
      · simp only [hlt, heq, ↓reduceDIte,
          show r.val + 1 + (τ ⟨i.val - (r.val + 1), by omega⟩).val ≠ 0 by omega,
          show ¬ r.val + 1 + (τ ⟨i.val - (r.val + 1), by omega⟩).val ≤ r.val by omega]
        refine Fin.ext ?_; dsimp only
        rw [(Fin.ext (by simp) :
          (⟨r.val + 1 + (τ ⟨i.val - (r.val + 1), by omega⟩).val - (r.val + 1),
            by omega⟩ : Fin (m + 1 - r.val)) = τ ⟨i.val - (r.val + 1), by omega⟩),
          Equiv.symm_apply_apply]; simp only; omega
  right_inv v := by
    dsimp only
    by_cases hz : v.val = 0
    · simp only [hz, ↓reduceDIte, Nat.lt_irrefl]; exact Fin.ext hz.symm
    · by_cases hle : v.val ≤ r.val
      · simp only [hz, hle, ↓reduceDIte, show v.val - 1 < r.val by omega]
        exact Fin.ext (by simp; omega)
      · simp only [hz, hle, ↓reduceDIte,
          show ¬ r.val + 1 + (τ.symm ⟨v.val - (r.val + 1), by omega⟩).val < r.val by omega,
          show r.val + 1 + (τ.symm ⟨v.val - (r.val + 1), by omega⟩).val ≠ r.val by omega]
        refine Fin.ext ?_; dsimp only
        rw [(Fin.ext (by simp) :
          (⟨r.val + 1 + (τ.symm ⟨v.val - (r.val + 1), by omega⟩).val - (r.val + 1),
            by omega⟩ : Fin (m + 1 - r.val)) = τ.symm ⟨v.val - (r.val + 1), by omega⟩),
          Equiv.apply_symm_apply]; simp only; omega

private lemma glueSuffixPerm_lt {m : ℕ} (r : Fin (m + 2)) (hr1 : 1 ≤ r.val) (hrm : r.val ≤ m)
    (τ : Equiv.Perm (Fin (m + 1 - r.val))) {i : Fin (m + 2)} (hi : i.val < r.val) :
    (glueSuffixPerm r hr1 hrm τ i).val = i.val + 1 := by
  change (if _ : i.val < r.val then (⟨i.val + 1, by omega⟩ : Fin (m + 2))
    else if _ : i.val = r.val then 0
    else ⟨r.val + 1 + (τ ⟨i.val - (r.val + 1), by omega⟩).val, by omega⟩).val = i.val + 1
  split_ifs; rfl

private lemma glueSuffixPerm_eq {m : ℕ} (r : Fin (m + 2)) (hr1 : 1 ≤ r.val) (hrm : r.val ≤ m)
    (τ : Equiv.Perm (Fin (m + 1 - r.val))) : glueSuffixPerm r hr1 hrm τ r = 0 := by
  change (if _ : r.val < r.val then (⟨r.val + 1, by omega⟩ : Fin (m + 2))
    else if _ : r.val = r.val then 0
    else ⟨r.val + 1 + (τ ⟨r.val - (r.val + 1), by omega⟩).val, by omega⟩) = 0
  split_ifs with h1 h2 <;> [exact absurd h1 (Nat.lt_irrefl _); rfl; exact absurd rfl h2]

private lemma glueSuffixPerm_gt {m : ℕ} (r : Fin (m + 2)) (hr1 : 1 ≤ r.val) (hrm : r.val ≤ m)
    (τ : Equiv.Perm (Fin (m + 1 - r.val))) {i : Fin (m + 2)} (hi : r.val < i.val) :
    (glueSuffixPerm r hr1 hrm τ i).val = r.val + 1 + (τ ⟨i.val - (r.val + 1), by omega⟩).val := by
  change (if _ : i.val < r.val then (⟨i.val + 1, by omega⟩ : Fin (m + 2))
    else if _ : i.val = r.val then 0
    else ⟨r.val + 1 + (τ ⟨i.val - (r.val + 1), by omega⟩).val, by omega⟩).val =
      r.val + 1 + (τ ⟨i.val - (r.val + 1), by omega⟩).val
  split_ifs <;> first | omega | rfl

private lemma blockStandardize_glueSuffixPerm {m : ℕ} (r : Fin (m + 2)) (hr1 : 1 ≤ r.val)
    (hrm : r.val ≤ m) (τ : Equiv.Perm (Fin (m + 1 - r.val))) :
    (glueSuffixPerm r hr1 hrm τ).blockStandardize (r.val + 1) (m + 1 - r.val) (by omega) = τ := by
  refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun i j ↦ ?_
  rw [Equiv.Perm.blockStandardize_lt_iff]
  change (glueSuffixPerm r hr1 hrm τ ⟨r.val + 1 + i.val, by omega⟩).val <
      (glueSuffixPerm r hr1 hrm τ ⟨r.val + 1 + j.val, by omega⟩).val ↔ τ i < τ j
  rw [glueSuffixPerm_gt r hr1 hrm τ (by dsimp only; omega),
    glueSuffixPerm_gt r hr1 hrm τ (by dsimp only; omega),
    (Fin.ext (by simp) : (⟨r.val + 1 + i.val - (r.val + 1), by omega⟩ : Fin (m + 1 - r.val)) = i),
    (Fin.ext (by simp) : (⟨r.val + 1 + j.val - (r.val + 1), by omega⟩ : Fin (m + 1 - r.val)) = j)]
  exact Nat.add_lt_add_iff_left

private lemma eq_glueSuffixPerm_of_mem_sep3124 {m : ℕ} {π : Equiv.Perm (Fin (m + 2))}
    (hπ : π ∈ sep3124Finset m) {r : Fin (m + 2)} (hr : π.symm 0 = r)
    (hr1 : 1 ≤ r.val) (hrm : r.val ≤ m) :
    π = glueSuffixPerm r hr1 hrm (π.blockStandardize (r.val + 1) (m + 1 - r.val) (by omega)) := by
  let τ := π.blockStandardize (r.val + 1) (m + 1 - r.val) (by omega)
  let π' := glueSuffixPerm r hr1 hrm τ
  refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun i j ↦ ?_
  have hr0 : π r = 0 := hr ▸ π.apply_symm_apply 0
  have hpi_le : ∀ x : Fin (m + 2), x ≤ r → π x = π' x := fun x hx ↦ by
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact Fin.ext ((sep3124_prefix_eq hπ hr hrm hlt).trans
        (glueSuffixPerm_lt r hr1 hrm τ hlt).symm)
    · rw [heq, hr0, glueSuffixPerm_eq r hr1 hrm τ]
  have hle_val : ∀ x : Fin (m + 2), x ≤ r → (π x).val ≤ r.val ∧ (π' x).val ≤ r.val :=
    fun x hx ↦ by
      rcases lt_or_eq_of_le hx with h | h
      · exact ⟨sep3124_prefix_le hπ hr h, by rw [glueSuffixPerm_lt r hr1 hrm τ h]; exact h⟩
      · exact ⟨by rw [h, hr0]; simp, by rw [h, glueSuffixPerm_eq r hr1 hrm τ]; simp⟩
  have hpi_gt : ∀ x : Fin (m + 2), r < x → r.val < (π x).val ∧ r.val < (π' x).val := fun x hx ↦
    ⟨sep3124_suffix_gt hπ hr hx, by rw [glueSuffixPerm_gt r hr1 hrm τ hx]; omega⟩
  by_cases hi : i ≤ r <;> by_cases hj : j ≤ r
  · rw [hpi_le i hi, hpi_le j hj]
  · have := hle_val i hi; have := hpi_gt j (not_le.mp hj)
    exact iff_of_true (Fin.lt_def.mpr (show (π i).val < (π j).val by omega))
      (Fin.lt_def.mpr (show (π' i).val < (π' j).val by omega))
  · have := hle_val j hj; have := hpi_gt i (not_le.mp hi)
    exact iff_of_false (not_lt.mpr (Fin.le_def.mpr (show (π j).val ≤ (π i).val by omega)))
      (not_lt.mpr (Fin.le_def.mpr (show (π' j).val ≤ (π' i).val by omega)))
  · have hi' : r < i := not_le.mp hi; have hj' : r < j := not_le.mp hj
    let i₀ : Fin (m + 1 - r.val) := ⟨i.val - (r.val + 1), by omega⟩
    let j₀ : Fin (m + 1 - r.val) := ⟨j.val - (r.val + 1), by omega⟩
    have h1 := Equiv.Perm.blockStandardize_lt_iff π (r.val + 1) (m + 1 - r.val) (by omega) i₀ j₀
    have h2 := Equiv.Perm.blockStandardize_lt_iff π' (r.val + 1) (m + 1 - r.val) (by omega) i₀ j₀
    rw [(Fin.ext (by simp [i₀]; omega) : (⟨r.val + 1 + i₀.val, by omega⟩ : Fin (m + 2)) = i),
      (Fin.ext (by simp [j₀]; omega) :
        (⟨r.val + 1 + j₀.val, by omega⟩ : Fin (m + 2)) = j)] at h1 h2
    rw [blockStandardize_glueSuffixPerm] at h2; exact h1.symm.trans h2

private lemma glueSuffixPerm_mem_sep3124 {m : ℕ} (r : Fin (m + 2)) (hr1 : 1 ≤ r.val)
    (hrm : r.val ≤ m) {τ : Equiv.Perm (Fin (m + 1 - r.val))}
    (hτ : τ.AvoidsPosetPattern (nPattern nWord3124)) :
    glueSuffixPerm r hr1 hrm τ ∈ sep3124Finset m ∧
      (glueSuffixPerm r hr1 hrm τ).symm 0 = r := by
  let π := glueSuffixPerm r hr1 hrm τ
  have hr0 : π r = 0 := glueSuffixPerm_eq r hr1 hrm τ
  have hsymm : π.symm 0 = r := π.symm_apply_eq.mpr hr0.symm
  refine ⟨mem_sep3124Finset.mpr ⟨?_, ?_, ?_⟩, hsymm⟩
  · rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3124_iff]
    rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
    by_cases hi0 : i₀.val < r.val
    · have := glueSuffixPerm_lt r hr1 hrm τ hi0
      by_cases hi1 : i₁.val < r.val
      · have := glueSuffixPerm_lt r hr1 hrm τ hi1; have : i₀.val < i₁.val := h01
        change (glueSuffixPerm r hr1 hrm τ i₁).val < (glueSuffixPerm r hr1 hrm τ i₀).val at hc2
        omega
      · have := glueSuffixPerm_gt r hr1 hrm τ (lt_of_le_of_lt (not_lt.mp hi1) h12)
        change (glueSuffixPerm r hr1 hrm τ i₂).val < (glueSuffixPerm r hr1 hrm τ i₀).val at hc1
        omega
    · by_cases heq0 : i₀.val = r.val
      · rw [Fin.ext heq0] at hc2; change glueSuffixPerm r hr1 hrm τ i₁ < π r at hc2
        rw [hr0] at hc2; exact Fin.not_lt_zero _ hc2
      · have hi0_gt : r.val < i₀.val := lt_of_le_of_ne (not_lt.mp hi0) (Ne.symm heq0)
        have hi1_gt := lt_trans hi0_gt h01; have hi2_gt := lt_trans hi1_gt h12
        have hi3_gt := lt_trans hi2_gt h23
        have hsub : ∀ {a b : Fin (m + 2)}, r.val < a.val → a < b →
            (⟨a.val - (r.val + 1), by omega⟩ : Fin (m + 1 - r.val)) <
              ⟨b.val - (r.val + 1), by omega⟩ := fun {a b} _ hab ↦
          Fin.lt_def.mpr (by have : a.val < b.val := hab; dsimp only; omega)
        have hval : ∀ {a b : Fin (m + 2)}, r.val < a.val → r.val < b.val → π a < π b →
            τ ⟨a.val - (r.val + 1), by omega⟩ < τ ⟨b.val - (r.val + 1), by omega⟩ :=
          fun ha hb hab ↦ Fin.lt_def.mpr (by
            have hva := glueSuffixPerm_gt r hr1 hrm τ ha
            have hvb := glueSuffixPerm_gt r hr1 hrm τ hb
            dsimp only [π] at hab; rw [Fin.lt_def, hva, hvb] at hab; omega)
        rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord3124_iff] at hτ
        exact hτ ⟨_, _, _, _, hsub hi0_gt h01, hsub hi1_gt h12, hsub hi2_gt h23,
          hval hi2_gt hi0_gt hc1, hval hi1_gt hi0_gt hc2, hval hi1_gt hi3_gt hc3⟩
  · intro hz; have hval := congrArg Fin.val (π.injective (hz.trans hr0.symm))
    simp only [Fin.val_zero] at hval; omega
  · intro i₀ i₂ hi0 hi2; rw [hsymm] at hi0 hi2
    have := glueSuffixPerm_lt r hr1 hrm τ hi0; have := glueSuffixPerm_gt r hr1 hrm τ hi2
    change (glueSuffixPerm r hr1 hrm τ i₀).val < (glueSuffixPerm r hr1 hrm τ i₂).val
    have : i₀.val < r.val := hi0; omega

private lemma card_sep3124Finset_fiber_last (m : ℕ) :
    ((sep3124Finset m).filter fun π ↦ (π.symm 0).val = m + 1).card =
      (nPattern nWord3124).avoidCount (m + 1) := by
  classical
  have heq : (sep3124Finset m).filter (fun π ↦ (π.symm 0).val = m + 1) =
      ((nPattern nWord3124).avoidFinset (m + 2)).filter fun π ↦ π (Fin.last (m + 1)) = 0 := by
    ext π; rw [Finset.mem_filter, Finset.mem_filter, mem_sep3124Finset, mem_avoidFinset]
    constructor
    · rintro ⟨⟨hav, _, _⟩, hval⟩
      exact ⟨hav, (π.symm_apply_eq.mp (Fin.ext hval : π.symm 0 = Fin.last (m + 1))).symm⟩
    · rintro ⟨hav, hlast⟩
      have hsymm : π.symm 0 = Fin.last (m + 1) := π.symm_apply_eq.mpr hlast.symm
      refine ⟨⟨hav, fun h0 ↦ ?_, fun _ i₂ _ hi2 ↦ ?_⟩, congrArg Fin.val hsymm⟩
      · have := congrArg Fin.val (π.injective (h0.trans hlast.symm)); simp at this
      · rw [hsymm] at hi2; exact absurd hi2 (not_lt.mpr (Fin.le_last i₂))
  rw [heq]; exact card_avoidFinset_nWord3124_last_eq_zero (m + 1)

private lemma card_sep3124Finset_fiber_lt {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ((sep3124Finset m).filter fun π ↦ (π.symm 0).val = k).card =
      (nPattern nWord3124).avoidCount (m + 1 - k) := by
  classical
  rw [avoidCount_def]
  let r : Fin (m + 2) := ⟨k, by omega⟩
  refine Finset.card_bij
    (fun π _ ↦ π.blockStandardize (r.val + 1) (m + 1 - r.val) (by omega))
    (fun π hπ ↦ mem_avoidFinset.mpr
      ((mem_sep3124Finset.mp (Finset.mem_filter.mp hπ).1).1.blockStandardize _))
    (fun π₁ h₁ π₂ h₂ heq ↦ by
      rw [Finset.mem_filter] at h₁ h₂
      rw [eq_glueSuffixPerm_of_mem_sep3124 h₁.1 (Fin.ext h₁.2 : π₁.symm 0 = r) hk1 hkm,
        eq_glueSuffixPerm_of_mem_sep3124 h₂.1 (Fin.ext h₂.2 : π₂.symm 0 = r) hk1 hkm, heq])
    (fun τ hτ ↦ by
      rcases glueSuffixPerm_mem_sep3124 r hk1 hkm (mem_avoidFinset.mp hτ) with ⟨hmem, hsymm⟩
      exact ⟨glueSuffixPerm r hk1 hkm τ, Finset.mem_filter.mpr ⟨hmem, congrArg Fin.val hsymm⟩,
        blockStandardize_glueSuffixPerm r hk1 hkm τ⟩)

private lemma b3124CountTwo_succ_eq_sum (m : ℕ) :
    b3124CountTwo (m + 1) = ∑ k ∈ Finset.Icc 1 (m + 1), (nPattern nWord3124).avoidCount k := by
  classical
  rw [b3124CountTwo_succ_eq_card_sep]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin (m + 2)) ↦
      (π.symm 0).val) (s := sep3124Finset m) (t := Finset.Icc 1 (m + 1)) fun π hπ ↦ by
    have := (π.symm 0).isLt; dsimp only
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun hz ↦
      (mem_sep3124Finset.mp hπ).2.1 (π.symm_apply_eq.mp (Fin.ext hz)).symm, by omega⟩
  rw [hfib, Finset.sum_Icc_succ_top (Nat.succ_pos m), card_sep3124Finset_fiber_last m]
  have hsum :
      (∑ k ∈ Finset.Icc 1 m, ((sep3124Finset m).filter fun π ↦ (π.symm 0).val = k).card) =
        ∑ k ∈ Finset.Icc 1 m, (nPattern nWord3124).avoidCount k :=
    Finset.sum_bij (fun k _ ↦ m + 1 - k)
      (fun _ hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun _ hk₁ _ hk₂ _ ↦ by
        have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
      (fun j hj ↦ ⟨m + 1 - j, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun _ hk ↦ card_sep3124Finset_fiber_lt (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
  rw [hsum, ← Finset.sum_Icc_succ_top (Nat.succ_pos m)]

private lemma b3124CountTwo_succ_sub (k : ℕ) :
    b3124CountTwo (k + 1) = b3124CountTwo k + (nPattern nWord3124).avoidCount (k + 1) := by
  cases k with
  | zero => rw [b3124CountTwo_zero, zero_add, b3124CountTwo_succ_eq_sum 0]; simp
  | succ m =>
    rw [b3124CountTwo_succ_eq_sum (m + 1), b3124CountTwo_succ_eq_sum m,
      Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1))]

/-- Three-term linear avoidance recurrence `a(n) = 4 a(n - 1) - 3 a(n - 2) + a(n - 3)` (`n ≥ 3`)
for the N-pattern `nPattern nWord3124` (Theorem 3.2, ). -/
theorem avoidCount_nWord3124_rec {n : ℕ} (hn : 3 ≤ n) :
    ((nPattern nWord3124).avoidCount n : ℤ) =
      4 * ((nPattern nWord3124).avoidCount (n - 1) : ℤ) -
        3 * ((nPattern nWord3124).avoidCount (n - 2) : ℤ) +
        ((nPattern nWord3124).avoidCount (n - 3) : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 k, show k + 3 - 1 = k + 2 by omega,
    show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega]
  have hb := congrArg (Nat.cast : ℕ → ℤ) (b3124CountTwo_succ_sub k)
  push_cast at hb
  linarith [avoidCount_nWord3124_eq_three_sub_add_b k,
    avoidCount_nWord3124_eq_three_sub_add_b (k + 1)]

/-- Genuine-carrier `n = 2` counterexample to the stated lower bound `n ≥ 2` in Theorem 3.2:
under the standard generating-function convention `a(k) = 0` for `k < 0`,
`4 * a(1) - 3 * a(0) + a(-1) = 1 ≠ 2 = a(2)`. -/
theorem avoidCount_nWord3124_erratum_two :
    let aInt : ℤ → ℤ := fun k ↦
      if k < 0 then 0 else ((nPattern nWord3124).avoidCount k.toNat : ℤ)
    4 * aInt 1 - 3 * aInt 0 + aInt (-1) = 1 ∧ aInt 2 = 2 := by
  intro aInt
  simp [aInt]

/-- Closed-form binomial sum `a(n) = ∑_{i=0}^{n-1} C(n + 2i - 1, 3i)` (`n ≥ 1`) for
`nPattern nWord3124`. -/
theorem avoidCount_nWord3124 {n : ℕ} (hn : 1 ≤ n) :
    (nPattern nWord3124).avoidCount n =
      ∑ i ∈ Finset.range n, (n + 2 * i - 1).choose (3 * i) :=
  avoidCount_classTwo (avoidCount_nPattern_one nWord3124) (avoidCount_nPattern_two nWord3124)
    (fun _ hk ↦ avoidCount_nWord3124_rec hk) hn

/-- Initial avoidance counts `1, 1, 2, 6, 19, 60` for `nPattern nWord3124`. -/
theorem avoidCount_nWord3124_init :
    (nPattern nWord3124).avoidCount 0 = 1 ∧ (nPattern nWord3124).avoidCount 1 = 1 ∧
      (nPattern nWord3124).avoidCount 2 = 2 ∧ (nPattern nWord3124).avoidCount 3 = 6 ∧
      (nPattern nWord3124).avoidCount 4 = 19 ∧ (nPattern nWord3124).avoidCount 5 = 60 :=
  avoidCount_classTwo_init (avoidCount_nPattern_one nWord3124) (avoidCount_nPattern_two nWord3124)
    (fun _ hk ↦ avoidCount_nWord3124_rec hk)

/-- Polynomial ordinary generating function identity
`(1 - 4 X + 3 X^2 - X^3) A(X) = 1 - 3 X + X^2` for `nPattern nWord3124`. -/
theorem mul_avoidOgf_nWord3124 :
    (1 - 4 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) *
        (nPattern nWord3124).avoidOgf =
      1 - 3 * PowerSeries.X + PowerSeries.X ^ 2 :=
  mul_avoidOgf_classTwo (avoidCount_nPattern_one nWord3124) (avoidCount_nPattern_two nWord3124)
    (fun _ hk ↦ avoidCount_nWord3124_rec hk)

/-- Rational ordinary generating function
`A(X) = (1 - 3 X + X^2) * (1 - 4 X + 3 X^2 - X^3)⁻¹` for `nPattern nWord3124`. -/
theorem avoidOgf_nWord3124 :
    (nPattern nWord3124).avoidOgf =
      (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) *
        (1 - 4 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3)⁻¹ :=
  avoidOgf_classTwo (avoidCount_nPattern_one nWord3124) (avoidCount_nPattern_two nWord3124)
    (fun _ hk ↦ avoidCount_nWord3124_rec hk)

/-- Every N-word in the dihedral orbit `{3124, 2431, 1342, 4213}` of `nWord3124` defines an
N-pattern Wilf-equivalent to `nPattern nWord3124`. -/
theorem isWilfEquivalent_of_mem_nWordOrbit_nWord3124 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord3124, nWord2431, nWord1342, nWord4213} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).IsWilfEquivalent (nPattern nWord3124) := by
  rw [← nWordOrbit_tableOne_rows.2.2.2.2.2.1] at hw
  exact isWilfEquivalent_of_mem_nWordOrbit hw

/-- Closed-form binomial sum `∑_{i=0}^{n-1} C(n + 2i - 1, 3i)` (`n ≥ 1`) for every N-word in
`{3124, 2431, 1342, 4213}`. -/
theorem avoidCount_of_mem_nWordOrbit_nWord3124 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord3124, nWord2431, nWord1342, nWord4213} : Finset (Equiv.Perm (Fin 4))))
    {n : ℕ} (hn : 1 ≤ n) :
    (nPattern w).avoidCount n =
      ∑ i ∈ Finset.range n, (n + 2 * i - 1).choose (3 * i) := by
  rw [(isWilfEquivalent_def _ _).mp (isWilfEquivalent_of_mem_nWordOrbit_nWord3124 hw) n,
    avoidCount_nWord3124 hn]

/-- Rational ordinary generating function `(1 - 3 X + X^2) * (1 - 4 X + 3 X^2 - X^3)⁻¹` for
every N-word in `{3124, 2431, 1342, 4213}`. -/
theorem avoidOgf_of_mem_nWordOrbit_nWord3124 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord3124, nWord2431, nWord1342, nWord4213} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).avoidOgf =
      (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) *
        (1 - 4 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3)⁻¹ := by
  rw [(isWilfEquivalent_iff_avoidOgf_eq _ _).mp
    (isWilfEquivalent_of_mem_nWordOrbit_nWord3124 hw), avoidOgf_nWord3124]

end Pattern3124

end Papers.arxiv_2204_08936
