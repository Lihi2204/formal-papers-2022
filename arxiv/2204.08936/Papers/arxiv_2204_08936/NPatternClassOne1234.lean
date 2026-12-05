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
# Wilf-Equivalence Class 1 of N-Patterns: `1234`

Bijective enumeration, linear recurrence, closed-form formula, ordinary generating function, and
dihedral symmetry-orbit corollaries for the N-pattern `nPattern nWord1234` (`{1234, 4321}`) from
Section 3 (Theorem 3.4, , lines 891–929; Table 1 Row 3) of Sergey
Kitaev and Artem Pyatkin, *On permutations avoiding partially ordered patterns defined by bipartite
graphs* (`arXiv:2204.08936`, `main.tex`), formalized under standard
Lean axioms.

## Main declarations

- `avoidCount_nWord1234_rec`, `avoidCount_nWord1234`, `avoidCount_nWord1234_rat`,
  `mul_avoidOgf_nWord1234`, `avoidOgf_nWord1234`: avoidance recurrence
  $a(n) = 4a(n - 1) - 3a(n - 2) + 1$ ($n \ge 2$), closed form $(3^n - 2n + 3)/4$, and rational
  ordinary generating function for `1234`.
- `isWilfEquivalent_nWord1234_nWord2134`: Wilf-equivalence of `nPattern nWord1234` and
  `nPattern nWord2134`.
- `isWilfEquivalent_of_mem_nWordOrbit_nWord1234`, `avoidCount_of_mem_nWordOrbit_nWord1234`,
  `avoidOgf_of_mem_nWordOrbit_nWord1234`: orbit corollaries for `{1234, 4321}`.

## Source correspondence

Corresponds to Section 3 Theorem 3.4 (, lines 891–929) and Table 1
Row 3 of `main.tex` (`arXiv:2204.08936`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section Pattern1234

private noncomputable def b1234Finset : (n : ℕ) → Finset (Equiv.Perm (Fin n))
  | 0 => ∅
  | m + 1 => by
    classical
    exact ((nPattern nWord1234).avoidFinset (m + 1)).filter fun ω ↦
      0 < ω.symm (Fin.last m)

private noncomputable def b1234Count (n : ℕ) : ℕ := (b1234Finset n).card

private lemma mem_b1234Finset_succ {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))} :
    ω ∈ b1234Finset (m + 1) ↔
      ω.AvoidsPosetPattern (nPattern nWord1234) ∧ 0 < ω.symm (Fin.last m) := by
  classical
  simp [b1234Finset]

private lemma b1234Count_def (n : ℕ) : b1234Count n = (b1234Finset n).card := rfl

private lemma not_four_ne_zero_1234 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    (hav : (ω.deletePos 0).AvoidsPosetPattern (nPattern nWord1234))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ 0) (hc1 : ω j₀ < ω j₁) (hc2 : ω j₂ < ω j₁) (hc3 : ω j₂ < ω j₃) : False := by
  have hp0 := Fin.pos_of_ne_zero hne0
  have hw : nWord1234 0 = 0 ∧ nWord1234 1 = 1 ∧ nWord1234 2 = 2 ∧ nWord1234 3 = 3 := by decide
  exact not_four_ne_of_avoids_deletePos hav h01 h12 h23 hne0 (ne_of_gt (hp0.trans h01))
    (ne_of_gt ((hp0.trans h01).trans h12)) (ne_of_gt (((hp0.trans h01).trans h12).trans h23))
    (by simpa [hw.1, hw.2.1]) (by simpa [hw.2.2.1, hw.2.1]) (by simpa [hw.2.2.1, hw.2.2.2])

private lemma not_four_ne_val_1234 {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))} {val : Fin (m + 1)}
    (hav : (ω.deleteVal val).AvoidsPosetPattern (nPattern nWord1234))
    {j₀ j₁ j₂ j₃ : Fin (m + 1)} (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hne0 : j₀ ≠ ω.symm val) (hne1 : j₁ ≠ ω.symm val)
    (hne2 : j₂ ≠ ω.symm val) (hne3 : j₃ ≠ ω.symm val)
    (hc1 : ω j₀ < ω j₁) (hc2 : ω j₂ < ω j₁) (hc3 : ω j₂ < ω j₃) : False := by
  have hw : nWord1234 0 = 0 ∧ nWord1234 1 = 1 ∧ nWord1234 2 = 2 ∧ nWord1234 3 = 3 := by decide
  exact not_four_ne_of_avoids_deleteVal hav h01 h12 h23 hne0 hne1 hne2 hne3
    (by simpa [hw.1, hw.2.1]) (by simpa [hw.2.2.1, hw.2.1]) (by simpa [hw.2.2.1, hw.2.2.2])

private lemma avoidCount_nWord1234_succ (m : ℕ) :
    (nPattern nWord1234).avoidCount (m + 1) =
      (nPattern nWord1234).avoidCount m + b1234Count (m + 1) := by
  classical
  let S := (nPattern nWord1234).avoidFinset (m + 1)
  have hpart := card_partition_two S
    (fun ω ↦ ω 0 = Fin.last m) (fun ω ↦ 0 < ω.symm (Fin.last m))
    (fun ω _ ↦ (eq_or_ne (ω.symm (Fin.last m)) 0).imp
      (fun hz ↦ (ω.symm_apply_eq.mp hz).symm) Fin.pos_of_ne_zero)
    (fun ω _ ⟨h1, h2⟩ ↦ by rw [ω.symm_apply_eq.mpr h1.symm] at h2; exact Fin.not_lt_zero _ h2)
  have hc1 : (S.filter fun ω ↦ ω 0 = Fin.last m).card = (nPattern nWord1234).avoidCount m := by
    rw [avoidCount_def]
    refine card_eq_of_deletePos _ _ 0 (Fin.last m) (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter, mem_avoidFinset] at hω
      exact ⟨hω.2, mem_avoidFinset.mpr (hω.1.deletePos 0)⟩
    · rw [Finset.mem_filter, mem_avoidFinset]
      refine ⟨?_, Equiv.Perm.insertPosVal_self 0 (Fin.last m) π⟩
      rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1234_iff]
      rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
      let ω := Equiv.Perm.insertPosVal 0 (Fin.last m) π
      have hdel : (ω.deletePos 0).AvoidsPosetPattern (nPattern nWord1234) := by
        simpa [ω] using mem_avoidFinset.mp hπ
      by_cases hi0 : i₀ = 0
      · subst hi0
        have hw0 : ω 0 = Fin.last m := Equiv.Perm.insertPosVal_self 0 (Fin.last m) π
        have hlt : m < (ω i₁).val := Fin.lt_def.mp (hw0 ▸ hc1)
        exact absurd (ω i₁).isLt (by omega)
      · exact not_four_ne_zero_1234 hdel h01 h12 h23 hi0 hc1 hc2 hc3
  have hc2 : (S.filter fun ω ↦ 0 < ω.symm (Fin.last m)).card = b1234Count (m + 1) := by
    rw [b1234Count_def]; congr 1
  have hS : S.card = (nPattern nWord1234).avoidCount (m + 1) := (avoidCount_def _ _).symm
  rwa [hS, hc1, hc2] at hpart

private lemma suffix_decreasing_of_mem_b1234Finset {m : ℕ} {ω : Equiv.Perm (Fin (m + 2))}
    (hω : ω ∈ b1234Finset (m + 2)) {j s : Fin (m + 2)}
    (hij : ω.symm (Fin.last (m + 1)) < j) (hjs : j < s) : ω s < ω j := by
  rcases mem_b1234Finset_succ.mp hω with ⟨hav, hi0⟩
  let i := ω.symm (Fin.last (m + 1))
  by_contra hnot
  have hlt : ω j < ω s :=
    lt_of_le_of_ne (not_lt.mp hnot) (fun heq ↦ (ne_of_lt hjs) (ω.injective heq))
  have hlt_i : ∀ x : Fin (m + 2), x ≠ i → ω x < ω i := fun x hx ↦
    (ω.apply_symm_apply _).symm ▸ lt_of_le_of_ne (Fin.le_last _)
      (fun heq ↦ hx (ω.symm_apply_eq.mpr heq.symm).symm)
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1234_iff] at hav
  exact hav ⟨0, i, j, s, hi0, hij, hjs, hlt_i 0 (ne_of_lt hi0), hlt_i j (ne_of_gt hij), hlt⟩

private lemma b1234_case1_adj {m : ℕ} {ω : Equiv.Perm (Fin (m + 3))}
    (hω : ω ∈ b1234Finset (m + 3))
    (hir : ω.symm (Fin.last (m + 2)) < ω.symm ⟨m + 1, by omega⟩) :
    (ω.symm (Fin.last (m + 2))).val + 1 = (ω.symm ⟨m + 1, by omega⟩).val := by
  let i := ω.symm (Fin.last (m + 2)); let r := ω.symm ⟨m + 1, by omega⟩
  by_contra hne
  have hltv : i.val + 1 < r.val := by have : i.val < r.val := hir; omega
  let j : Fin (m + 3) := ⟨i.val + 1, by have := r.isLt; omega⟩
  have hdec : (ω r).val < (ω j).val := suffix_decreasing_of_mem_b1234Finset hω
    (Fin.lt_def.mpr (Nat.lt_succ_self i.val)) (Fin.lt_def.mpr hltv)
  have hiv : (ω i).val = m + 2 := congrArg Fin.val (ω.apply_symm_apply _)
  have hrv : (ω r).val = m + 1 := congrArg Fin.val (ω.apply_symm_apply _)
  have hj_ne : (ω j).val ≠ m + 2 := fun h ↦
    absurd (congrArg Fin.val (ω.injective (show ω j = ω i from Fin.ext (by rw [hiv, h]))))
      (by dsimp [j]; omega)
  have := (ω j).isLt; omega

private lemma mem_b1234Finset_succ3_cases {m : ℕ} {ω : Equiv.Perm (Fin (m + 3))}
    (hω : ω ∈ b1234Finset (m + 3)) :
    let i := ω.symm (Fin.last (m + 2))
    let r := ω.symm ⟨m + 1, by omega⟩
    i < r ∨ (r = 0 ∧ i.val = 1) ∨ (r = 0 ∧ 1 < i.val) ∨ (0 < r ∧ r.val + 1 = i.val) := by
  intro i r
  have hri : r ≠ i := fun heq ↦ by
    have := congrArg (fun x ↦ (ω x).val) heq; simp [i, r] at this
  rcases lt_or_gt_of_ne hri with hlt | hgt
  · rcases eq_or_ne r 0 with hr0 | hr0
    · have hi0 : 0 < i.val := (mem_b1234Finset_succ.mp hω).2
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi0) with hi1 | hi1
      · exact Or.inr (Or.inl ⟨hr0, hi1.symm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hr0, hi1⟩))
    · have hrpos : 0 < r := Fin.pos_of_ne_zero hr0
      by_cases hadj : r.val + 1 = i.val
      · exact Or.inr (Or.inr (Or.inr ⟨hrpos, hadj⟩))
      · exfalso
        have hgap : r.val + 1 < i.val := by have : r.val < i.val := hlt; omega
        let j : Fin (m + 3) := ⟨r.val + 1, by have := i.isLt; omega⟩
        have hav := (mem_b1234Finset_succ.mp hω).1
        have hrv : (ω r).val = m + 1 := congrArg Fin.val (ω.apply_symm_apply _)
        have hiv : (ω i).val = m + 2 := congrArg Fin.val (ω.apply_symm_apply _)
        have hlt_r : ∀ x : Fin (m + 3), x ≠ r → x ≠ i → ω x < ω r := fun x hxr hxi ↦ by
          have hn1 : (ω x).val ≠ m + 1 := fun h ↦
            hxr (ω.injective (show ω x = ω r from Fin.ext (by rw [hrv, h])))
          have hn2 : (ω x).val ≠ m + 2 := fun h ↦
            hxi (ω.injective (show ω x = ω i from Fin.ext (by rw [hiv, h])))
          have := (ω x).isLt; exact Fin.lt_def.mpr (by omega)
        have hj_lt_i : ω j < ω i := by
          have hn : (ω j).val ≠ m + 2 := fun h ↦
            absurd (congrArg Fin.val (ω.injective (show ω j = ω i from Fin.ext (by rw [hiv, h]))))
              (by dsimp [j]; omega)
          have := (ω j).isLt; exact Fin.lt_def.mpr (by omega)
        rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1234_iff] at hav
        exact hav ⟨0, r, j, i, hrpos, Fin.lt_def.mpr (by simp [j]), Fin.lt_def.mpr hgap,
          hlt_r 0 (ne_of_lt hrpos) (ne_of_lt (hrpos.trans hlt)),
          hlt_r j (Fin.ne_of_val_ne (by simp [j])) (Fin.ne_of_val_ne (by simp [j]; omega)),
          hj_lt_i⟩
  · exact Or.inl hgt

private lemma avoids_nWord1234_of_insertMax_adj {m : ℕ} {ω : Equiv.Perm (Fin (m + 3))}
    (p_max p_sec : Fin (m + 3)) (hadj : p_max.val + 1 = p_sec.val ∨ p_sec.val + 1 = p_max.val)
    (h0_max : 0 < p_max) (h0_sec : 0 < p_sec)
    (hmax : ω.symm (Fin.last (m + 2)) = p_max) (hv_max : (ω p_max).val = m + 2)
    (hv_sec : (ω p_sec).val = m + 1)
    (hother : ∀ x : Fin (m + 3), x ≠ p_max → x ≠ p_sec → (ω x).val < m + 1)
    (hdel : (ω.deleteVal (Fin.last (m + 2))).AvoidsPosetPattern (nPattern nWord1234)) :
    ω.AvoidsPosetPattern (nPattern nWord1234) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1234_iff]
  rintro ⟨j₀, j₁, j₂, j₃, h01, h12, h23, hc1, hc2, hc3⟩
  have hne_pair : p_max ≠ p_sec := Fin.ne_of_val_ne (by omega)
  have hlt_max : ∀ x y : Fin (m + 3), ω x < ω y → x ≠ p_max := fun x y hxy hx ↦ by
    have := (ω y).isLt; have : (ω x).val < (ω y).val := hxy; rw [hx, hv_max] at this; omega
  have hk0 := hlt_max j₀ j₁ hc1
  have hk2 := hlt_max j₂ j₁ hc2
  have hgt_sec : ∀ x : Fin (m + 3), ω p_sec < ω x → x = p_max := fun x hx ↦
    ω.injective (Fin.ext (by
      have := (ω x).isLt; have : (ω p_sec).val < (ω x).val := hx
      rw [hv_sec] at this; rw [hv_max]; omega))
  have hlt_sec : ∀ x : Fin (m + 3), x ≠ p_max → x ≠ p_sec → ω x < ω p_sec := fun x h1 h2 ↦
    Fin.lt_def.mpr (by rw [hv_sec]; exact hother x h1 h2)
  by_cases hk1 : j₁ = p_max
  · have hj2_ne_sec : j₂ ≠ p_sec := fun heq ↦ absurd (hgt_sec j₃ (heq ▸ hc3)) fun h ↦ by
      have h13 : p_max.val < j₃.val := hk1 ▸ h12.trans h23
      rw [h] at h13; exact Nat.lt_irrefl _ h13
    have h12v : p_max.val < j₂.val := hk1 ▸ h12
    have hnev : j₂.val ≠ p_sec.val := Fin.val_ne_of_ne hj2_ne_sec
    have h0_ne_max : (0 : Fin (m + 3)) ≠ p_max := ne_of_lt h0_max
    have h0_ne_sec : (0 : Fin (m + 3)) ≠ p_sec := ne_of_lt h0_sec
    exact not_four_ne_val_1234 hdel h0_sec (Fin.lt_def.mpr (by omega)) h23
      (hmax ▸ h0_ne_max) (hmax ▸ hne_pair.symm) (hmax ▸ hk2)
      (hmax ▸ Fin.ne_of_val_ne (by have : j₂.val < j₃.val := h23; omega))
      (hlt_sec 0 h0_ne_max h0_ne_sec) (hlt_sec j₂ hk2 hj2_ne_sec) hc3
  · by_cases hk3 : j₃ = p_max
    · have hj2_ne_sec : j₂ ≠ p_sec := fun heq ↦ hk1 (hgt_sec j₁ (heq ▸ hc2))
      have h23v : j₂.val < p_max.val := hk3 ▸ h23
      have hnev : j₂.val ≠ p_sec.val := Fin.val_ne_of_ne hj2_ne_sec
      exact not_four_ne_val_1234 hdel h01 h12 (Fin.lt_def.mpr (by omega))
        (hmax ▸ hk0) (hmax ▸ hk1) (hmax ▸ hk2) (hmax ▸ hne_pair.symm)
        hc1 hc2 (hlt_sec j₂ hk2 hj2_ne_sec)
    · exact not_four_ne_val_1234 hdel h01 h12 h23
        (hmax ▸ hk0) (hmax ▸ hk1) (hmax ▸ hk2) (hmax ▸ hk3) hc1 hc2 hc3

private lemma b1234_case1_card (m : ℕ) :
    ((b1234Finset (m + 3)).filter fun ω ↦
        ω.symm (Fin.last (m + 2)) < ω.symm ⟨m + 1, by omega⟩).card =
      b1234Count (m + 2) := by
  classical
  rw [b1234Count_def]
  refine card_eq_of_deleteVal _ _ (Fin.last (m + 2))
    (fun π ↦ (π.symm (Fin.last (m + 1))).castSucc) (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
  · rw [Finset.mem_filter] at hω
    have hdel := deleteMax_castSucc_eq ω (b1234_case1_adj hω.1 hω.2)
    rw [mem_b1234Finset_succ] at hω
    exact ⟨hdel.1.symm, mem_b1234Finset_succ.mpr
      ⟨hω.1.1.deleteVal _, Fin.lt_def.mpr (by rw [hdel.2]; exact hω.1.2)⟩⟩
  · rw [mem_b1234Finset_succ] at hπ
    let k := π.symm (Fin.last (m + 1))
    let ω := Equiv.Perm.insertPosVal k.castSucc (Fin.last (m + 2)) π
    have hp := insertMax_castSucc_props π (k := k) rfl (ω := ω) rfl
    refine Finset.mem_filter.mpr ⟨mem_b1234Finset_succ.mpr ⟨?_, ?_⟩, ?_⟩
    · exact avoids_nWord1234_of_insertMax_adj k.castSucc k.succ (Or.inl rfl)
        (Fin.lt_def.mpr hπ.2)
        (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_succ]; exact Nat.succ_pos _))
        hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 (by simpa [ω] using hπ.1)
    · rw [hp.1]; exact Fin.lt_def.mpr hπ.2
    · rw [hp.1, hp.2.1]; exact Fin.castSucc_lt_succ

private lemma b1234_case4_card (m : ℕ) :
    ((b1234Finset (m + 3)).filter fun ω ↦
        0 < ω.symm ⟨m + 1, by omega⟩ ∧
          (ω.symm ⟨m + 1, by omega⟩).val + 1 = (ω.symm (Fin.last (m + 2))).val).card =
      b1234Count (m + 2) := by
  classical
  rw [b1234Count_def]
  refine card_eq_of_deleteVal _ _ (Fin.last (m + 2))
    (fun π ↦ (π.symm (Fin.last (m + 1))).succ) (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
  · rw [Finset.mem_filter] at hω
    have hdel := deleteMax_succ_eq ω hω.2.2
    rw [mem_b1234Finset_succ] at hω
    exact ⟨hdel.1.symm, mem_b1234Finset_succ.mpr
      ⟨hω.1.1.deleteVal _, Fin.lt_def.mpr (by rw [hdel.2]; exact hω.2.1)⟩⟩
  · rw [mem_b1234Finset_succ] at hπ
    let k := π.symm (Fin.last (m + 1))
    let ω := Equiv.Perm.insertPosVal k.succ (Fin.last (m + 2)) π
    have hp := insertMax_succ_props π (k := k) rfl (ω := ω) rfl
    refine Finset.mem_filter.mpr ⟨mem_b1234Finset_succ.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · exact avoids_nWord1234_of_insertMax_adj k.succ k.castSucc (Or.inr rfl)
        (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_succ]; exact Nat.succ_pos _))
        (Fin.lt_def.mpr hπ.2) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 (by simpa [ω] using hπ.1)
    · rw [hp.1]; exact Fin.lt_def.mpr (Nat.succ_pos _)
    · rw [hp.2.1]; exact Fin.lt_def.mpr hπ.2
    · rw [hp.1, hp.2.1]; rfl

private lemma b1234_case2_unique (m : ℕ) :
    ((b1234Finset (m + 3)).filter fun ω ↦
        ω.symm ⟨m + 1, by omega⟩ = 0 ∧ (ω.symm (Fin.last (m + 2))).val = 1).card = 1 := by
  let f : Fin (m + 3) → Fin (m + 3) := fun x ↦
    if x.val = 0 then ⟨m + 1, by omega⟩
    else if x.val = 1 then Fin.last (m + 2) else ⟨m + 2 - x.val, by omega⟩
  have hf_val : ∀ x : Fin (m + 3), (f x).val =
      if x.val = 0 then m + 1 else if x.val = 1 then m + 2 else m + 2 - x.val := fun x ↦ by
    dsimp only [f]; split_ifs <;> rfl
  let ω₀ : Equiv.Perm (Fin (m + 3)) := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun x y hxy ↦ by
      have hv := (hf_val x).symm.trans ((congrArg Fin.val hxy).trans (hf_val y))
      have := x.isLt; have := y.isLt; split_ifs at hv <;> exact Fin.ext (by omega), rfl⟩)
  have hω₀_0 : ω₀ 0 = ⟨m + 1, by omega⟩ := Fin.ext (by
    change (f 0).val = m + 1; rw [hf_val, Fin.val_zero]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  have hω₀_1 : ω₀ ⟨1, by omega⟩ = Fin.last (m + 2) := Fin.ext (by
    change (f ⟨1, by omega⟩).val = m + 2; rw [hf_val, Fin.val_mk]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h Nat.one_ne_zero).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd rfl h))
  have hω₀_ge : ∀ x : Fin (m + 3), 2 ≤ x.val → (ω₀ x).val = m + 2 - x.val := fun x hx ↦ by
    change (f x).val = m + 2 - x.val
    rw [hf_val, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  refine Finset.card_eq_one.mpr ⟨ω₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · have hs : ω₀.symm (Fin.last (m + 2)) = ⟨1, by omega⟩ := ω₀.symm_apply_eq.mpr hω₀_1.symm
    refine Finset.mem_filter.mpr ⟨mem_b1234Finset_succ.mpr ⟨?_, ?_⟩,
      ω₀.symm_apply_eq.mpr hω₀_0.symm, by rw [hs]⟩
    · rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1234_iff]
      rintro ⟨j₀, j₁, j₂, j₃, h01, h12, h23, _, _, hc3⟩
      have : j₀.val < j₁.val := h01; have : j₁.val < j₂.val := h12
      have : j₂.val < j₃.val := h23; have hc3v : (ω₀ j₂).val < (ω₀ j₃).val := hc3
      rw [hω₀_ge j₂ (by omega), hω₀_ge j₃ (by omega)] at hc3v; have := j₃.isLt; omega
    · rw [hs]; exact Fin.lt_def.mpr (by simp)
  · intro ω hω
    rcases Finset.mem_filter.mp hω with ⟨hB, hr0, hi1⟩
    have hω0 : ω 0 = ⟨m + 1, by omega⟩ := (ω.symm_apply_eq.mp hr0).symm
    have hω1 : ω ⟨1, by omega⟩ = Fin.last (m + 2) := by
      rw [← (Fin.ext hi1 : ω.symm (Fin.last (m + 2)) = ⟨1, by omega⟩), ω.apply_symm_apply]
    have hup : ∀ t : ℕ, ∀ ht : 2 + t < m + 3, (ω ⟨2 + t, ht⟩).val ≤ m - t := fun t ↦ by
      induction t with
      | zero =>
        intro ht
        have hv1 : (ω ⟨2, ht⟩).val ≠ m + 1 := fun h ↦ by
          have := congrArg Fin.val
            (ω.injective (show ω ⟨2, ht⟩ = ω 0 from Fin.ext (by rw [hω0]; exact h)))
          simp at this
        have hv2 : (ω ⟨2, ht⟩).val ≠ m + 2 := fun h ↦ by
          have := congrArg Fin.val
            (ω.injective (show ω ⟨2, ht⟩ = ω ⟨1, by omega⟩ from Fin.ext (by rw [hω1]; exact h)))
          simp at this
        have := (ω ⟨2, ht⟩).isLt; simp only [Nat.add_zero, Nat.sub_zero]; omega
      | succ t ih =>
        intro ht
        have hdec : (ω ⟨2 + (t + 1), ht⟩).val < (ω ⟨2 + t, by omega⟩).val :=
          suffix_decreasing_of_mem_b1234Finset hB
            (Fin.lt_def.mpr (by
              change (ω.symm (Fin.last (m + 2))).val < 2 + t; rw [hi1]; omega))
            (Fin.lt_def.mpr (by change 2 + t < 2 + (t + 1); omega))
        have hle := ih (by omega); omega
    have hdown : ∀ d : ℕ, ∀ hd : d ≤ m, d ≤ (ω ⟨m + 2 - d, by omega⟩).val := fun d ↦ by
      induction d with
      | zero => intro _; exact Nat.zero_le _
      | succ d ih =>
        intro hd
        have hdec : (ω ⟨m + 2 - d, by omega⟩).val < (ω ⟨m + 2 - (d + 1), by omega⟩).val :=
          suffix_decreasing_of_mem_b1234Finset hB
            (Fin.lt_def.mpr (by
              change (ω.symm (Fin.last (m + 2))).val < m + 2 - (d + 1); rw [hi1]; omega))
            (Fin.lt_def.mpr (by change m + 2 - (d + 1) < m + 2 - d; omega))
        have hle := ih (by omega); omega
    ext x
    by_cases hx0 : x.val = 0
    · rw [(Fin.ext hx0 : x = 0), hω0, hω₀_0]
    · by_cases hx1 : x.val = 1
      · rw [(Fin.ext hx1 : x = ⟨1, by omega⟩), hω1, hω₀_1]
      · have hxu := hup (x.val - 2) (by omega)
        have hxd := hdown (m + 2 - x.val) (by omega)
        rw [show (⟨2 + (x.val - 2), by omega⟩ : Fin (m + 3)) = x from
          Fin.ext (by simp; omega)] at hxu
        rw [show (⟨m + 2 - (m + 2 - x.val), by omega⟩ : Fin (m + 3)) = x from
          Fin.ext (by simp; omega)] at hxd
        rw [hω₀_ge x (by omega)]; omega

private lemma b1234_case3_card (m : ℕ) :
    ((b1234Finset (m + 3)).filter fun ω ↦
        ω.symm ⟨m + 1, by omega⟩ = 0 ∧ 1 < (ω.symm (Fin.last (m + 2))).val).card =
      b1234Count (m + 2) := by
  classical
  rw [b1234Count_def]
  have hsuccl : (⟨m + 1, by omega⟩ : Fin (m + 3)).succAbove (Fin.last (m + 1)) =
      Fin.last (m + 2) :=
    (Fin.succAbove_of_le_castSucc ⟨m + 1, by omega⟩ (Fin.last (m + 1))
      (Fin.le_def.mpr (by simp))).trans (Fin.succ_last (m + 1))
  refine card_eq_of_deletePos _ _ 0 ⟨m + 1, by omega⟩ (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
  · rcases Finset.mem_filter.mp hω with ⟨hB, hr0, hi1⟩
    have h0 : ω 0 = ⟨m + 1, by omega⟩ := (ω.symm_apply_eq.mp hr0).symm
    have hs := congrArg Fin.val
      (Equiv.Perm.symm_succAbove_deletePos_symm ω 0 (Fin.last (m + 1)))
    rw [h0, hsuccl, Fin.succAbove_zero, Fin.val_succ] at hs
    exact ⟨h0, mem_b1234Finset_succ.mpr
      ⟨(mem_b1234Finset_succ.mp hB).1.deletePos 0, Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)⟩⟩
  · rw [mem_b1234Finset_succ] at hπ
    let k := π.symm (Fin.last (m + 1))
    let ω := Equiv.Perm.insertPosVal 0 (⟨m + 1, by omega⟩ : Fin (m + 3)) π
    have hω0 : ω.symm ⟨m + 1, by omega⟩ = 0 := Equiv.Perm.insertPosVal_symm_self 0 _ π
    have hωi : ω.symm (Fin.last (m + 2)) = k.succ := by
      have hs := Equiv.Perm.insertPosVal_symm_succAbove 0 (⟨m + 1, by omega⟩ : Fin (m + 3))
        π (Fin.last (m + 1))
      rwa [hsuccl, Fin.succAbove_zero] at hs
    refine Finset.mem_filter.mpr ⟨mem_b1234Finset_succ.mpr ⟨?_, ?_⟩, hω0,
      by rw [hωi, Fin.val_succ]; have := hπ.2; omega⟩
    · rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord1234_iff]
      rintro ⟨j₀, j₁, j₂, j₃, h01, h12, h23, hc1, hc2, hc3⟩
      have hdel : (ω.deletePos 0).AvoidsPosetPattern (nPattern nWord1234) := by
        simpa [ω] using hπ.1
      by_cases hj0 : j₀ = 0
      · subst hj0
        have hw0 : (ω 0).val = m + 1 := congrArg Fin.val (Equiv.Perm.insertPosVal_self 0 _ π)
        have hlt1 : (ω 0).val < (ω j₁).val := hc1; have := (ω j₁).isLt
        have hj1_eq : j₁ = k.succ := by
          rw [← hωi]; exact (ω.symm_apply_eq.mpr (Fin.ext (by rw [Fin.val_last]; omega))).symm
        obtain ⟨k₂, hk2⟩ := Fin.exists_succAbove_eq (ne_of_gt (h01.trans h12))
        obtain ⟨k₃, hk3⟩ := Fin.exists_succAbove_eq (ne_of_gt ((h01.trans h12).trans h23))
        rw [Fin.succAbove_zero] at hk2 hk3
        have hk_lt2 : k < k₂ := Fin.lt_def.mpr (by
          have h : k.succ.val < k₂.succ.val := by rw [← hj1_eq, hk2]; exact h12
          simp only [Fin.val_succ] at h; omega)
        have hk2_lt3 : k₂ < k₃ := Fin.lt_def.mpr (by
          have h : k₂.succ.val < k₃.succ.val := by rw [hk2, hk3]; exact h23
          simp only [Fin.val_succ] at h; omega)
        have hdec :=
          suffix_decreasing_of_mem_b1234Finset (mem_b1234Finset_succ.mpr hπ) hk_lt2 hk2_lt3
        rw [← Equiv.Perm.deletePos_insertPosVal 0 _ π, Equiv.Perm.deletePos_lt_iff,
          Fin.succAbove_zero, hk2, hk3] at hdec
        exact lt_asymm hc3 hdec
      · exact not_four_ne_zero_1234 hdel h01 h12 h23 hj0 hc1 hc2 hc3
    · exact Fin.lt_def.mpr (by rw [hωi, Fin.val_succ, Fin.val_zero]; exact Nat.succ_pos _)

private lemma b1234Count_succ_three_rec (m : ℕ) :
    b1234Count (m + 3) = 3 * b1234Count (m + 2) + 1 := by
  classical
  let B := b1234Finset (m + 3)
  have hpart := card_partition_four B
    (fun ω ↦ ω.symm (Fin.last (m + 2)) < ω.symm ⟨m + 1, by omega⟩)
    (fun ω ↦ ω.symm ⟨m + 1, by omega⟩ = 0 ∧ (ω.symm (Fin.last (m + 2))).val = 1)
    (fun ω ↦ ω.symm ⟨m + 1, by omega⟩ = 0 ∧ 1 < (ω.symm (Fin.last (m + 2))).val)
    (fun ω ↦ 0 < ω.symm ⟨m + 1, by omega⟩ ∧
      (ω.symm ⟨m + 1, by omega⟩).val + 1 = (ω.symm (Fin.last (m + 2))).val)
    (fun _ hω ↦ mem_b1234Finset_succ3_cases hω)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h2] at h1; exact Fin.not_lt_zero _ h1)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h2] at h1; exact Fin.not_lt_zero _ h1)
    (fun ω _ ⟨h1, _, h2⟩ ↦ by have : (ω.symm (Fin.last (m + 2))).val < _ := h1; omega)
    (fun _ _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ by omega)
    (fun _ _ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ by rw [h1] at h2; exact Fin.lt_irrefl 0 h2)
    (fun _ _ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ by rw [h1] at h2; exact Fin.lt_irrefl 0 h2)
  rw [b1234_case1_card, b1234_case2_unique, b1234_case3_card, b1234_case4_card] at hpart
  change b1234Count (m + 3) = _ at hpart; omega

private lemma b1234Count_one : b1234Count 1 = 0 := by
  have h := avoidCount_nWord1234_succ 0
  simp only [Nat.zero_add, avoidCount_nPattern_one, avoidCount_zero] at h; omega

private lemma b1234Count_two : b1234Count 2 = 1 := by
  have h := avoidCount_nWord1234_succ 1
  simp only [Nat.reduceAdd, avoidCount_nPattern_two, avoidCount_nPattern_one] at h; omega

private lemma b1234Count_rec (m : ℕ) : b1234Count (m + 2) = 3 * b1234Count (m + 1) + 1 := by
  cases m with
  | zero => rw [b1234Count_two, b1234Count_one]
  | succ k => exact b1234Count_succ_three_rec k

private lemma b1234Count_eq_three_sub (m : ℕ) :
    (b1234Count (m + 2) : ℤ) =
      3 * ((nPattern nWord1234).avoidCount (m + 1) : ℤ) -
        3 * ((nPattern nWord1234).avoidCount m : ℤ) + 1 := by
  linarith [(by exact_mod_cast avoidCount_nWord1234_succ m :
    ((nPattern nWord1234).avoidCount (m + 1) : ℤ) =
      ((nPattern nWord1234).avoidCount m : ℤ) + (b1234Count (m + 1) : ℤ)),
    (by exact_mod_cast b1234Count_rec m :
    (b1234Count (m + 2) : ℤ) = 3 * (b1234Count (m + 1) : ℤ) + 1)]

/-- Linear avoidance recurrence `a(n) = 4 a(n - 1) - 3 a(n - 2) + 1` (`n ≥ 2`) for the
N-pattern `nPattern nWord1234`. -/
theorem avoidCount_nWord1234_rec {n : ℕ} (hn : 2 ≤ n) :
    ((nPattern nWord1234).avoidCount n : ℤ) =
      4 * ((nPattern nWord1234).avoidCount (n - 1) : ℤ) -
        3 * ((nPattern nWord1234).avoidCount (n - 2) : ℤ) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  linarith [b1234Count_eq_three_sub m, (by exact_mod_cast avoidCount_nWord1234_succ (m + 1) :
    ((nPattern nWord1234).avoidCount (m + 2) : ℤ) =
      ((nPattern nWord1234).avoidCount (m + 1) : ℤ) + (b1234Count (m + 2) : ℤ))]

/-- Closed-form avoidance count `a(n) = (3 ^ n + 3 - 2 * n) / 4` for `nPattern nWord1234`. -/
theorem avoidCount_nWord1234 (n : ℕ) :
    (nPattern nWord1234).avoidCount n = (3 ^ n + 3 - 2 * n) / 4 :=
  avoidCount_classOne (avoidCount_nPattern_one nWord1234) (fun _ hk ↦ avoidCount_nWord1234_rec hk) n

/-- Rational closed-form avoidance count `a(n) = (3 ^ n - 2 * n + 3) / 4` for
`nPattern nWord1234`. -/
theorem avoidCount_nWord1234_rat (n : ℕ) :
    ((nPattern nWord1234).avoidCount n : ℚ) = ((3 : ℚ) ^ n - 2 * (n : ℚ) + 3) / 4 :=
  avoidCount_classOne_rat (avoidCount_nPattern_one nWord1234)
    (fun _ hk ↦ avoidCount_nWord1234_rec hk) n

/-- Polynomial ordinary generating function identity
`(1 - 3 X) (1 - X)^2 A(X) = (1 - 2 X)^2` for `nPattern nWord1234`. -/
theorem mul_avoidOgf_nWord1234 :
    (1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2 * (nPattern nWord1234).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 :=
  mul_avoidOgf_classOne (avoidCount_nPattern_one nWord1234) (fun _ hk ↦ avoidCount_nWord1234_rec hk)

/-- Rational ordinary generating function `A(X) = (1 - 2 X)^2 * ((1 - 3 X) (1 - X)^2)⁻¹` for
`nPattern nWord1234`. -/
theorem avoidOgf_nWord1234 :
    (nPattern nWord1234).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 * ((1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2)⁻¹ :=
  avoidOgf_classOne (avoidCount_nPattern_one nWord1234) (fun _ hk ↦ avoidCount_nWord1234_rec hk)

/-- `nPattern nWord1234` is Wilf-equivalent to `nPattern nWord2134`. -/
theorem isWilfEquivalent_nWord1234_nWord2134 :
    (nPattern nWord1234).IsWilfEquivalent (nPattern nWord2134) :=
  (isWilfEquivalent_def _ _).mpr fun n ↦
    (avoidCount_nWord1234 n).trans (avoidCount_nWord2134 n).symm

/-- Every N-word in the dihedral orbit `{1234, 4321}` of `nWord1234` defines an N-pattern
Wilf-equivalent to `nPattern nWord1234`. -/
theorem isWilfEquivalent_of_mem_nWordOrbit_nWord1234 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord1234, nWord4321} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).IsWilfEquivalent (nPattern nWord1234) := by
  rw [← nWordOrbit_tableOne_rows.2.2.1] at hw
  exact isWilfEquivalent_of_mem_nWordOrbit hw

/-- Closed-form avoidance count `(3 ^ n + 3 - 2 * n) / 4` for every N-word in `{1234, 4321}`. -/
theorem avoidCount_of_mem_nWordOrbit_nWord1234 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord1234, nWord4321} : Finset (Equiv.Perm (Fin 4)))) (n : ℕ) :
    (nPattern w).avoidCount n = (3 ^ n + 3 - 2 * n) / 4 := by
  rw [(isWilfEquivalent_def _ _).mp (isWilfEquivalent_of_mem_nWordOrbit_nWord1234 hw) n,
    avoidCount_nWord1234]

/-- Rational ordinary generating function `(1 - 2 X)^2 * ((1 - 3 X) (1 - X)^2)⁻¹` for every
N-word in `{1234, 4321}`. -/
theorem avoidOgf_of_mem_nWordOrbit_nWord1234 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord1234, nWord4321} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 * ((1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2)⁻¹ := by
  rw [(isWilfEquivalent_iff_avoidOgf_eq _ _).mp
    (isWilfEquivalent_of_mem_nWordOrbit_nWord1234 hw), avoidOgf_nWord1234]

end Pattern1234

end Papers.arxiv_2204_08936
