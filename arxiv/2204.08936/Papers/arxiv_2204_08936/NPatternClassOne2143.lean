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
# Wilf-Equivalence Class 1 of N-Patterns: `2143`

Bijective enumeration, auxiliary recurrences `b(n), c(n)`, closed-form formula, ordinary generating
function, and dihedral symmetry-orbit corollaries for the N-pattern `nWord2143` (`{2143, 3412}`)
from Section 3 (Theorem 3.3, , lines 850–889; Table 1 Row 2) of Sergey
Kitaev and Artem Pyatkin, *On permutations avoiding partially ordered patterns defined by bipartite
graphs* (`arXiv:2204.08936`, `main.tex`), formalized under standard
Lean axioms.

## Main declarations

- `avoidB2143Finset`, `avoidB2143Count`, `avoidC2143Finset`, `avoidC2143Count`,
  `avoidB2143Count_eq_sub`, `avoidCount_nWord2143_eq_aac`, `avoidC2143Count_rec`,
  `avoidC2143Count_eq_avoidCount`: auxiliary counts $b(n), c(n)$ and recurrences for `2143`.
- `avoidCount_nWord2143_rec`, `avoidCount_nWord2143`, `avoidCount_nWord2143_rat`,
  `mul_avoidOgf_nWord2143`, `avoidOgf_nWord2143`, `isWilfEquivalent_nWord2143_nWord2134`,
  `isWilfEquivalent_of_mem_nWordOrbit_nWord2143`, `avoidCount_of_mem_nWordOrbit_nWord2143`,
  `avoidOgf_of_mem_nWordOrbit_nWord2143`: main recurrence, closed form, rational OGF, and Wilf
  equivalences for `{2143, 3412}`.

## Source correspondence

Corresponds to Section 3 Subsection 3.1 Theorem 3.3 (,
, lines 850–889) and Table 1 Row 2 of
`main.tex` (`arXiv:2204.08936`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section Pattern2143

/-- The finset of `(nPattern nWord2143)`-avoiding `n`-permutations whose maximum element is not
located at the rightmost position. -/
noncomputable def avoidB2143Finset : (n : ℕ) → Finset (Equiv.Perm (Fin n))
  | 0 => ∅
  | m + 1 => by
    classical
    exact ((nPattern nWord2143).avoidFinset (m + 1)).filter fun ω ↦
      ω.symm (Fin.last m) < Fin.last m

/-- The count `b(n)` of `(nPattern nWord2143)`-avoiding `n`-permutations whose maximum element is
not located at the rightmost position. -/
noncomputable def avoidB2143Count (n : ℕ) : ℕ := (avoidB2143Finset n).card

/-- Unfolding equation for `avoidB2143Count`. -/
theorem avoidB2143Count_def (n : ℕ) : avoidB2143Count n = (avoidB2143Finset n).card := by rfl

/-- Zero-length base case `b(0) = 0` for `avoidB2143Count`. -/
@[simp, grind =] theorem avoidB2143Count_zero : avoidB2143Count 0 = 0 := by rfl

/-- The finset of `(nPattern nWord2143)`-avoiding `n`-permutations whose maximum element is not at
the rightmost position and whose entries to the right of the maximum are strictly increasing. -/
noncomputable def avoidC2143Finset : (n : ℕ) → Finset (Equiv.Perm (Fin n))
  | 0 => ∅
  | m + 1 => by
    classical
    exact ((nPattern nWord2143).avoidFinset (m + 1)).filter fun ω ↦
      ω.symm (Fin.last m) < Fin.last m ∧
        ∀ j k : Fin (m + 1), ω.symm (Fin.last m) < j → j < k → ω j < ω k

/-- The count `c(n)` of `(nPattern nWord2143)`-avoiding `n`-permutations whose maximum element is
not rightmost and whose suffix after the maximum is strictly increasing. -/
noncomputable def avoidC2143Count (n : ℕ) : ℕ := (avoidC2143Finset n).card

/-- Unfolding equation for `avoidC2143Count`. -/
theorem avoidC2143Count_def (n : ℕ) : avoidC2143Count n = (avoidC2143Finset n).card := by rfl

/-- Zero-length base case `c(0) = 0` for `avoidC2143Count`. -/
@[simp, grind =] theorem avoidC2143Count_zero : avoidC2143Count 0 = 0 := by rfl

/-- Length-one base case `c(1) = 0` for `avoidC2143Count`. -/
@[simp, grind =] theorem avoidC2143Count_one : avoidC2143Count 1 = 0 := by
  classical
  change (((nPattern nWord2143).avoidFinset 1).filter _).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro _ _ ⟨hlt, _⟩; exact Fin.not_lt_zero _ hlt

private lemma avoids_nWord2143_insertPosVal_last_ge {k : ℕ} {v : Fin (k + 1)}
    (hv : k ≤ v.val + 1) {π : Equiv.Perm (Fin k)}
    (hπ : π.AvoidsPosetPattern (nPattern nWord2143)) :
    (Equiv.Perm.insertPosVal (Fin.last k) v π).AvoidsPosetPattern (nPattern nWord2143) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord2143_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  let ω := Equiv.Perm.insertPosVal (Fin.last k) v π
  have hdel : (ω.deletePos (Fin.last k)).AvoidsPosetPattern (nPattern nWord2143) := by
    simpa [ω] using hπ
  by_cases hi3 : i₃ = Fin.last k
  · subst hi3
    have hwl : ω (Fin.last k) = v := Equiv.Perm.insertPosVal_self (Fin.last k) v π
    have : v.val < (ω i₀).val := by change (ω (Fin.last k)).val < (ω i₀).val at hc2; omega
    have : v.val < (ω i₂).val := by change (ω (Fin.last k)).val < (ω i₂).val at hc3; omega
    have := (ω i₀).isLt; have := (ω i₂).isLt
    exact absurd (ω.injective (Fin.ext (by omega))) (ne_of_lt (h01.trans h12))
  · exact not_four_ne_last_2143 hdel h01 h12 h23 hi3 hc1 hc2 hc3

private lemma card_avoidFinset_nWord2143_last_eq_last (m : ℕ) :
    (((nPattern nWord2143).avoidFinset (m + 1)).filter fun ω ↦
      ω (Fin.last m) = Fin.last m).card = (nPattern nWord2143).avoidCount m := by
  classical
  rw [avoidCount_def]
  exact card_eq_of_deletePos _ _ (Fin.last m) (Fin.last m)
    (fun ω hω ↦ ⟨(Finset.mem_filter.mp hω).2,
      mem_avoidFinset.mpr ((mem_avoidFinset.mp (Finset.mem_filter.mp hω).1).deletePos _)⟩)
    (fun π hπ ↦ Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
      (avoids_nWord2143_insertPosVal_last_ge (show m ≤ m + 1 by omega) (mem_avoidFinset.mp hπ)),
      Equiv.Perm.insertPosVal_self _ _ _⟩)

/-- Difference relation `b(n) = a(n) - a(n - 1)` (`n ≥ 1`) for `nPattern nWord2143`. -/
theorem avoidB2143Count_eq_sub {n : ℕ} (hn : 1 ≤ n) :
    avoidB2143Count n =
      (nPattern nWord2143).avoidCount n - (nPattern nWord2143).avoidCount (n - 1) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m, show m + 1 - 1 = m by omega]
  have hpart := card_partition_two ((nPattern nWord2143).avoidFinset (m + 1))
    (fun ω ↦ ω.symm (Fin.last m) < Fin.last m) (fun ω ↦ ω (Fin.last m) = Fin.last m)
    (fun ω _ ↦ by
      by_cases h : ω (Fin.last m) = Fin.last m
      · exact Or.inr h
      · refine Or.inl (lt_of_le_of_ne (Fin.le_last _) fun heq ↦ h ?_)
        have := (congrArg ω heq).symm; rwa [Equiv.apply_symm_apply] at this)
    (fun ω _ ⟨hlt, heq⟩ ↦ lt_irrefl _ ((ω.symm_apply_eq.mpr heq.symm) ▸ hlt))
  rw [card_avoidFinset_nWord2143_last_eq_last m, ← avoidCount_def] at hpart
  have hb : avoidB2143Count (m + 1) =
      (((nPattern nWord2143).avoidFinset (m + 1)).filter fun ω ↦
        ω.symm (Fin.last m) < Fin.last m).card := rfl
  omega

private lemma adj_top_two_of_avoids_nWord2143 {m : ℕ} {ω : Equiv.Perm (Fin (m + 2))}
    (hav : ω.AvoidsPosetPattern (nPattern nWord2143))
    (hl : (ω (Fin.last (m + 1))).val < m) :
    let u := ω.symm (Fin.last (m + 1))
    let v := ω.symm ⟨m, by omega⟩
    u.val < m + 1 ∧ v.val < m + 1 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val) := by
  intro u v
  have hu_val : (ω u).val = m + 1 := congrArg Fin.val (ω.apply_symm_apply (Fin.last (m + 1)))
  have hv_val : (ω v).val = m := congrArg Fin.val (ω.apply_symm_apply ⟨m, by omega⟩)
  have hu_nel := symm_val_ne_of_val_ne ω (Fin.last (m + 1)) (Fin.last (m + 1))
    (show (ω (Fin.last (m + 1))).val ≠ m + 1 by omega)
  have hv_nel := symm_val_ne_of_val_ne ω ⟨m, by omega⟩ (Fin.last (m + 1))
    (show (ω (Fin.last (m + 1))).val ≠ m by omega)
  have := u.isLt; have := v.isLt
  change u.val ≠ m + 1 at hu_nel; change v.val ≠ m + 1 at hv_nel
  have hu_lt : u.val < m + 1 := by omega
  have hv_lt : v.val < m + 1 := by omega
  have huv_ne : u.val ≠ v.val := fun heq ↦ by
    have : (ω u).val = (ω v).val := congrArg (fun x ↦ (ω x).val) (Fin.ext heq); omega
  refine ⟨hu_lt, hv_lt, ?_⟩
  by_contra hnad
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord2143_iff] at hav
  rcases (show u.val + 1 < v.val ∨ v.val + 1 < u.val by omega) with hgap | hgap
  · let r : Fin (m + 2) := ⟨u.val + 1, by omega⟩
    have := (ω r).isLt
    have hn1 := val_ne_of_symm_val_ne ω (Fin.last (m + 1)) r (show u.val ≠ u.val + 1 by omega)
    change (ω r).val ≠ m + 1 at hn1
    exact hav ⟨u, r, v, Fin.last (m + 1), Fin.lt_def.mpr (show u.val < u.val + 1 by omega),
      Fin.lt_def.mpr hgap, Fin.lt_def.mpr hv_lt,
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · let r : Fin (m + 2) := ⟨v.val + 1, by omega⟩
    have := (ω r).isLt
    have hn1 := val_ne_of_symm_val_ne ω (Fin.last (m + 1)) r (show u.val ≠ v.val + 1 by omega)
    have hn2 := val_ne_of_symm_val_ne ω ⟨m, by omega⟩ r (show v.val ≠ v.val + 1 by omega)
    change (ω r).val ≠ m + 1 at hn1; change (ω r).val ≠ m at hn2
    exact hav ⟨v, r, u, Fin.last (m + 1), Fin.lt_def.mpr (show v.val < v.val + 1 by omega),
      Fin.lt_def.mpr hgap, Fin.lt_def.mpr hu_lt,
      Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private lemma avoids_nWord2143_insertMax_after_submax {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (hπ : π.AvoidsPosetPattern (nPattern nWord2143)) :
    let k := π.symm (Fin.last m)
    (Equiv.Perm.insertPosVal k.succ (Fin.last (m + 1)) π).AvoidsPosetPattern
      (nPattern nWord2143) := by
  intro k
  set ω := Equiv.Perm.insertPosVal k.succ (Fin.last (m + 1)) π
  rcases insertMax_succ_props π (k := k) rfl (ω := ω) rfl with
    ⟨_, _, hω_succ, hω_cast, hlt_other, _⟩
  have hdel : (ω.deletePos k.succ).AvoidsPosetPattern (nPattern nWord2143) := by
    simpa [ω] using hπ
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord2143_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  have hne1 : i₁ ≠ k.succ := fun heq ↦ by
    subst heq; have := (ω i₀).isLt; have : (ω k.succ).val < (ω i₀).val := hc1; omega
  have hne3 : i₃ ≠ k.succ := fun heq ↦ by
    subst heq; have := (ω i₀).isLt; have : (ω k.succ).val < (ω i₀).val := hc2; omega
  have hck : k.castSucc < k.succ := Fin.castSucc_lt_succ
  by_cases hi0 : i₀ = k.succ
  · subst hi0
    have hc_lt1 : k.castSucc < i₁ := hck.trans h01
    have h1o := hlt_other i₁ hne1 (ne_of_gt hc_lt1)
    have h3o := hlt_other i₃ hne3 (ne_of_gt ((hc_lt1.trans h12).trans h23))
    exact not_four_ne_2143 hdel hc_lt1 h12 h23
      (ne_of_lt hck) hne1 (ne_of_gt (h01.trans h12)) hne3
      (Fin.lt_def.mpr (show (ω i₁).val < (ω k.castSucc).val by omega))
      (Fin.lt_def.mpr (show (ω i₃).val < (ω k.castSucc).val by omega)) hc3
  · by_cases hi2 : i₂ = k.succ
    · subst hi2
      have hi1_ne_cast : i₁ ≠ k.castSucc := fun heq ↦ by
        subst heq; have : (ω k.castSucc).val < (ω i₀).val := hc1; have := (ω i₀).isLt
        exact hi0 (ω.injective (Fin.ext (by omega)))
      have hi1_lt_cast : i₁ < k.castSucc := Fin.lt_def.mpr (by
        rw [Fin.val_castSucc]
        have : i₁.val < k.val + 1 := h12
        have := Fin.val_ne_of_ne hi1_ne_cast; rw [Fin.val_castSucc] at this; omega)
      have h3o := hlt_other i₃ hne3 (ne_of_gt (hck.trans h23))
      exact not_four_ne_2143 hdel h01 hi1_lt_cast (hck.trans h23)
        hi0 hne1 (ne_of_lt hck) hne3 hc1 hc2
        (Fin.lt_def.mpr (show (ω i₃).val < (ω k.castSucc).val by omega))
    · exact not_four_ne_2143 hdel h01 h12 h23 hi0 hne1 hi2 hne3 hc1 hc2 hc3

private lemma avoids_nWord2143_insertMax_before_submax_of_mono {m : ℕ}
    {π : Equiv.Perm (Fin (m + 1))} (hπ : π ∈ avoidC2143Finset (m + 1)) :
    let k := π.symm (Fin.last m)
    (Equiv.Perm.insertPosVal k.castSucc (Fin.last (m + 1)) π).AvoidsPosetPattern
      (nPattern nWord2143) := by
  classical
  change π ∈ ((nPattern nWord2143).avoidFinset (m + 1)).filter _ at hπ
  rcases Finset.mem_filter.mp hπ with ⟨hav_mem, _, hmono⟩
  have hav := mem_avoidFinset.mp hav_mem
  intro k
  set ω := Equiv.Perm.insertPosVal k.castSucc (Fin.last (m + 1)) π
  rcases insertMax_castSucc_props π (k := k) rfl (ω := ω) rfl with
    ⟨_, _, hω_cast, hω_succ, hlt_other, _⟩
  have hdel : (ω.deletePos k.castSucc).AvoidsPosetPattern (nPattern nWord2143) := by
    simpa [ω] using hav
  have hck : k.castSucc < k.succ := Fin.castSucc_lt_succ
  have hω_mono : ∀ j s : Fin (m + 2), k.succ < j → j < s → ω j < ω s := fun j s hkj hjs ↦ by
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt (hck.trans hkj))
    obtain ⟨s', rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt ((hck.trans hkj).trans hjs))
    rw [← Fin.succAbove_of_le_castSucc k.castSucc k le_rfl] at hkj
    rw [Equiv.Perm.insertPosVal_succAbove, Equiv.Perm.insertPosVal_succAbove]
    exact (Fin.strictMono_succAbove (Fin.last (m + 1))) (hmono j' s'
      ((Fin.strictMono_succAbove k.castSucc).lt_iff_lt.mp hkj)
      ((Fin.strictMono_succAbove k.castSucc).lt_iff_lt.mp hjs))
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord2143_iff]
  rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hc1, hc2, hc3⟩
  have hne1 : i₁ ≠ k.castSucc := fun heq ↦ by
    subst heq; have := (ω i₀).isLt; have : (ω k.castSucc).val < (ω i₀).val := hc1; omega
  have hne3 : i₃ ≠ k.castSucc := fun heq ↦ by
    subst heq; have := (ω i₀).isLt; have : (ω k.castSucc).val < (ω i₀).val := hc2; omega
  by_cases hi0 : i₀ = k.castSucc
  · subst hi0
    by_cases hi1 : i₁ = k.succ
    · subst hi1; exact lt_asymm (hω_mono i₂ i₃ h12 h23) hc3
    · have hks_lt1 : k.succ < i₁ := Fin.lt_def.mpr (by
        rw [Fin.val_succ]
        have : k.val < i₁.val := h01
        have := Fin.val_ne_of_ne hi1; rw [Fin.val_succ] at this; omega)
      have h1o := hlt_other i₁ hne1 hi1
      have h3o := hlt_other i₃ hne3 (ne_of_gt ((hks_lt1.trans h12).trans h23))
      exact not_four_ne_2143 hdel hks_lt1 h12 h23
        (ne_of_gt hck) hne1 (ne_of_gt (h01.trans h12)) hne3
        (Fin.lt_def.mpr (show (ω i₁).val < (ω k.succ).val by omega))
        (Fin.lt_def.mpr (show (ω i₃).val < (ω k.succ).val by omega)) hc3
  · by_cases hi2 : i₂ = k.castSucc
    · subst hi2
      have hi3_ne_succ : i₃ ≠ k.succ := fun heq ↦ by
        subst heq; have : (ω k.succ).val < (ω i₀).val := hc2; have := (ω i₀).isLt
        exact hi0 (ω.injective (Fin.ext (by omega)))
      have hks_lt3 : k.succ < i₃ := Fin.lt_def.mpr (by
        rw [Fin.val_succ]
        have : k.val < i₃.val := h23
        have := Fin.val_ne_of_ne hi3_ne_succ; rw [Fin.val_succ] at this; omega)
      have h3o := hlt_other i₃ hne3 hi3_ne_succ
      exact not_four_ne_2143 hdel h01 (h12.trans hck) hks_lt3
        hi0 hne1 (ne_of_gt hck) hne3 hc1 hc2
        (Fin.lt_def.mpr (show (ω i₃).val < (ω k.succ).val by omega))
    · exact not_four_ne_2143 hdel h01 h12 h23 hi0 hne1 hi2 hne3 hc1 hc2 hc3

/-- Auxiliary recurrence `a(n) = 3 a(n - 1) - a(n - 2) + c(n - 1)` (`n ≥ 2`) for
`nPattern nWord2143`. -/
theorem avoidCount_nWord2143_eq_aac {n : ℕ} (hn : 2 ≤ n) :
    ((nPattern nWord2143).avoidCount n : ℤ) =
      3 * ((nPattern nWord2143).avoidCount (n - 1) : ℤ) -
        ((nPattern nWord2143).avoidCount (n - 2) : ℤ) + (avoidC2143Count (n - 1) : ℤ) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  let S := (nPattern nWord2143).avoidFinset (m + 2)
  have hpart := card_partition_four S
    (fun ω ↦ ω (Fin.last (m + 1)) = Fin.last (m + 1))
    (fun ω ↦ ω (Fin.last (m + 1)) = ⟨m, by omega⟩)
    (fun ω ↦ (ω (Fin.last (m + 1))).val < m ∧ ω.symm ⟨m, by omega⟩ < ω.symm (Fin.last (m + 1)))
    (fun ω ↦ (ω (Fin.last (m + 1))).val < m ∧ ω.symm (Fin.last (m + 1)) < ω.symm ⟨m, by omega⟩)
    (fun ω _ ↦ by
      have := (ω (Fin.last (m + 1))).isLt
      rcases (show (ω (Fin.last (m + 1))).val = m + 1 ∨ (ω (Fin.last (m + 1))).val = m ∨
          (ω (Fin.last (m + 1))).val < m by omega) with h1 | h2 | hlt
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Or.inl (Fin.ext h2))
      · have hne : ω.symm ⟨m, by omega⟩ ≠ ω.symm (Fin.last (m + 1)) := fun heq ↦ by
          have := congrArg Fin.val (ω.symm.injective heq); change m = m + 1 at this; omega
        exact (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inr (Or.inr (Or.inl ⟨hlt, h⟩)))
          (fun h ↦ Or.inr (Or.inr (Or.inr ⟨hlt, h⟩))))
    (fun _ _ ⟨h1, h2⟩ ↦ by
      have := congrArg Fin.val (h1.symm.trans h2); change m + 1 = m at this; omega)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; change m + 1 < m at h2; omega)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; change m + 1 < m at h2; omega)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; change m < m at h2; omega)
    (fun _ _ ⟨h1, h2, _⟩ ↦ by rw [h1] at h2; change m < m at h2; omega)
    (fun _ _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ lt_asymm h1 h2)
  have hc1 := card_avoidFinset_nWord2143_last_eq_last (m + 1)
  have hc2 : (S.filter fun ω ↦ ω (Fin.last (m + 1)) = ⟨m, by omega⟩).card =
      (nPattern nWord2143).avoidCount (m + 1) := by
    rw [avoidCount_def]
    exact card_eq_of_deletePos _ _ (Fin.last (m + 1)) ⟨m, by omega⟩
      (fun ω hω ↦ ⟨(Finset.mem_filter.mp hω).2,
        mem_avoidFinset.mpr ((mem_avoidFinset.mp (Finset.mem_filter.mp hω).1).deletePos _)⟩)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord2143_insertPosVal_last_ge (show m + 1 ≤ m + 1 by omega)
          (mem_avoidFinset.mp hπ)), Equiv.Perm.insertPosVal_self _ _ _⟩)
  have hc3 : (S.filter fun ω ↦
      (ω (Fin.last (m + 1))).val < m ∧ ω.symm ⟨m, by omega⟩ < ω.symm (Fin.last (m + 1))).card =
      avoidB2143Count (m + 1) := by
    rw [avoidB2143Count_def]
    refine card_eq_of_deleteVal _ _ (Fin.last (m + 1)) (fun π ↦ (π.symm (Fin.last m)).succ)
      (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      have hav := mem_avoidFinset.mp hω.1
      rcases adj_top_two_of_avoids_nWord2143 hav hω.2.1 with ⟨hu_lt, hv_lt, hadj⟩
      have hvu_v : (ω.symm ⟨m, by omega⟩).val < (ω.symm (Fin.last (m + 1))).val := hω.2.2
      rcases deleteMax_succ_eq ω (by omega) with ⟨hks, hkv⟩
      refine ⟨hks.symm, ?_⟩
      change ω.deleteVal (Fin.last (m + 1)) ∈ ((nPattern nWord2143).avoidFinset (m + 1)).filter _
      exact Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr (hav.deleteVal (Fin.last (m + 1))),
        Fin.lt_def.mpr
          (show ((ω.deleteVal (Fin.last (m + 1))).symm (Fin.last m)).val < m by omega)⟩
    · change π ∈ ((nPattern nWord2143).avoidFinset (m + 1)).filter _ at hπ
      rcases Finset.mem_filter.mp hπ with ⟨hav_mem, hk_lt⟩
      set ω := Equiv.Perm.insertPosVal (π.symm (Fin.last m)).succ (Fin.last (m + 1)) π
      rcases insertMax_succ_props π rfl (ω := ω) rfl with ⟨hu, hv, _, _, _, hlast_lt⟩
      exact Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord2143_insertMax_after_submax (mem_avoidFinset.mp hav_mem)),
        hlast_lt hk_lt, by rw [hv, hu]; exact Fin.castSucc_lt_succ⟩
  have hc4 : (S.filter fun ω ↦
      (ω (Fin.last (m + 1))).val < m ∧ ω.symm (Fin.last (m + 1)) < ω.symm ⟨m, by omega⟩).card =
      avoidC2143Count (m + 1) := by
    rw [avoidC2143Count_def]
    refine card_eq_of_deleteVal _ _ (Fin.last (m + 1)) (fun π ↦ (π.symm (Fin.last m)).castSucc)
      (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      have hav := mem_avoidFinset.mp hω.1
      rcases adj_top_two_of_avoids_nWord2143 hav hω.2.1 with ⟨hu_lt, hv_lt, hadj⟩
      have huv_v : (ω.symm (Fin.last (m + 1))).val < (ω.symm ⟨m, by omega⟩).val := hω.2.2
      have hadj' : (ω.symm (Fin.last (m + 1))).val + 1 = (ω.symm ⟨m, by omega⟩).val := by omega
      rcases deleteMax_castSucc_eq ω hadj' with ⟨hkc, hkv⟩
      refine ⟨hkc.symm, ?_⟩
      change ω.deleteVal (Fin.last (m + 1)) ∈ ((nPattern nWord2143).avoidFinset (m + 1)).filter _
      refine Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr (hav.deleteVal (Fin.last (m + 1))),
        Fin.lt_def.mpr
          (show ((ω.deleteVal (Fin.last (m + 1))).symm (Fin.last m)).val < m by omega),
        fun j₁ j₂ hj₁ hj₂ ↦ ?_⟩
      rw [Equiv.Perm.deleteVal_lt_iff]
      by_contra hge
      let u := ω.symm (Fin.last (m + 1))
      have hne_j := (Fin.strictMono_succAbove u).injective.ne (ne_of_lt hj₂)
      have hgt : ω (u.succAbove j₂) < ω (u.succAbove j₁) :=
        lt_of_le_of_ne (not_lt.mp hge) (ω.injective.ne hne_j.symm)
      have hj1v : (ω.symm ⟨m, by omega⟩).val < (u.succAbove j₁).val := by
        rw [val_succAbove]; dsimp only [u]
        have : ((ω.deleteVal (Fin.last (m + 1))).symm (Fin.last m)).val < j₁.val := hj₁
        split_ifs <;> omega
      have hu_val : (ω u).val = m + 1 :=
        congrArg Fin.val (ω.apply_symm_apply (Fin.last (m + 1)))
      have hv_val : (ω (ω.symm ⟨m, by omega⟩)).val = m :=
        congrArg Fin.val (ω.apply_symm_apply ⟨m, by omega⟩)
      have := (ω (u.succAbove j₂)).isLt
      have hn1 := val_ne_of_symm_val_ne ω (Fin.last (m + 1)) (u.succAbove j₂)
        (Fin.val_ne_of_ne (Fin.succAbove_ne _ _).symm)
      change (ω (u.succAbove j₂)).val ≠ m + 1 at hn1
      rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_nWord2143_iff] at hav
      exact hav ⟨u, ω.symm ⟨m, by omega⟩, u.succAbove j₁, u.succAbove j₂,
        hω.2.2, Fin.lt_def.mpr hj1v, (Fin.strictMono_succAbove _) hj₂,
        Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), hgt⟩
    · have hω_av := avoids_nWord2143_insertMax_before_submax_of_mono hπ
      change π ∈ ((nPattern nWord2143).avoidFinset (m + 1)).filter _ at hπ
      have hk_lt := (Finset.mem_filter.mp hπ).2.1
      set ω := Equiv.Perm.insertPosVal (π.symm (Fin.last m)).castSucc (Fin.last (m + 1)) π
      rcases insertMax_castSucc_props π rfl (ω := ω) rfl with ⟨hu, hv, _, _, _, hlast_lt⟩
      exact Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr hω_av,
        hlast_lt hk_lt, by rw [hu, hv]; exact Fin.castSucc_lt_succ⟩
  have hb_nat : avoidB2143Count (m + 1) + (nPattern nWord2143).avoidCount m =
      (nPattern nWord2143).avoidCount (m + 1) := by
    have hb := avoidB2143Count_eq_sub (n := m + 1) (by omega)
    rw [show m + 1 - 1 = m by omega] at hb
    have hle : (nPattern nWord2143).avoidCount m ≤ (nPattern nWord2143).avoidCount (m + 1) := by
      rw [← card_avoidFinset_nWord2143_last_eq_last m, avoidCount_def]
      exact Finset.card_filter_le _ _
    omega
  have hS : S.card = (nPattern nWord2143).avoidCount (m + 2) := (avoidCount_def _ _).symm
  rw [hS, hc1, hc2, hc3, hc4] at hpart; omega

/-- Auxiliary recurrence `c(n) = 2 c(n - 1) + a(n - 2)` (`n ≥ 2`) for `nPattern nWord2143`. -/
theorem avoidC2143Count_rec {n : ℕ} (hn : 2 ≤ n) :
    avoidC2143Count n =
      2 * avoidC2143Count (n - 1) + (nPattern nWord2143).avoidCount (n - 2) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  let C : Finset (Equiv.Perm (Fin (m + 2))) :=
    ((nPattern nWord2143).avoidFinset (m + 2)).filter fun ω ↦
      ω.symm (Fin.last (m + 1)) < Fin.last (m + 1) ∧
        ∀ j k : Fin (m + 2), ω.symm (Fin.last (m + 1)) < j → j < k → ω j < ω k
  have hsub_last : ∀ ω ∈ C, ω.symm (Fin.last (m + 1)) < ω.symm ⟨m, by omega⟩ →
      ω (Fin.last (m + 1)) = ⟨m, by omega⟩ := fun ω hω huv ↦ by
    rcases (Finset.mem_filter.mp hω).2 with ⟨_, hmono⟩
    by_contra hne
    have hv_lt : ω.symm ⟨m, by omega⟩ < Fin.last (m + 1) :=
      lt_of_le_of_ne (Fin.le_last _) fun heq ↦ hne (by
        have := (congrArg ω heq).symm; rwa [Equiv.apply_symm_apply] at this)
    have hlt : (⟨m, by omega⟩ : Fin (m + 2)) < ω (Fin.last (m + 1)) := by
      simpa only [Equiv.apply_symm_apply] using
        hmono (ω.symm ⟨m, by omega⟩) (Fin.last (m + 1)) huv hv_lt
    have := (ω (Fin.last (m + 1))).isLt; have : m < (ω (Fin.last (m + 1))).val := hlt
    have hu_eq : ω.symm (Fin.last (m + 1)) = Fin.last (m + 1) :=
      ω.symm_apply_eq.mpr (Fin.ext (show (ω (Fin.last (m + 1))).val = m + 1 by omega)).symm
    exact lt_asymm hv_lt (hu_eq ▸ huv)
  have hpart := card_partition_three C
    (fun ω ↦ ω.symm ⟨m, by omega⟩ < ω.symm (Fin.last (m + 1)))
    (fun ω ↦ ω.symm (Fin.last (m + 1)) < ω.symm ⟨m, by omega⟩ ∧
      (ω.symm (Fin.last (m + 1))).val = m)
    (fun ω ↦ ω.symm (Fin.last (m + 1)) < ω.symm ⟨m, by omega⟩ ∧
      (ω.symm (Fin.last (m + 1))).val < m)
    (fun ω hω ↦ by
      have hu_lt : (ω.symm (Fin.last (m + 1))).val < m + 1 := (Finset.mem_filter.mp hω).2.1
      have hne : ω.symm ⟨m, by omega⟩ ≠ ω.symm (Fin.last (m + 1)) := fun heq ↦ by
        have := congrArg Fin.val (ω.symm.injective heq); change m = m + 1 at this; omega
      rcases lt_or_gt_of_ne hne with hvu | huv
      · exact Or.inl hvu
      · exact (show (ω.symm (Fin.last (m + 1))).val = m ∨
          (ω.symm (Fin.last (m + 1))).val < m by omega).elim
          (fun hm ↦ Or.inr (Or.inl ⟨huv, hm⟩)) (fun hlt ↦ Or.inr (Or.inr ⟨huv, hlt⟩)))
    (fun _ _ ⟨h1, h2, _⟩ ↦ lt_asymm h1 h2)
    (fun _ _ ⟨h1, h2, _⟩ ↦ lt_asymm h1 h2)
    (fun _ _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ by omega)
  have hc1 : (C.filter fun ω ↦ ω.symm ⟨m, by omega⟩ < ω.symm (Fin.last (m + 1))).card =
      avoidC2143Count (m + 1) := by
    rw [avoidC2143Count_def]
    refine card_eq_of_deleteVal _ _ (Fin.last (m + 1)) (fun π ↦ (π.symm (Fin.last m)).succ)
      (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      rcases Finset.mem_filter.mp hω.1 with ⟨hav_mem, hu_lt, hmono⟩
      have hav := mem_avoidFinset.mp hav_mem
      have hu_lt_v : (ω.symm (Fin.last (m + 1))).val < m + 1 := hu_lt
      have hvu_v : (ω.symm ⟨m, by omega⟩).val < (ω.symm (Fin.last (m + 1))).val := hω.2
      have hn1 := val_ne_of_symm_val_ne ω (Fin.last (m + 1)) (Fin.last (m + 1))
        (show (ω.symm (Fin.last (m + 1))).val ≠ m + 1 by omega)
      have hn2 := val_ne_of_symm_val_ne ω ⟨m, by omega⟩ (Fin.last (m + 1))
        (show (ω.symm ⟨m, by omega⟩).val ≠ m + 1 by omega)
      have := (ω (Fin.last (m + 1))).isLt
      change (ω (Fin.last (m + 1))).val ≠ m + 1 at hn1
      change (ω (Fin.last (m + 1))).val ≠ m at hn2
      rcases adj_top_two_of_avoids_nWord2143 hav
        (show (ω (Fin.last (m + 1))).val < m by omega) with ⟨_, _, hadj⟩
      rcases deleteMax_succ_eq ω (by omega) with ⟨hks, hkv⟩
      refine ⟨hks.symm, ?_⟩
      change ω.deleteVal (Fin.last (m + 1)) ∈ ((nPattern nWord2143).avoidFinset (m + 1)).filter _
      refine Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr (hav.deleteVal (Fin.last (m + 1))),
        Fin.lt_def.mpr
          (show ((ω.deleteVal (Fin.last (m + 1))).symm (Fin.last m)).val < m by omega),
        fun j₁ j₂ hj₁ hj₂ ↦ ?_⟩
      rw [Equiv.Perm.deleteVal_lt_iff]
      refine hmono _ _ (Fin.lt_def.mpr ?_) ((Fin.strictMono_succAbove _) hj₂)
      rw [val_succAbove]
      have : ((ω.deleteVal (Fin.last (m + 1))).symm (Fin.last m)).val < j₁.val := hj₁
      split_ifs <;> omega
    · change π ∈ ((nPattern nWord2143).avoidFinset (m + 1)).filter _ at hπ
      rcases Finset.mem_filter.mp hπ with ⟨hav_mem, hk_lt, hmono⟩
      have hav := mem_avoidFinset.mp hav_mem
      let k := π.symm (Fin.last m)
      have hkv : k.val < m := hk_lt
      set ω := Equiv.Perm.insertPosVal k.succ (Fin.last (m + 1)) π
      rcases insertMax_succ_props π (k := k) rfl (ω := ω) rfl with ⟨hu, hv, _, _, _, _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoids_nWord2143_insertMax_after_submax hav),
        by rw [hu]; exact Fin.lt_def.mpr (show k.val + 1 < m + 1 by omega), ?_⟩,
        by rw [hv, hu]; exact Fin.castSucc_lt_succ⟩
      rw [hu]; intro j₁ j₂ hj₁ hj₂
      obtain ⟨j₁', rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hj₁)
      obtain ⟨j₂', rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt (hj₁.trans hj₂))
      rw [Equiv.Perm.insertPosVal_succAbove, Equiv.Perm.insertPosVal_succAbove]
      refine (Fin.strictMono_succAbove (Fin.last (m + 1))) (hmono j₁' j₂' (Fin.lt_def.mpr ?_)
        ((Fin.strictMono_succAbove k.succ).lt_iff_lt.mp hj₂))
      have hltv : k.val + 1 < (k.succ.succAbove j₁').val := hj₁
      rw [val_succAbove] at hltv; split_ifs at hltv <;> omega
  let M := ((nPattern nWord2143).avoidFinset (m + 1)).filter fun π ↦ π (Fin.last m) = Fin.last m
  have hc2 : (C.filter fun ω ↦ ω.symm (Fin.last (m + 1)) < ω.symm ⟨m, by omega⟩ ∧
      (ω.symm (Fin.last (m + 1))).val = m).card = (nPattern nWord2143).avoidCount m := by
    rw [← card_avoidFinset_nWord2143_last_eq_last m]
    refine card_eq_of_deletePos _ M (Fin.last (m + 1)) ⟨m, by omega⟩
      (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      have hwl := hsub_last ω hω.1 hω.2.1
      have hav := mem_avoidFinset.mp (Finset.mem_filter.mp hω.1).1
      refine ⟨hwl, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (hav.deletePos (Fin.last (m + 1))), ?_⟩⟩
      have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos ω (Fin.last (m + 1)) (Fin.last m))
      have hu_eq : ω ((Fin.last m).castSucc) = Fin.last (m + 1) := by
        rw [show (Fin.last m).castSucc = ω.symm (Fin.last (m + 1)) from Fin.ext hω.2.2.symm,
          Equiv.apply_symm_apply]
      rw [hwl, Fin.succAbove_last, hu_eq, val_succAbove] at hs
      have := (ω.deletePos (Fin.last (m + 1)) (Fin.last m)).isLt
      simp only [Fin.val_last] at hs
      exact Fin.ext (show (ω.deletePos (Fin.last (m + 1)) (Fin.last m)).val = m by
        split_ifs at hs <;> omega)
    · rw [Finset.mem_filter, mem_avoidFinset] at hπ
      let ω := Equiv.Perm.insertPosVal (Fin.last (m + 1)) (⟨m, by omega⟩ : Fin (m + 2)) π
      have hω_av := avoids_nWord2143_insertPosVal_last_ge
        (v := ⟨m, by omega⟩) (show m + 1 ≤ m + 1 by omega) hπ.1
      have hwl : ω (Fin.last (m + 1)) = ⟨m, by omega⟩ :=
        Equiv.Perm.insertPosVal_self (Fin.last (m + 1)) ⟨m, by omega⟩ π
      have hwm : ω ((Fin.last m).castSucc) = Fin.last (m + 1) := by
        have hs := Equiv.Perm.insertPosVal_succAbove (Fin.last (m + 1))
          (⟨m, by omega⟩ : Fin (m + 2)) π (Fin.last m)
        rw [Fin.succAbove_last, hπ.2] at hs
        exact hs.trans (Fin.succAbove_of_le_castSucc ⟨m, by omega⟩ (Fin.last m) le_rfl)
      have hu : ω.symm (Fin.last (m + 1)) = (Fin.last m).castSucc := ω.symm_apply_eq.mpr hwm.symm
      have hv : ω.symm ⟨m, by omega⟩ = Fin.last (m + 1) := ω.symm_apply_eq.mpr hwl.symm
      have hu_lt : ω.symm (Fin.last (m + 1)) < Fin.last (m + 1) := by
        rw [hu]; exact Fin.lt_def.mpr (show m < m + 1 by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr hω_av, hu_lt, ?_⟩,
        by rw [hv]; exact hu_lt, congrArg Fin.val hu⟩
      rw [hu]; intro j₁ j₂ hj₁ hj₂
      have : m < j₁.val := hj₁; have : j₁.val < j₂.val := hj₂; have := j₂.isLt; omega
  have hc3 : (C.filter fun ω ↦ ω.symm (Fin.last (m + 1)) < ω.symm ⟨m, by omega⟩ ∧
      (ω.symm (Fin.last (m + 1))).val < m).card = avoidC2143Count (m + 1) := by
    rw [avoidC2143Count_def]
    refine card_eq_of_deletePos _ _ (Fin.last (m + 1)) ⟨m, by omega⟩
      (fun ω hω ↦ ?_) (fun π hπ ↦ ?_)
    · rw [Finset.mem_filter] at hω
      have hwl := hsub_last ω hω.1 hω.2.1
      rcases Finset.mem_filter.mp hω.1 with ⟨hav_mem, _, hmono⟩
      have hav := mem_avoidFinset.mp hav_mem
      have hlt_m := hω.2.2
      let u' : Fin (m + 1) := ⟨(ω.symm (Fin.last (m + 1))).val, by omega⟩
      have hπ_max : (ω.deletePos (Fin.last (m + 1))).symm (Fin.last m) = u' := by
        apply (ω.deletePos (Fin.last (m + 1))).injective; rw [Equiv.apply_symm_apply]
        have hs := congrArg Fin.val (Equiv.Perm.succAbove_deletePos ω (Fin.last (m + 1)) u')
        have hu_cast : (Fin.last (m + 1)).succAbove u' = ω.symm (Fin.last (m + 1)) := by
          rw [Fin.succAbove_last]; exact Fin.ext rfl
        rw [hwl, hu_cast, Equiv.apply_symm_apply, val_succAbove] at hs
        have := (ω.deletePos (Fin.last (m + 1)) u').isLt
        simp only [Fin.val_last] at hs
        exact (Fin.ext (show (ω.deletePos (Fin.last (m + 1)) u').val = m by
          split_ifs at hs <;> omega)).symm
      refine ⟨hwl, ?_⟩
      change ω.deletePos (Fin.last (m + 1)) ∈ ((nPattern nWord2143).avoidFinset (m + 1)).filter _
      refine Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr (hav.deletePos (Fin.last (m + 1))),
        by rw [hπ_max]; exact Fin.lt_def.mpr hlt_m, fun j₁ j₂ hj₁ hj₂ ↦ ?_⟩
      rw [hπ_max] at hj₁
      rw [Equiv.Perm.deletePos_lt_iff, Fin.succAbove_last]
      exact hmono _ _ (Fin.lt_def.mpr (show (ω.symm (Fin.last (m + 1))).val < j₁.val from hj₁))
        (Fin.castSucc_lt_castSucc_iff.mpr hj₂)
    · change π ∈ ((nPattern nWord2143).avoidFinset (m + 1)).filter _ at hπ
      rcases Finset.mem_filter.mp hπ with ⟨hav_mem, hk_lt, hmono⟩
      have hav := mem_avoidFinset.mp hav_mem
      let k := π.symm (Fin.last m)
      let ω := Equiv.Perm.insertPosVal (Fin.last (m + 1)) (⟨m, by omega⟩ : Fin (m + 2)) π
      have hω_av := avoids_nWord2143_insertPosVal_last_ge
        (v := ⟨m, by omega⟩) (show m + 1 ≤ m + 1 by omega) hav
      have hwl : ω (Fin.last (m + 1)) = ⟨m, by omega⟩ :=
        Equiv.Perm.insertPosVal_self (Fin.last (m + 1)) ⟨m, by omega⟩ π
      have hwk : ω k.castSucc = Fin.last (m + 1) := by
        have hs := Equiv.Perm.insertPosVal_succAbove (Fin.last (m + 1))
          (⟨m, by omega⟩ : Fin (m + 2)) π k
        rw [Fin.succAbove_last, show π k = Fin.last m from π.apply_symm_apply _] at hs
        exact hs.trans (Fin.succAbove_of_le_castSucc ⟨m, by omega⟩ (Fin.last m) le_rfl)
      have hu : ω.symm (Fin.last (m + 1)) = k.castSucc := ω.symm_apply_eq.mpr hwk.symm
      have hv : ω.symm ⟨m, by omega⟩ = Fin.last (m + 1) := ω.symm_apply_eq.mpr hwl.symm
      have hkv : k.val < m := hk_lt
      have hu_lt : ω.symm (Fin.last (m + 1)) < Fin.last (m + 1) := by
        rw [hu]; exact Fin.lt_def.mpr (show k.val < m + 1 by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr hω_av, hu_lt, ?_⟩,
        by rw [hv]; exact hu_lt, by rw [hu]; exact hkv⟩
      rw [hu]; intro j₁ j₂ hj₁ hj₂
      by_cases hj2_last : j₂ = Fin.last (m + 1)
      · subst hj2_last; rw [hwl]
        have := (ω j₁).isLt
        have hn1 := val_ne_of_symm_val_ne ω (Fin.last (m + 1)) j₁
          (by rw [hu]; exact Fin.val_ne_of_ne (ne_of_lt hj₁))
        have hn2 := val_ne_of_symm_val_ne ω ⟨m, by omega⟩ j₁
          (by rw [hv]; exact Fin.val_ne_of_ne (ne_of_gt hj₂))
        change (ω j₁).val ≠ m + 1 at hn1; change (ω j₁).val ≠ m at hn2
        exact Fin.lt_def.mpr (show (ω j₁).val < m by omega)
      · obtain ⟨j₁', rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (hj₂.trans_le (Fin.le_last _)))
        obtain ⟨j₂', rfl⟩ := Fin.exists_succAbove_eq hj2_last
        rw [Equiv.Perm.insertPosVal_succAbove, Equiv.Perm.insertPosVal_succAbove]
        refine (Fin.strictMono_succAbove ⟨m, by omega⟩) (hmono j₁' j₂' ?_
          ((Fin.strictMono_succAbove (Fin.last (m + 1))).lt_iff_lt.mp hj₂))
        rw [Fin.succAbove_last] at hj₁; exact Fin.castSucc_lt_castSucc_iff.mp hj₁
  have hC : C.card = avoidC2143Count (m + 2) := by
    rw [avoidC2143Count_def]
    congr 1
  omega

/-- Length-two base case `c(2) = 1` for `avoidC2143Count`. -/
@[simp, grind =] theorem avoidC2143Count_two : avoidC2143Count 2 = 1 := by
  rw [avoidC2143Count_rec (by decide)]; simp

private lemma avoidC2143Count_succ_eq (m : ℕ) :
    (avoidC2143Count (m + 1) : ℤ) =
      ((nPattern nWord2143).avoidCount (m + 1) : ℤ) -
        2 * ((nPattern nWord2143).avoidCount m : ℤ) + 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hc : (avoidC2143Count (k + 2) : ℤ) =
        2 * (avoidC2143Count (k + 1) : ℤ) + ((nPattern nWord2143).avoidCount k : ℤ) := by
      simpa [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] using
        (by exact_mod_cast avoidC2143Count_rec (n := k + 2) (by omega) :
          (avoidC2143Count (k + 2) : ℤ) = _)
    have ha := avoidCount_nWord2143_eq_aac (n := k + 2) (by omega)
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at ha
    linarith

/-- Exact formula `c(n) = a(n) - 2 a(n - 1) + 1` (`n ≥ 1`) relating `avoidC2143Count` to
`avoidCount` for `nPattern nWord2143`. -/
theorem avoidC2143Count_eq_avoidCount {n : ℕ} (hn : 1 ≤ n) :
    (avoidC2143Count n : ℤ) =
      ((nPattern nWord2143).avoidCount n : ℤ) -
        2 * ((nPattern nWord2143).avoidCount (n - 1) : ℤ) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm 1 m] using avoidC2143Count_succ_eq m

/-- Linear avoidance recurrence `a(n) = 4 a(n - 1) - 3 a(n - 2) + 1` (`n ≥ 2`) for the
N-pattern `nPattern nWord2143`. -/
theorem avoidCount_nWord2143_rec {n : ℕ} (hn : 2 ≤ n) :
    ((nPattern nWord2143).avoidCount n : ℤ) =
      4 * ((nPattern nWord2143).avoidCount (n - 1) : ℤ) -
        3 * ((nPattern nWord2143).avoidCount (n - 2) : ℤ) + 1 := by
  have ha := avoidCount_nWord2143_eq_aac hn
  have hc := avoidC2143Count_eq_avoidCount (n := n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at hc
  linarith

/-- Closed-form avoidance count `a(n) = (3 ^ n + 3 - 2 * n) / 4` for `nPattern nWord2143`. -/
theorem avoidCount_nWord2143 (n : ℕ) :
    (nPattern nWord2143).avoidCount n = (3 ^ n + 3 - 2 * n) / 4 :=
  avoidCount_classOne (avoidCount_nPattern_one nWord2143) (fun _ hk ↦ avoidCount_nWord2143_rec hk) n

/-- Rational closed-form avoidance count `a(n) = (3 ^ n - 2 * n + 3) / 4` for
`nPattern nWord2143`. -/
theorem avoidCount_nWord2143_rat (n : ℕ) :
    ((nPattern nWord2143).avoidCount n : ℚ) = ((3 : ℚ) ^ n - 2 * (n : ℚ) + 3) / 4 :=
  avoidCount_classOne_rat (avoidCount_nPattern_one nWord2143)
    (fun _ hk ↦ avoidCount_nWord2143_rec hk) n

/-- Polynomial ordinary generating function identity
`(1 - 3 X) (1 - X)^2 A(X) = (1 - 2 X)^2` for `nPattern nWord2143`. -/
theorem mul_avoidOgf_nWord2143 :
    (1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2 * (nPattern nWord2143).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 :=
  mul_avoidOgf_classOne (avoidCount_nPattern_one nWord2143) (fun _ hk ↦ avoidCount_nWord2143_rec hk)

/-- Rational ordinary generating function `A(X) = (1 - 2 X)^2 * ((1 - 3 X) (1 - X)^2)⁻¹` for
`nPattern nWord2143`. -/
theorem avoidOgf_nWord2143 :
    (nPattern nWord2143).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 * ((1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2)⁻¹ :=
  avoidOgf_classOne (avoidCount_nPattern_one nWord2143) (fun _ hk ↦ avoidCount_nWord2143_rec hk)

/-- Non-trivial Wilf-equivalence between `nPattern nWord2143` and `nPattern nWord2134`. -/
theorem isWilfEquivalent_nWord2143_nWord2134 :
    (nPattern nWord2143).IsWilfEquivalent (nPattern nWord2134) := by
  rw [isWilfEquivalent_def]
  intro n
  rw [avoidCount_nWord2143, avoidCount_nWord2134]

/-- Every N-word in the dihedral orbit `{2143, 3412}` of `nWord2143` defines an N-pattern
Wilf-equivalent to `nPattern nWord2134`. -/
theorem isWilfEquivalent_of_mem_nWordOrbit_nWord2143 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord2143, nWord3412} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).IsWilfEquivalent (nPattern nWord2134) := by
  rw [← nWordOrbit_tableOne_rows.2.1] at hw
  exact (isWilfEquivalent_of_mem_nWordOrbit hw).trans isWilfEquivalent_nWord2143_nWord2134

/-- Closed-form avoidance count `(3 ^ n + 3 - 2 * n) / 4` for every N-word in `{2143, 3412}`. -/
theorem avoidCount_of_mem_nWordOrbit_nWord2143 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord2143, nWord3412} : Finset (Equiv.Perm (Fin 4)))) (n : ℕ) :
    (nPattern w).avoidCount n = (3 ^ n + 3 - 2 * n) / 4 := by
  rw [(isWilfEquivalent_def _ _).mp (isWilfEquivalent_of_mem_nWordOrbit_nWord2143 hw) n,
    avoidCount_nWord2134]

/-- Rational ordinary generating function `(1 - 2 X)^2 * ((1 - 3 X) (1 - X)^2)⁻¹` for every
N-word in `{2143, 3412}`. -/
theorem avoidOgf_of_mem_nWordOrbit_nWord2143 {w : Equiv.Perm (Fin 4)}
    (hw : w ∈ ({nWord2143, nWord3412} : Finset (Equiv.Perm (Fin 4)))) :
    (nPattern w).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 * ((1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2)⁻¹ := by
  rw [(isWilfEquivalent_iff_avoidOgf_eq _ _).mp
    (isWilfEquivalent_of_mem_nWordOrbit_nWord2143 hw), avoidOgf_nWord2134]

end Pattern2143

end Papers.arxiv_2204_08936
