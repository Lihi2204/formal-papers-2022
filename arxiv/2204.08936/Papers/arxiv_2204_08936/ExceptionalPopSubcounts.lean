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

public import Papers.arxiv_2204_08936.ExceptionalPopDefs

import Mathlib.Tactic.Ring

/-!
# Exceptional Length-5 Complete Bipartite POPs: Deletion Equivalences and Sub-count Identities

Deletion-insertion bijections and combinatorial sub-count identities for permutations avoiding
the exceptional length-`5` complete bipartite POP `exceptionalPop14`, proving `f(n) = a(n) -
a(n - 1)`, `a(n) = 2 * (a(n - 1) + c(n) + d(n) + e(n))`, and `c(n) = f(n - 1) = a(n - 1) -
a(n - 2)` from Section 2 of Sergey Kitaev and Artem Pyatkin, *On permutations avoiding partially
ordered patterns defined by bipartite graphs* (`arXiv:2204.08936`,
`main.tex`), formalized under standard Lean axioms.

## Main declarations

- `val_succAbove_eq`, `card_filter_deleteVal_eq`, `contains_deleteVal_of_ne`,
  `avoids_deleteVal_last_pos`, `avoids_deleteVal_of_gap_two_adj`,
  `not_avoids_of_gap_ge_three`, `not_avoids_of_j_lt_sub_three`,
  `not_avoids_of_j_between`: deletion-insertion equivalence lemmas and forbidden gap configurations.
- `avoidCount_add_exceptionalCombF`, `exceptionalCombF_eq`,
  `avoidCount_exceptionalPop14_eq_two_mul`, `exceptionalCombC_eq_exceptionalCombF`,
  `exceptionalCombC_eq`: partition, doubling, and `c(n) = a(n - 1) - a(n - 2)` identities.

## Source correspondence

Section 2 of `main.tex` (`arXiv:2204.08936`), lines 318–355.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section DeletionEquivalences

/-- Value of `q.succAbove x` as an explicit branch on `x.val < q.val`. -/
theorem val_succAbove_eq {m : ℕ} (q : Fin (m + 1)) (x : Fin m) :
    (q.succAbove x).val = if x.val < q.val then x.val else x.val + 1 := by
  by_cases h : x.castSucc < q
  · rw [Fin.succAbove_of_castSucc_lt q x h]; have hv : x.val < q.val := h; split_ifs; rfl
  · rw [Fin.succAbove_of_le_castSucc q x (not_lt.mp h)]
    have hv : ¬ x.val < q.val := h; split_ifs; rfl

/-- Cardinality-preserving bijection via `deleteVal v` and `insertPosVal (g π) v` on
`exceptionalPop14`-avoiding permutations. -/
theorem card_filter_deleteVal_eq {m : ℕ} (v : Fin (m + 1))
    (P : Equiv.Perm (Fin (m + 1)) → Prop) [DecidablePred P]
    (R : Equiv.Perm (Fin m) → Prop) [DecidablePred R] (g : Equiv.Perm (Fin m) → Fin (m + 1))
    (hfwd : ∀ ω : Equiv.Perm (Fin (m + 1)), ω.AvoidsPosetPattern exceptionalPop14 → P ω →
      R (ω.deleteVal v) ∧ ω.symm v = g (ω.deleteVal v))
    (hback : ∀ π : Equiv.Perm (Fin m), π.AvoidsPosetPattern exceptionalPop14 → R π →
      (Equiv.Perm.insertPosVal (g π) v π).AvoidsPosetPattern exceptionalPop14 ∧
        P (Equiv.Perm.insertPosVal (g π) v π)) :
    ((exceptionalPop14.avoidFinset (m + 1)).filter P).card =
      ((exceptionalPop14.avoidFinset m).filter R).card := by
  refine Finset.card_bij (fun ω _ ↦ ω.deleteVal v)
    (fun ω hω ↦ by rw [Finset.mem_filter, mem_avoidFinset] at hω ⊢
                   exact ⟨hω.1.deleteVal v, (hfwd ω hω.1 hω.2).1⟩)
    (fun ω₁ hω₁ ω₂ hω₂ h ↦ ?_) (fun π hπ ↦ ?_)
  · rw [Finset.mem_filter, mem_avoidFinset] at hω₁ hω₂
    have hsymm : ω₁.symm v = ω₂.symm v := by
      rw [(hfwd ω₁ hω₁.1 hω₁.2).2, h, ← (hfwd ω₂ hω₂.1 hω₂.2).2]
    calc ω₁ = Equiv.Perm.insertPosVal (ω₁.symm v) v (ω₁.deleteVal v) :=
          (Equiv.Perm.insertPosVal_deleteVal ω₁ v).symm
      _ = Equiv.Perm.insertPosVal (ω₂.symm v) v (ω₂.deleteVal v) := by rw [hsymm, h]
      _ = ω₂ := Equiv.Perm.insertPosVal_deleteVal ω₂ v
  · rw [Finset.mem_filter, mem_avoidFinset] at hπ; obtain ⟨hav, hP⟩ := hback π hπ.1 hπ.2
    exact ⟨Equiv.Perm.insertPosVal (g π) v π,
      Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr hav, hP⟩,
      Equiv.Perm.deleteVal_insertPosVal (g π) v π⟩

/-- Any occurrence of `exceptionalPop14` avoiding position `ω.symm v` survives deletion of `v`. -/
theorem contains_deleteVal_of_ne {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    {v i₀ i₁ i₂ i₃ i₄ : Fin (m + 1)} (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃)
    (h34 : i₃ < i₄) (h10 : ω i₁ < ω i₀) (h20 : ω i₂ < ω i₀) (h40 : ω i₄ < ω i₀)
    (h13 : ω i₁ < ω i₃) (h23v : ω i₂ < ω i₃) (h43 : ω i₄ < ω i₃) (hn0 : i₀ ≠ ω.symm v)
    (hn1 : i₁ ≠ ω.symm v) (hn2 : i₂ ≠ ω.symm v) (hn3 : i₃ ≠ ω.symm v) (hn4 : i₄ ≠ ω.symm v) :
    (ω.deleteVal v).ContainsPosetPattern exceptionalPop14 := by
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hn0
  obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq hn1
  obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq hn2
  obtain ⟨j₃, hj₃⟩ := Fin.exists_succAbove_eq hn3
  obtain ⟨j₄, hj₄⟩ := Fin.exists_succAbove_eq hn4
  have hsm := Fin.strictMono_succAbove (ω.symm v)
  rw [containsPosetPattern_exceptionalPop14_iff]
  refine ⟨j₀, j₁, j₂, j₃, j₄,
    hsm.lt_iff_lt.mp (hj₀.symm ▸ hj₁.symm ▸ h01), hsm.lt_iff_lt.mp (hj₁.symm ▸ hj₂.symm ▸ h12),
    hsm.lt_iff_lt.mp (hj₂.symm ▸ hj₃.symm ▸ h23), hsm.lt_iff_lt.mp (hj₃.symm ▸ hj₄.symm ▸ h34),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [Equiv.Perm.deleteVal_lt_iff]; simpa only [hj₀, hj₁, hj₂, hj₃, hj₄]

/-- Appending the maximum value `Fin.last m` at the end preserves `exceptionalPop14`-avoidance. -/
theorem avoids_deleteVal_last_pos {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    (hlast : ω (Fin.last m) = Fin.last m)
    (hav : (ω.deleteVal (Fin.last m)).AvoidsPosetPattern exceptionalPop14) :
    ω.AvoidsPosetPattern exceptionalPop14 := by
  rw [Equiv.Perm.avoidsPosetPattern_iff] at hav ⊢
  intro hc; apply hav; rw [containsPosetPattern_exceptionalPop14_iff] at hc
  rcases hc with ⟨i₀, i₁, i₂, i₃, i₄, h01, h12, h23, h34, h10, h20, h40, h13, h23v, h43⟩
  have hsymm : ω.symm (Fin.last m) = Fin.last m := ω.symm_apply_eq.mpr hlast.symm
  have hi4_lt : ω i₄ < Fin.last m := lt_of_lt_of_le h40 (Fin.le_last _)
  have hn4 : i₄ ≠ ω.symm (Fin.last m) := fun heq ↦
    lt_irrefl _ ((hsymm ▸ heq) ▸ hlast ▸ hi4_lt)
  have hi3_lt : i₃ < Fin.last m := lt_of_lt_of_le h34 (Fin.le_last _)
  have hi2_lt : i₂ < Fin.last m := lt_trans h23 hi3_lt
  have hi1_lt : i₁ < Fin.last m := lt_trans h12 hi2_lt
  exact contains_deleteVal_of_ne h01 h12 h23 h34 h10 h20 h40 h13 h23v h43
    (by rw [hsymm]; exact ne_of_lt (lt_trans h01 hi1_lt)) (by rw [hsymm]; exact ne_of_lt hi1_lt)
    (by rw [hsymm]; exact ne_of_lt hi2_lt) (by rw [hsymm]; exact ne_of_lt hi3_lt) hn4

/-- Deleting value `v` adjacent in position to a dominating replacement `q'` preserves
`exceptionalPop14`-avoidance. -/
theorem avoids_deleteVal_of_adj_rep {m : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    {v q' : Fin (m + 1)} (hadj : q'.val + 1 = (ω.symm v).val ∨ (ω.symm v).val + 1 = q'.val)
    (hdom : ∀ i₀ i₁ i₂ i₃ i₄ : Fin (m + 1), i₀ < i₁ → i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
      ω i₁ < ω i₀ → ω i₂ < ω i₀ → ω i₄ < ω i₀ → ω i₁ < ω i₃ → ω i₂ < ω i₃ → ω i₄ < ω i₃ →
      (ω i₁ < v ∧ ω i₁ < ω q') ∧ (ω i₂ < v ∧ ω i₂ < ω q') ∧ (ω i₄ < v ∧ ω i₄ < ω q'))
    (hav : (ω.deleteVal v).AvoidsPosetPattern exceptionalPop14) :
    ω.AvoidsPosetPattern exceptionalPop14 := by
  rw [Equiv.Perm.avoidsPosetPattern_iff] at hav ⊢
  intro hc; apply hav; rw [containsPosetPattern_exceptionalPop14_iff] at hc
  rcases hc with ⟨i₀, i₁, i₂, i₃, i₄, h01, h12, h23, h34, h10, h20, h40, h13, h23v, h43⟩
  obtain ⟨⟨h1v, h1q'⟩, ⟨h2v, h2q'⟩, ⟨h4v, h4q'⟩⟩ :=
    hdom i₀ i₁ i₂ i₃ i₄ h01 h12 h23 h34 h10 h20 h40 h13 h23v h43
  let q := ω.symm v; have hqv : ω q = v := ω.apply_symm_apply v
  have hn1 : i₁ ≠ q := fun h ↦ lt_irrefl v (by rwa [h, hqv] at h1v)
  have hn2 : i₂ ≠ q := fun h ↦ lt_irrefl v (by rwa [h, hqv] at h2v)
  have hn4 : i₄ ≠ q := fun h ↦ lt_irrefl v (by rwa [h, hqv] at h4v)
  have hn1' : i₁ ≠ q' := fun h ↦ lt_irrefl (ω q') (by rwa [h] at h1q')
  have hn2' : i₂ ≠ q' := fun h ↦ lt_irrefl (ω q') (by rwa [h] at h2q')
  have hn4' : i₄ ≠ q' := fun h ↦ lt_irrefl (ω q') (by rwa [h] at h4q')
  have hq_ne : q' ≠ q := Fin.ne_of_val_ne (by omega)
  by_cases hn0 : i₀ = q
  · have hq'1 : q' < i₁ := Fin.lt_def.mpr (by
      have := Fin.val_ne_of_ne hn1'; have : q.val < i₁.val := hn0 ▸ h01; omega)
    have hn3 : i₃ ≠ q := Fin.ne_of_val_ne (by
      have : i₀.val < i₁.val := h01; have : i₁.val < i₂.val := h12
      have : i₂.val < i₃.val := h23; have := congrArg Fin.val hn0; omega)
    exact contains_deleteVal_of_ne hq'1 h12 h23 h34 h1q' h2q' h4q' h13 h23v h43
      hq_ne hn1 hn2 hn3 hn4
  · by_cases hn3 : i₃ = q
    · have h2q'_pos : i₂ < q' := Fin.lt_def.mpr (by
        have := Fin.val_ne_of_ne hn2'; have : i₂.val < q.val := hn3 ▸ h23; omega)
      have hq'4 : q' < i₄ := Fin.lt_def.mpr (by
        have := Fin.val_ne_of_ne hn4'; have : q.val < i₄.val := hn3 ▸ h34; omega)
      exact contains_deleteVal_of_ne h01 h12 h2q'_pos hq'4 h10 h20 h40 h1q' h2q' h4q'
        hn0 hn1 hn2 hq_ne hn4
    · exact contains_deleteVal_of_ne h01 h12 h23 h34 h10 h20 h40 h13 h23v h43
        hn0 hn1 hn2 hn3 hn4

/-- Inserting `Fin.last m` adjacent to `m - 1` preserves `exceptionalPop14`-avoidance. -/
theorem avoids_deleteVal_last_of_adj {m : ℕ} (hm : 1 ≤ m) {ω : Equiv.Perm (Fin (m + 1))}
    (hadj : (ω.symm ⟨m - 1, by omega⟩).val + 1 = (ω.symm (Fin.last m)).val ∨
      (ω.symm (Fin.last m)).val + 1 = (ω.symm ⟨m - 1, by omega⟩).val)
    (hav : (ω.deleteVal (Fin.last m)).AvoidsPosetPattern exceptionalPop14) :
    ω.AvoidsPosetPattern exceptionalPop14 := by
  refine avoids_deleteVal_of_adj_rep hadj (fun i₀ i₁ i₂ i₃ i₄ h01 h12 h23 _ h10 h20 h40 h13
      h23v h43 ↦ ?_) hav
  have hne := Fin.val_ne_of_ne (ω.injective.ne (ne_of_lt (lt_trans (lt_trans h01 h12) h23)))
  have hdom1 : ∀ x : Fin (m + 1), x < ω i₀ → x < ω i₃ →
      x < Fin.last m ∧ x < ω (ω.symm ⟨m - 1, by omega⟩) := fun x hx0 hx3 ↦ by
    rw [ω.apply_symm_apply]; have := (ω i₀).isLt; have := (ω i₃).isLt
    exact ⟨Fin.lt_def.mpr (by change x.val < m; omega),
      Fin.lt_def.mpr (by change x.val < m - 1; omega)⟩
  exact ⟨hdom1 _ h10 h13, hdom1 _ h20 h23v, hdom1 _ h40 h43⟩

/-- When `m - 1` and `m` are at distance `2`, any value below both `ω i₀` and `ω i₃` in an
occurrence of `exceptionalPop14` must be `< m - 2`. -/
theorem lt_sub_two_of_gap_two {m : ℕ} (hm : 2 ≤ m) {ω : Equiv.Perm (Fin (m + 1))}
    (hgap : (ω.symm ⟨m - 1, by omega⟩).val + 2 = (ω.symm ⟨m, by omega⟩).val)
    {i₀ i₁ i₂ i₃ i₄ b : Fin (m + 1)} (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃)
    (_ : i₃ < i₄) (hb0 : ω b < ω i₀) (hb3 : ω b < ω i₃) : (ω b).val < m - 2 := by
  let v₂ : Fin (m + 1) := ⟨m - 1, by omega⟩; let v₁ : Fin (m + 1) := ⟨m, by omega⟩
  have hne := Fin.val_ne_of_ne (ω.injective.ne (ne_of_lt (lt_trans (lt_trans h01 h12) h23)))
  have hnot_both : ¬ (m - 1 ≤ (ω i₀).val ∧ m - 1 ≤ (ω i₃).val) := fun ⟨h0, h3⟩ ↦ by
    have := (ω i₀).isLt; have := (ω i₃).isLt
    have hi03 : i₀.val + 3 ≤ i₃.val := by
      have : i₀.val < i₁.val := h01; have : i₁.val < i₂.val := h12
      have : i₂.val < i₃.val := h23; omega
    by_cases h0eq : (ω i₀).val = m - 1
    · have hs0 : i₀ = ω.symm v₂ := ω.eq_symm_apply.mpr (Fin.ext h0eq)
      have hs3 : i₃ = ω.symm v₁ := ω.eq_symm_apply.mpr (Fin.ext (by dsimp [v₁]; omega))
      have : i₀.val + 2 = i₃.val := hs0 ▸ hs3 ▸ hgap; omega
    · have hs0 : i₀ = ω.symm v₁ := ω.eq_symm_apply.mpr (Fin.ext (by dsimp [v₁]; omega))
      have hs3 : i₃ = ω.symm v₂ := ω.eq_symm_apply.mpr (Fin.ext (by dsimp [v₂]; omega))
      have : i₃.val + 2 = i₀.val := hs0 ▸ hs3 ▸ hgap; omega
  have : (ω b).val < (ω i₀).val := hb0; have : (ω b).val < (ω i₃).val := hb3; omega

/-- Placing `m - 2` at the last position when `m - 1` and `m` are at gap `2` preserves
`exceptionalPop14`-avoidance. -/
theorem avoids_deleteVal_v3_last_of_gap_two {m : ℕ} (hm : 2 ≤ m)
    {ω : Equiv.Perm (Fin (m + 1))}
    (hgap : (ω.symm ⟨m - 1, by omega⟩).val + 2 = (ω.symm ⟨m, by omega⟩).val)
    (hlast : ω.symm ⟨m - 2, by omega⟩ = Fin.last m)
    (hav : (ω.deleteVal ⟨m - 2, by omega⟩).AvoidsPosetPattern exceptionalPop14) :
    ω.AvoidsPosetPattern exceptionalPop14 := by
  let v₃ : Fin (m + 1) := ⟨m - 2, by omega⟩
  rw [Equiv.Perm.avoidsPosetPattern_iff] at hav ⊢
  intro hc; apply hav; rw [containsPosetPattern_exceptionalPop14_iff] at hc
  rcases hc with ⟨i₀, i₁, i₂, i₃, i₄, h01, h12, h23, h34, h10, h20, h40, h13, h23v, h43⟩
  have h4v : (ω i₄).val < m - 2 := lt_sub_two_of_gap_two hm hgap h01 h12 h23 h34 h40 h43
  have hn4 : i₄ ≠ ω.symm v₃ := fun h ↦ by
    have : (ω i₄).val = m - 2 := congrArg Fin.val (ω.eq_symm_apply.mp h); omega
  have hi3_lt : i₃ < Fin.last m := lt_of_lt_of_le h34 (Fin.le_last _)
  have hi2_lt : i₂ < Fin.last m := lt_trans h23 hi3_lt
  have hi1_lt : i₁ < Fin.last m := lt_trans h12 hi2_lt
  exact contains_deleteVal_of_ne h01 h12 h23 h34 h10 h20 h40 h13 h23v h43
    (by rw [hlast]; exact ne_of_lt (lt_trans h01 hi1_lt)) (by rw [hlast]; exact ne_of_lt hi1_lt)
    (by rw [hlast]; exact ne_of_lt hi2_lt) (by rw [hlast]; exact ne_of_lt hi3_lt) hn4

/-- Deleting `v ≥ m - 2` adjacent to `q'` with `ω q' ≥ m - 2` when `m - 1` and `m` are at gap
`2` preserves `exceptionalPop14`-avoidance. -/
theorem avoids_deleteVal_of_gap_two_adj {m : ℕ} (hm : 2 ≤ m) {ω : Equiv.Perm (Fin (m + 1))}
    (hgap : (ω.symm ⟨m - 1, by omega⟩).val + 2 = (ω.symm ⟨m, by omega⟩).val)
    {v q' : Fin (m + 1)} (hv : m - 2 ≤ v.val) (hq' : m - 2 ≤ (ω q').val)
    (hadj : q'.val + 1 = (ω.symm v).val ∨ (ω.symm v).val + 1 = q'.val)
    (hav : (ω.deleteVal v).AvoidsPosetPattern exceptionalPop14) :
    ω.AvoidsPosetPattern exceptionalPop14 := by
  refine avoids_deleteVal_of_adj_rep hadj (fun i₀ i₁ i₂ i₃ i₄ h01 h12 h23 h34 h10 h20 h40 h13
      h23v h43 ↦ ?_) hav
  have h1 := lt_sub_two_of_gap_two hm hgap h01 h12 h23 h34 h10 h13
  have h2 := lt_sub_two_of_gap_two hm hgap h01 h12 h23 h34 h20 h23v
  have h4 := lt_sub_two_of_gap_two hm hgap h01 h12 h23 h34 h40 h43
  exact ⟨⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩,
    ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩,
    ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩⟩

/-- Any index distinct from the positions of `n - 3`, `n - 2`, and `n - 1` has value `< n - 3`.
-/
theorem val_lt_sub_three_of_ne {n : ℕ} (hn : 4 ≤ n) (ω : Equiv.Perm (Fin n)) (b : Fin n)
    (hb3 : b.val ≠ (ω.symm ⟨n - 3, by omega⟩).val) (hb2 : b.val ≠ (ω.symm ⟨n - 2, by omega⟩).val)
    (hb1 : b.val ≠ (ω.symm ⟨n - 1, by omega⟩).val) : (ω b).val < n - 3 := by
  have h3 : (ω b).val ≠ n - 3 := Fin.val_ne_of_ne fun h ↦
    Fin.ne_of_val_ne hb3 (ω.symm_apply_eq.mpr h.symm).symm
  have h2 : (ω b).val ≠ n - 2 := Fin.val_ne_of_ne fun h ↦
    Fin.ne_of_val_ne hb2 (ω.symm_apply_eq.mpr h.symm).symm
  have h1 : (ω b).val ≠ n - 1 := Fin.val_ne_of_ne fun h ↦
    Fin.ne_of_val_ne hb1 (ω.symm_apply_eq.mpr h.symm).symm
  have := (ω b).isLt; omega

/-- In an `exceptionalPop14`-avoiding permutation with `n - 1` not at the end, `n - 2` cannot
precede `n - 1` by distance `≥ 3`. -/
theorem not_avoids_of_gap_ge_three {n : ℕ} (hn : 2 ≤ n) {ω : Equiv.Perm (Fin n)}
    (hav : ω.AvoidsPosetPattern exceptionalPop14)
    (hgap : (ω.symm ⟨n - 2, by omega⟩).val + 3 ≤ (ω.symm ⟨n - 1, by omega⟩).val)
    (hlt : (ω.symm ⟨n - 1, by omega⟩).val < n - 1) : False := by
  let v₂ : Fin n := ⟨n - 2, by omega⟩; let v₁ : Fin n := ⟨n - 1, by omega⟩
  let q₂ := ω.symm v₂; let q₁ := ω.symm v₁
  change q₂.val + 3 ≤ q₁.val at hgap; change q₁.val < n - 1 at hlt
  let i₁ : Fin n := ⟨q₂.val + 1, by omega⟩; let i₂ : Fin n := ⟨q₂.val + 2, by omega⟩
  let i₄ : Fin n := ⟨n - 1, by omega⟩
  have hlt_top : ∀ b : Fin n, b ≠ q₂ → b ≠ q₁ → ω b < ω q₂ ∧ ω b < ω q₁ := fun b hb2 hb1 ↦ by
    have h2 : (ω b).val ≠ n - 2 := Fin.val_ne_of_ne fun h ↦ hb2 (ω.symm_apply_eq.mpr h.symm).symm
    have h1 : (ω b).val ≠ n - 1 := Fin.val_ne_of_ne fun h ↦ hb1 (ω.symm_apply_eq.mpr h.symm).symm
    have := (ω b).isLt; rw [ω.apply_symm_apply, ω.apply_symm_apply]
    exact ⟨Fin.lt_def.mpr (by dsimp [v₂]; omega), Fin.lt_def.mpr (by dsimp [v₁]; omega)⟩
  obtain ⟨h10, h13⟩ := hlt_top i₁ (Fin.ne_of_val_ne (by dsimp [i₁]; omega))
    (Fin.ne_of_val_ne (by dsimp [i₁]; omega))
  obtain ⟨h20, h23v⟩ := hlt_top i₂ (Fin.ne_of_val_ne (by dsimp [i₂]; omega))
    (Fin.ne_of_val_ne (by dsimp [i₂]; omega))
  obtain ⟨h40, h43⟩ := hlt_top i₄ (Fin.ne_of_val_ne (by dsimp [i₄]; omega))
    (Fin.ne_of_val_ne (by dsimp [i₄]; omega))
  exact avoidsPosetPattern_exceptionalPop14_iff ω |>.mp hav q₂ i₁ i₂ q₁ i₄
    (Fin.lt_def.mpr (by dsimp [i₁]; omega)) (Fin.lt_def.mpr (by dsimp [i₁, i₂]; omega))
    (Fin.lt_def.mpr (by dsimp [i₂]; omega)) (Fin.lt_def.mpr (by dsimp [i₄]; omega))
    ⟨h10, h20, h40, h13, h23v, h43⟩

/-- In an `exceptionalPop14`-avoiding permutation with `n - 2` and `n - 1` at gap `2` and `n - 1`
not at the end, `n - 3` cannot appear `≥ 4` steps before `n - 1`. -/
theorem not_avoids_of_j_lt_sub_three {n : ℕ} (hn : 4 ≤ n) {ω : Equiv.Perm (Fin n)}
    (hav : ω.AvoidsPosetPattern exceptionalPop14)
    (hgap : (ω.symm ⟨n - 2, by omega⟩).val + 2 = (ω.symm ⟨n - 1, by omega⟩).val)
    (hq1 : (ω.symm ⟨n - 1, by omega⟩).val < n - 1)
    (hj : (ω.symm ⟨n - 3, by omega⟩).val + 4 ≤ (ω.symm ⟨n - 1, by omega⟩).val) : False := by
  let q₃ := ω.symm ⟨n - 3, by omega⟩; let q₁ := ω.symm ⟨n - 1, by omega⟩
  let i₁ : Fin n := ⟨q₃.val + 1, by omega⟩; let i₂ : Fin n := ⟨q₁.val - 1, by omega⟩
  let i₄ : Fin n := ⟨q₁.val + 1, by omega⟩
  have h1 := val_lt_sub_three_of_ne hn ω i₁ (by dsimp [i₁, q₃]; omega) (by dsimp [i₁, q₃]; omega)
    (by dsimp [i₁, q₃]; omega)
  have h2 := val_lt_sub_three_of_ne hn ω i₂ (by dsimp [i₂, q₁]; omega) (by dsimp [i₂, q₁]; omega)
    (by dsimp [i₂, q₁]; omega)
  have h4 := val_lt_sub_three_of_ne hn ω i₄ (by dsimp [i₄, q₁]; omega) (by dsimp [i₄, q₁]; omega)
    (by dsimp [i₄, q₁]; omega)
  apply avoidsPosetPattern_exceptionalPop14_iff ω |>.mp hav q₃ i₁ i₂ q₁ i₄
    (Fin.lt_def.mpr (by dsimp [i₁, q₃]; omega)) (Fin.lt_def.mpr (by dsimp [i₁, i₂, q₃, q₁]; omega))
    (Fin.lt_def.mpr (by dsimp [i₂, q₁]; omega)) (Fin.lt_def.mpr (by dsimp [i₄, q₁]; omega))
  simp only [q₃, q₁, ω.apply_symm_apply]
  exact ⟨Fin.lt_def.mpr h1, Fin.lt_def.mpr h2, Fin.lt_def.mpr h4,
    Fin.lt_def.mpr (by change (ω i₁).val < n - 1; omega),
    Fin.lt_def.mpr (by change (ω i₂).val < n - 1; omega),
    Fin.lt_def.mpr (by change (ω i₄).val < n - 1; omega)⟩

/-- In an `exceptionalPop14`-avoiding permutation with `n - 2` and `n - 1` at gap `2`, `n - 3`
cannot appear strictly between `pos(n - 1) + 1` and `n - 1`. -/
theorem not_avoids_of_j_between {n : ℕ} (hn : 5 ≤ n) {ω : Equiv.Perm (Fin n)}
    (hav : ω.AvoidsPosetPattern exceptionalPop14)
    (hgap : (ω.symm ⟨n - 2, by omega⟩).val + 2 = (ω.symm ⟨n - 1, by omega⟩).val)
    (hlo : (ω.symm ⟨n - 1, by omega⟩).val + 2 ≤ (ω.symm ⟨n - 3, by omega⟩).val)
    (hhi : (ω.symm ⟨n - 3, by omega⟩).val < n - 1) : False := by
  let q₃ := ω.symm ⟨n - 3, by omega⟩; let q₂ := ω.symm ⟨n - 2, by omega⟩
  let q₁ := ω.symm ⟨n - 1, by omega⟩
  let i₁ : Fin n := ⟨q₁.val - 1, by omega⟩; let i₂ : Fin n := ⟨q₁.val + 1, by omega⟩
  let i₄ : Fin n := ⟨q₃.val + 1, by omega⟩
  have h1 := val_lt_sub_three_of_ne (by omega) ω i₁ (by dsimp [i₁, q₁]; omega)
    (by dsimp [i₁, q₁]; omega) (by dsimp [i₁, q₁]; omega)
  have h2 := val_lt_sub_three_of_ne (by omega) ω i₂ (by dsimp [i₂, q₁]; omega)
    (by dsimp [i₂, q₁]; omega) (by dsimp [i₂, q₁]; omega)
  have h4 := val_lt_sub_three_of_ne (by omega) ω i₄ (by dsimp [i₄, q₃]; omega)
    (by dsimp [i₄, q₃]; omega) (by dsimp [i₄, q₃]; omega)
  apply avoidsPosetPattern_exceptionalPop14_iff ω |>.mp hav q₂ i₁ i₂ q₃ i₄
    (Fin.lt_def.mpr (by dsimp [i₁, q₂, q₁]; omega)) (Fin.lt_def.mpr (by dsimp [i₁, i₂, q₁]; omega))
    (Fin.lt_def.mpr (by dsimp [i₂, q₁, q₃]; omega)) (Fin.lt_def.mpr (by dsimp [i₄, q₃]; omega))
  simp only [q₂, q₃, ω.apply_symm_apply]
  exact ⟨Fin.lt_def.mpr (by change (ω i₁).val < n - 2; omega),
    Fin.lt_def.mpr (by change (ω i₂).val < n - 2; omega),
    Fin.lt_def.mpr (by change (ω i₄).val < n - 2; omega),
    Fin.lt_def.mpr h1, Fin.lt_def.mpr h2, Fin.lt_def.mpr h4⟩

end DeletionEquivalences

section SubcountIdentities

/-- Count of `exceptionalPop14`-avoiding `(m + 1)`-permutations fixing `m` equals `a(m)`. -/
theorem card_avoidFinset_last_eq (m : ℕ) :
    ((exceptionalPop14.avoidFinset (m + 1)).filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
      ω (Fin.last m) = Fin.last m).card = exceptionalPop14.avoidCount m := by
  rw [avoidCount_def]
  have h := card_filter_deleteVal_eq (Fin.last m)
    (fun ω ↦ ω (Fin.last m) = Fin.last m) (fun _ ↦ True) (fun _ ↦ Fin.last m)
    (fun ω _ hω ↦ ⟨trivial, ω.symm_apply_eq.mpr hω.symm⟩)
    (fun π hπ _ ↦ by
      have hself := Equiv.Perm.insertPosVal_self (Fin.last m) (Fin.last m) π
      exact ⟨avoids_deleteVal_last_pos hself
        ((Equiv.Perm.deleteVal_insertPosVal (Fin.last m) (Fin.last m) π).symm ▸ hπ), hself⟩)
  rw [h, Finset.filter_true_of_mem (fun _ _ ↦ trivial)]

/-- Partition of `a(n)` into permutations fixing `n - 1` (`a(n - 1)`) and those counted by
`f(n)`. -/
theorem avoidCount_add_exceptionalCombF {n : ℕ} (hn : 1 ≤ n) :
    exceptionalPop14.avoidCount (n - 1) + exceptionalCombF n =
      exceptionalPop14.avoidCount n := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm] at hm; subst hm
  rw [Nat.add_sub_cancel, exceptionalCombF_def, dite_eq_left (by omega),
    avoidCount_def exceptionalPop14 (m + 1), ← card_avoidFinset_last_eq m]
  exact Finset.card_filter_add_card_filter_not (s := exceptionalPop14.avoidFinset (m + 1))
    (fun ω : Equiv.Perm (Fin (m + 1)) ↦ ω (Fin.last m) = Fin.last m)

/-- Avoidance counts of `exceptionalPop14` are weakly increasing. -/
theorem avoidCount_le_succ_exceptionalPop14 (n : ℕ) :
    exceptionalPop14.avoidCount n ≤ exceptionalPop14.avoidCount (n + 1) := by
  have h := avoidCount_add_exceptionalCombF (n := n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h; omega

/-- Identity `f(n) = a(n) - a(n - 1)` for `n ≥ 1`. -/
theorem exceptionalCombF_eq {n : ℕ} (hn : 1 ≤ n) :
    exceptionalCombF n =
      exceptionalPop14.avoidCount n - exceptionalPop14.avoidCount (n - 1) := by
  have := avoidCount_add_exceptionalCombF hn; omega

/-- For `1 ≤ n < 5`, `f(n) = n! - (n - 1)!`. -/
theorem exceptionalCombF_of_lt_five {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n < 5) :
    exceptionalCombF n = n.factorial - (n - 1).factorial := by
  rw [exceptionalCombF_eq hn1, avoidCount_exceptionalPop14_of_le_four (by omega),
    avoidCount_exceptionalPop14_of_le_four (by omega)]

/-- Every `ω` counted by `b(n)` satisfies `ω (n - 1) ≠ n - 1`, hence `b(n) ≤ f(n)`. -/
theorem exceptionalCombB_le_exceptionalCombF (n : ℕ) :
    exceptionalCombB n ≤ exceptionalCombF n := by
  match n with
  | 0 | 1 => simp
  | m + 2 =>
    rw [exceptionalCombB_def, dite_eq_left (by omega), exceptionalCombF_def,
      dite_eq_left (by omega)]
    refine Finset.card_le_card fun ω hω ↦ ?_
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨hω.1, fun heq ↦ ?_⟩
    have : m + 2 - 2 = m + 2 - 1 := congrArg Fin.val (ω.injective (hω.2.trans heq.symm)); omega

/-- For `2 ≤ n < 5`, `b(n) = (n - 1)!`. -/
theorem exceptionalCombB_of_lt_five {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n < 5) :
    exceptionalCombB n = (n - 1).factorial := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn2; rw [add_comm] at hm; subst hm
  rw [exceptionalCombB_def, dite_eq_left (by omega)]
  have h := card_filter_deleteVal_eq (Fin.last (m + 1))
    (fun ω ↦ ω ⟨m + 2 - 2, by omega⟩ = ⟨m + 2 - 1, by omega⟩) (fun _ ↦ True)
    (fun _ ↦ ⟨m, by omega⟩) (fun ω _ hω ↦ ⟨trivial, ω.symm_apply_eq.mpr hω.symm⟩)
    (fun π _ _ ↦ ⟨Equiv.Perm.avoidsPosetPattern_of_lt _ (by rw [size_exceptionalPop14]; omega),
      Equiv.Perm.insertPosVal_self ⟨m, by omega⟩ (Fin.last (m + 1)) π⟩)
  change ((exceptionalPop14.avoidFinset (m + 1 + 1)).filter _).card = (m + 1).factorial
  rw [h, Finset.filter_true_of_mem (fun _ _ ↦ trivial), ← avoidCount_def]
  exact avoidCount_exceptionalPop14_of_le_four (by omega)

private lemma mem_c_iff_symm {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)) :
    (∃ i : Fin n, 1 ≤ i.val ∧ i.val < n - 1 ∧
        ω ⟨i.val - 1, by omega⟩ = ⟨n - 2, by omega⟩ ∧ ω i = ⟨n - 1, by omega⟩) ↔
      (ω.symm ⟨n - 1, by omega⟩).val < n - 1 ∧
        (ω.symm ⟨n - 2, by omega⟩).val + 1 = (ω.symm ⟨n - 1, by omega⟩).val := by
  refine ⟨fun ⟨i, _, hi2, hω2, hω1⟩ ↦ ?_, fun ⟨hlt, hgap⟩ ↦ ?_⟩
  · rw [ω.symm_apply_eq.mpr hω1.symm, ω.symm_apply_eq.mpr hω2.symm]; exact ⟨hi2, by dsimp; omega⟩
  · refine ⟨ω.symm ⟨n - 1, by omega⟩, by omega, hlt, ?_, ω.apply_symm_apply _⟩
    rw [show (⟨(ω.symm ⟨n - 1, by omega⟩).val - 1, by omega⟩ : Fin n) = ω.symm ⟨n - 2, by omega⟩
      from Fin.ext (by dsimp; omega), ω.apply_symm_apply]

/-- Characterization of the `e(n)` condition in terms of inverse positions of `n - 2` and
`n - 1`. -/
theorem mem_e_iff_symm {n : ℕ} (hn : 5 ≤ n) (ω : Equiv.Perm (Fin n)) :
    (∃ i : Fin n, 2 ≤ i.val ∧ i.val < n - 2 ∧
        ω ⟨i.val - 2, by omega⟩ = ⟨n - 2, by omega⟩ ∧ ω i = ⟨n - 1, by omega⟩) ↔
      (ω.symm ⟨n - 1, by omega⟩).val < n - 2 ∧
        (ω.symm ⟨n - 2, by omega⟩).val + 2 = (ω.symm ⟨n - 1, by omega⟩).val := by
  refine ⟨fun ⟨i, _, hi2, hω2, hω1⟩ ↦ ?_, fun ⟨hlt, hgap⟩ ↦ ?_⟩
  · rw [ω.symm_apply_eq.mpr hω1.symm, ω.symm_apply_eq.mpr hω2.symm]; exact ⟨hi2, by dsimp; omega⟩
  · refine ⟨ω.symm ⟨n - 1, by omega⟩, by omega, hlt, ?_, ω.apply_symm_apply _⟩
    rw [show (⟨(ω.symm ⟨n - 1, by omega⟩).val - 2, by omega⟩ : Fin n) = ω.symm ⟨n - 2, by omega⟩
      from Fin.ext (by dsimp; omega), ω.apply_symm_apply]

/-- Count of `exceptionalPop14`-avoiding `n`-permutations with `n - 2` and `n - 1` at gap `2`
before `n - 1` equals `d(n) + e(n)`. -/
theorem card_de_filter_eq {n : ℕ} (hn : 2 ≤ n) :
    ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
      (ω.symm ⟨n - 1, by omega⟩).val < n - 1 ∧
        (ω.symm ⟨n - 2, by omega⟩).val + 2 = (ω.symm ⟨n - 1, by omega⟩).val).card =
      exceptionalCombD n + exceptionalCombE n := by
  by_cases hn4 : 4 ≤ n
  · let S := (exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
      (ω.symm ⟨n - 1, by omega⟩).val < n - 1 ∧
        (ω.symm ⟨n - 2, by omega⟩).val + 2 = (ω.symm ⟨n - 1, by omega⟩).val
    have hsplit := (Finset.card_filter_add_card_filter_not
      (s := S) (fun ω ↦ (ω.symm ⟨n - 1, by omega⟩).val = n - 2)).symm
    have hd : (S.filter fun ω ↦ (ω.symm ⟨n - 1, by omega⟩).val = n - 2).card =
        exceptionalCombD n := by
      rw [exceptionalCombD_def, dite_eq_left hn4]; congr 1; ext ω; simp only [S, Finset.mem_filter]
      refine ⟨fun ⟨⟨hav, _, hgap⟩, heq⟩ ↦ ⟨hav,
        (ω.symm_apply_eq.mp (Fin.ext (by dsimp; omega))).symm,
        (ω.symm_apply_eq.mp (Fin.ext heq)).symm⟩, fun ⟨hav, h2, h1⟩ ↦ ?_⟩
      have hs1 : (ω.symm ⟨n - 1, by omega⟩).val = n - 2 :=
        congrArg Fin.val (ω.symm_apply_eq.mpr h1.symm)
      have hs2 : (ω.symm ⟨n - 2, by omega⟩).val = n - 4 :=
        congrArg Fin.val (ω.symm_apply_eq.mpr h2.symm)
      exact ⟨⟨hav, by omega, by omega⟩, hs1⟩
    have he : (S.filter fun ω ↦ ¬ (ω.symm ⟨n - 1, by omega⟩).val = n - 2).card =
        exceptionalCombE n := by
      by_cases hn5 : 5 ≤ n
      · rw [exceptionalCombE_def, dite_eq_left hn5]; congr 1; ext ω
        simp only [S, Finset.mem_filter, mem_e_iff_symm hn5]
        exact ⟨fun ⟨⟨hav, _, hgap⟩, _⟩ ↦ ⟨hav, by omega, hgap⟩,
          fun ⟨hav, _, hgap⟩ ↦ ⟨⟨hav, by omega, hgap⟩, by omega⟩⟩
      · rw [exceptionalCombE_of_lt_five (by omega), Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        rintro ω hω hne; simp only [S, Finset.mem_filter] at hω; omega
    rw [← hd, ← he]; exact hsplit
  · rw [exceptionalCombD_of_lt_four (by omega), exceptionalCombE_of_lt_five (by omega),
      add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _ ⟨_, _⟩; omega

/-- Decomposition `a(n) = 2 * (a(n - 1) + c(n) + d(n) + e(n))` for `n ≥ 2` by doubling the
configurations in which `n - 2` precedes `n - 1`. -/
theorem avoidCount_exceptionalPop14_eq_two_mul {n : ℕ} (hn : 2 ≤ n) :
    exceptionalPop14.avoidCount n =
      2 * (exceptionalPop14.avoidCount (n - 1) + exceptionalCombC n +
        exceptionalCombD n + exceptionalCombE n) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega); rw [add_comm] at hm; subst hm
  let L := (exceptionalPop14.avoidFinset (m + 1)).filter fun ω ↦
    ω.symm ⟨m + 1 - 2, by omega⟩ < ω.symm ⟨m + 1 - 1, by omega⟩
  have htot : exceptionalPop14.avoidCount (m + 1) = 2 * L.card := by
    rw [avoidCount_def]
    have hpart := (Finset.card_filter_add_card_filter_not
      (s := exceptionalPop14.avoidFinset (m + 1))
      (fun ω ↦ ω.symm ⟨m + 1 - 2, by omega⟩ < ω.symm ⟨m + 1 - 1, by omega⟩)).symm
    have hbij : ((exceptionalPop14.avoidFinset (m + 1)).filter fun ω ↦
        ¬ ω.symm ⟨m + 1 - 2, by omega⟩ < ω.symm ⟨m + 1 - 1, by omega⟩).card = L.card := by
      refine card_filter_swap_top_two hn _ _ fun ω ↦ ?_
      let v₂ : Fin (m + 1) := ⟨m + 1 - 2, by omega⟩
      let v₁ : Fin (m + 1) := ⟨m + 1 - 1, by omega⟩
      change ¬ ω.symm v₂ < ω.symm v₁ ↔
        ω.symm (Equiv.swap v₂ v₁ v₂) < ω.symm (Equiv.swap v₂ v₁ v₁)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right, not_lt]
      have hne : ω.symm v₁ ≠ ω.symm v₂ :=
        ω.symm.injective.ne (Fin.ne_of_val_ne (by dsimp [v₁, v₂]; omega))
      exact ⟨fun hle ↦ lt_of_le_of_ne hle hne, le_of_lt⟩
    change (exceptionalPop14.avoidFinset (m + 1)).card = L.card + _ at hpart; omega
  rw [htot]; congr 1
  have hsplit1 := (Finset.card_filter_add_card_filter_not
    (s := L) (fun ω ↦ ω (Fin.last m) = Fin.last m)).symm
  have hlast_card : (L.filter fun ω ↦ ω (Fin.last m) = Fin.last m).card =
      exceptionalPop14.avoidCount m := by
    rw [← card_avoidFinset_last_eq m]; congr 1; ext ω; simp only [L, Finset.mem_filter]
    refine ⟨fun ⟨⟨hav, _⟩, hl⟩ ↦ ⟨hav, hl⟩, fun ⟨hav, hl⟩ ↦ ⟨⟨hav, ?_⟩, hl⟩⟩
    have hs1 : ω.symm ⟨m + 1 - 1, by omega⟩ = Fin.last m := ω.symm_apply_eq.mpr hl.symm
    rw [hs1]; refine lt_of_le_of_ne (Fin.le_last _) ?_
    rw [← hs1]; exact ω.symm.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
  let L' := L.filter fun ω ↦ ¬ ω (Fin.last m) = Fin.last m
  have hsplit2 := (Finset.card_filter_add_card_filter_not (s := L')
    (fun ω ↦ (ω.symm ⟨m + 1 - 2, by omega⟩).val + 1 = (ω.symm ⟨m + 1 - 1, by omega⟩).val)).symm
  have hnl_iff : ∀ ω : Equiv.Perm (Fin (m + 1)),
      ¬ ω (Fin.last m) = Fin.last m ↔ (ω.symm ⟨m + 1 - 1, by omega⟩).val < m := fun ω ↦ by
    change ¬ ω (Fin.last m) = Fin.last m ↔ (ω.symm (Fin.last m)).val < m
    refine ⟨fun hnl ↦ ?_, fun hlt hl ↦ ?_⟩
    · have := (ω.symm (Fin.last m)).isLt
      have : (ω.symm (Fin.last m)).val ≠ m :=
        Fin.val_ne_of_ne fun h ↦ hnl (ω.symm_apply_eq.mp h).symm
      omega
    · have : (ω.symm (Fin.last m)).val = m := congrArg Fin.val (ω.symm_apply_eq.mpr hl.symm)
      omega
  have hc_card : (L'.filter fun ω ↦ (ω.symm ⟨m + 1 - 2, by omega⟩).val + 1 =
      (ω.symm ⟨m + 1 - 1, by omega⟩).val).card = exceptionalCombC (m + 1) := by
    by_cases hm2 : 2 ≤ m
    · rw [exceptionalCombC_def, dite_eq_left (by omega)]; congr 1; ext ω
      simp only [L', L, Finset.mem_filter, hnl_iff]; rw [mem_c_iff_symm (by omega)]
      exact ⟨fun ⟨⟨⟨hav, _⟩, hlt⟩, hgap⟩ ↦ ⟨hav, hlt, hgap⟩,
        fun ⟨hav, hlt, hgap⟩ ↦ ⟨⟨⟨hav, Fin.lt_def.mpr (by omega)⟩, hlt⟩, hgap⟩⟩
    · rw [exceptionalCombC_of_lt_three (by omega), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      rintro ω hω _; simp only [L', L, Finset.mem_filter, hnl_iff] at hω; omega
  have hde_card : (L'.filter fun ω ↦ ¬ (ω.symm ⟨m + 1 - 2, by omega⟩).val + 1 =
      (ω.symm ⟨m + 1 - 1, by omega⟩).val).card =
      exceptionalCombD (m + 1) + exceptionalCombE (m + 1) := by
    rw [← card_de_filter_eq (by omega)]; congr 1; ext ω
    simp only [L', L, Finset.mem_filter, mem_avoidFinset, hnl_iff]
    refine ⟨fun ⟨⟨⟨hav, hlt⟩, hlt_m⟩, hne1⟩ ↦ ⟨hav, hlt_m, ?_⟩,
      fun ⟨hav, hlt_m, hgap⟩ ↦ ⟨⟨⟨hav, Fin.lt_def.mpr (by omega)⟩, hlt_m⟩, by omega⟩⟩
    have : (ω.symm ⟨m + 1 - 2, by omega⟩).val < (ω.symm ⟨m + 1 - 1, by omega⟩).val := hlt
    by_contra hne2; exact not_avoids_of_gap_ge_three (by omega) hav (by omega) (by omega)
  change L.card = exceptionalPop14.avoidCount m + exceptionalCombC (m + 1) +
    exceptionalCombD (m + 1) + exceptionalCombE (m + 1)
  rw [hsplit1, hlast_card, hsplit2, hc_card, hde_card]; ring

/-- Deletion bijection `c(n) = f(n - 1)` for `n ≥ 2`. -/
theorem exceptionalCombC_eq_exceptionalCombF {n : ℕ} (hn : 2 ≤ n) :
    exceptionalCombC n = exceptionalCombF (n - 1) := by
  by_cases hn3 : 3 ≤ n
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega); rw [add_comm] at hm; subst hm
    change exceptionalCombC (m + 1) = exceptionalCombF m
    rw [exceptionalCombC_def, dite_eq_left hn3, exceptionalCombF_def, dite_eq_left (by omega)]
    rw [show ((exceptionalPop14.avoidFinset (m + 1)).filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
          ∃ i : Fin (m + 1), 1 ≤ i.val ∧ i.val < m + 1 - 1 ∧
            ω ⟨i.val - 1, by omega⟩ = ⟨m + 1 - 2, by omega⟩ ∧ ω i = ⟨m + 1 - 1, by omega⟩) =
        ((exceptionalPop14.avoidFinset (m + 1)).filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
          (ω.symm ⟨m + 1 - 1, by omega⟩).val < m + 1 - 1 ∧
            (ω.symm ⟨m + 1 - 2, by omega⟩).val + 1 = (ω.symm ⟨m + 1 - 1, by omega⟩).val) by
      ext ω; simp only [Finset.mem_filter, mem_c_iff_symm hn3]]
    let v_last : Fin (m + 1) := Fin.last m; let k_top : Fin m := ⟨m - 1, by omega⟩
    have hv_succ : v_last.succAbove k_top = ⟨m + 1 - 2, by omega⟩ := by
      ext; rw [val_succAbove_eq]; split_ifs <;> dsimp [v_last, k_top] at * <;> omega
    refine card_filter_deleteVal_eq v_last _ _
      (fun π ↦ ⟨min ((π.symm k_top).val + 1) m, by omega⟩)
      (fun ω _ ⟨hlt, hgap⟩ ↦ ?_) (fun π hπ hR ↦ ?_)
    · have hq_val := congrArg Fin.val (hv_succ ▸
        Equiv.Perm.symm_succAbove_deleteVal_symm ω v_last k_top)
      rw [val_succAbove_eq] at hq_val
      have : (ω.symm v_last).val < m + 1 - 1 := hlt
      have : (ω.symm ⟨m + 1 - 2, by omega⟩).val + 1 = (ω.symm v_last).val := hgap
      have hk_eq : ((ω.deleteVal v_last).symm k_top).val =
          (ω.symm ⟨m + 1 - 2, by omega⟩).val := by split_ifs at hq_val <;> omega
      refine ⟨fun heq ↦ ?_, Fin.ext (by dsimp [v_last] at *; omega)⟩
      have : ((ω.deleteVal v_last).symm k_top).val = m - 1 :=
        congrArg Fin.val ((ω.deleteVal v_last).symm_apply_eq.mpr heq.symm)
      omega
    · have hk_lt : (π.symm k_top).val < m - 1 := by
        have := (π.symm k_top).isLt
        have hne : (π.symm k_top).val ≠ m - 1 := Fin.val_ne_of_ne
          (fun (h : π.symm k_top = ⟨m - 1, by omega⟩) ↦ hR (π.symm_apply_eq.mp h).symm)
        omega
      set q : Fin (m + 1) := ⟨min ((π.symm k_top).val + 1) m, by omega⟩
      have hq_val : q.val = (π.symm k_top).val + 1 := by dsimp [q]; omega
      set ω := Equiv.Perm.insertPosVal q v_last π
      have hs1 : ω.symm v_last = q := Equiv.Perm.insertPosVal_symm_self q v_last π
      have hs2_val : (ω.symm ⟨m + 1 - 2, by omega⟩).val = (π.symm k_top).val := by
        have h := congrArg Fin.val (hv_succ ▸
          Equiv.Perm.insertPosVal_symm_succAbove q v_last π k_top)
        rw [val_succAbove_eq] at h; split_ifs at h <;> omega
      have hadj : (ω.symm ⟨m - 1, by omega⟩).val + 1 = (ω.symm v_last).val := by
        change (ω.symm ⟨m + 1 - 2, by omega⟩).val + 1 = (ω.symm v_last).val
        rw [hs2_val, hs1, hq_val]
      exact ⟨avoids_deleteVal_last_of_adj (by omega) (Or.inl hadj)
        ((Equiv.Perm.deleteVal_insertPosVal q v_last π).symm ▸ hπ),
        by change (ω.symm v_last).val < _; rw [hs1, hq_val]; omega,
        by rw [hs2_val]; change _ = (ω.symm v_last).val; rw [hs1, hq_val]⟩
  · obtain rfl : n = 2 := by omega
    simp [exceptionalCombC_of_lt_three]

/-- Formula `c(n) = a(n - 1) - a(n - 2)` for `n ≥ 2`. -/
theorem exceptionalCombC_eq {n : ℕ} (hn : 2 ≤ n) :
    exceptionalCombC n =
      exceptionalPop14.avoidCount (n - 1) - exceptionalPop14.avoidCount (n - 2) := by
  rw [exceptionalCombC_eq_exceptionalCombF hn, exceptionalCombF_eq (by omega),
    show n - 1 - 1 = n - 2 by omega]

end SubcountIdentities

end Papers.arxiv_2204_08936
