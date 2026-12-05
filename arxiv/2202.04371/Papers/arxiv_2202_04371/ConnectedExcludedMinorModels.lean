module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Tamás Király, Tamás
   Schwarcz, Yutaro Yamaguchi, Yu Yokoi, "Hypergraph characterization of split matroids",
   arXiv:2202.04371, https://arxiv.org/abs/2202.04371, DOI:
   https://doi.org/10.1016/j.jcta.2022.105697. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04371.ElementarySplitEquiv

/-!
# Connected Excluded-Minor Models ($S_1, S_2, S_3, S_4$) and Small-Matroid Split Property

This module constructs the four connected rank-`3` excluded minors $S_1, S_2, S_3, S_4$ on `6`
elements from Section 5.1 of Bérczi, Király, Schwarcz, Yamaguchi, and Yokoi,
*"Hypergraph characterization of split matroids"* (`arXiv:2202.04371`), verifies their basic
properties, and proves that every finite matroid on at most `5` elements is a split matroid:

1. **Concrete models `splitExclMinorS1..S4`** realized via `vectorMatroid ℚ` on `Fin 6`
   (`0 = a, 1 = b, 2 = c, 3 = d, 4 = e, 5 = f`), together with connectedness,
   `(Sᵢ ／ {0}) ＼ {4} ≅ excludedMinorElem`, and non-splitness.
2. **Small-ground-set split property** (`isHyperplaneSplitMatroid_of_ncard_le_five`,
   `isSplitMatroid_of_ncard_le_five`): every finite matroid on at most `5` elements is a split
   matroid, so every proper minor of $S_1, S_2, S_3, S_4$ is a split matroid.
3. **Frame recognition lemmas** (`iso_splitExclMinorS1_of_frame` ..
   `iso_splitExclMinorS4_of_frame`): identify any rank-`3` `6`-element matroid matching the
   minor geometry of $S_1, S_2, S_3,$ or $S_4$.

## Source correspondence

In `split.tex`:
- Lines 389–446: `splitExclMinorS1`, `splitExclMinorS2`, `splitExclMinorS3`,
  `splitExclMinorS4`.
- Lines 384–387, 448–456 (backward direction and frame recognition for Theorem 12):
  `isHyperplaneSplitMatroid_of_ncard_le_five`, `excludedMinor_backward_of_six_connected`,
  `iso_splitExclMinorS1_of_frame` .. `iso_splitExclMinorS4_of_frame`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_04371

open Set Function Matroid

section ExcludedMinorsS1ToS4

private def vecS1Z : Fin 6 → Fin 3 → ℤ
  | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | 3, 1 => 1 | 4, 2 => 1
  | 5, 0 => 1 | 5, 1 => 1 | 5, 2 => 1 | _, _ => 0

private def vecS2Z : Fin 6 → Fin 3 → ℤ
  | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | 3, 0 => 1 | 3, 1 => 1
  | 4, 2 => 1 | 5, 0 => 1 | 5, 2 => 1 | _, _ => 0

private def vecS3Z : Fin 6 → Fin 3 → ℤ
  | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | 3, 0 => 1 | 3, 1 => 1
  | 4, 2 => 1 | 5, 1 => 1 | 5, 2 => 1 | _, _ => 0

private def vecS4Z : Fin 6 → Fin 3 → ℤ
  | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | 3, 0 => 1 | 3, 1 => 1
  | 4, 2 => 1 | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 1 | _, _ => 0

private def vecS1 : Fin 6 → Fin 3 → ℚ := fun i j ↦ (vecS1Z i j : ℚ)
private def vecS2 : Fin 6 → Fin 3 → ℚ := fun i j ↦ (vecS2Z i j : ℚ)
private def vecS3 : Fin 6 → Fin 3 → ℚ := fun i j ↦ (vecS3Z i j : ℚ)
private def vecS4 : Fin 6 → Fin 3 → ℚ := fun i j ↦ (vecS4Z i j : ℚ)

/-- The connected rank-`3` excluded minor $S_1$ on `6` elements. -/
noncomputable def splitExclMinorS1 : Matroid (Fin 6) :=
  vectorMatroid ℚ vecS1 Set.univ

/-- The connected rank-`3` excluded minor $S_2$ on `6` elements. -/
noncomputable def splitExclMinorS2 : Matroid (Fin 6) :=
  vectorMatroid ℚ vecS2 Set.univ

/-- The connected rank-`3` excluded minor $S_3$ on `6` elements. -/
noncomputable def splitExclMinorS3 : Matroid (Fin 6) :=
  vectorMatroid ℚ vecS3 Set.univ

/-- The connected rank-`3` excluded minor $S_4$ on `6` elements. -/
noncomputable def splitExclMinorS4 : Matroid (Fin 6) :=
  vectorMatroid ℚ vecS4 Set.univ

@[simp] lemma splitExclMinorS1_ground : splitExclMinorS1.E = univ := by unfold splitExclMinorS1; rfl
@[simp] lemma splitExclMinorS2_ground : splitExclMinorS2.E = univ := by unfold splitExclMinorS2; rfl
@[simp] lemma splitExclMinorS3_ground : splitExclMinorS3.E = univ := by unfold splitExclMinorS3; rfl
@[simp] lemma splitExclMinorS4_ground : splitExclMinorS4.E = univ := by unfold splitExclMinorS4; rfl

instance instFiniteSplitExclMinorS1 : splitExclMinorS1.Finite := ⟨Set.toFinite _⟩
instance instFiniteSplitExclMinorS2 : splitExclMinorS2.Finite := ⟨Set.toFinite _⟩
instance instFiniteSplitExclMinorS3 : splitExclMinorS3.Finite := ⟨Set.toFinite _⟩
instance instFiniteSplitExclMinorS4 : splitExclMinorS4.Finite := ⟨Set.toFinite _⟩

private def det3Q (u v w : Fin 3 → ℚ) : ℚ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
    u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

private def isPairIndepQ (u v : Fin 3 → ℚ) : Bool :=
  decide (u 0 * v 1 ≠ u 1 * v 0 ∨ u 0 * v 2 ≠ u 2 * v 0 ∨ u 1 * v 2 ≠ u 2 * v 1)

private def det3Z (u v w : Fin 3 → ℤ) : ℤ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
    u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

private def isPairIndepZ (u v : Fin 3 → ℤ) : Bool :=
  decide (u 0 * v 1 ≠ u 1 * v 0 ∨ u 0 * v 2 ≠ u 2 * v 0 ∨ u 1 * v 2 ≠ u 2 * v 1)

private def isNonzeroZ (u : Fin 3 → ℤ) : Bool :=
  decide (u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0)

private lemma isNonzeroZ_iff (u : Fin 3 → ℤ) :
    isNonzeroZ u = true ↔ (fun j ↦ (u j : ℚ)) ≠ 0 := by
  simp only [isNonzeroZ, decide_eq_true_eq, ne_eq, funext_iff, Pi.zero_apply]
  constructor
  · rintro (h | h | h) hall
    · exact h (Int.cast_eq_zero.mp (hall 0))
    · exact h (Int.cast_eq_zero.mp (hall 1))
    · exact h (Int.cast_eq_zero.mp (hall 2))
  · intro h; by_contra hnot; push Not at hnot
    exact h fun j ↦ by
      rcases j with ⟨_ | _ | _ | _, hj⟩
      · change (u 0 : ℚ) = 0; simp [hnot.1]
      · change (u 1 : ℚ) = 0; simp [hnot.2.1]
      · change (u 2 : ℚ) = 0; simp [hnot.2.2]
      · omega

private lemma isPairIndepZ_eq (u v : Fin 3 → ℤ) :
    isPairIndepQ (fun j ↦ (u j : ℚ)) (fun j ↦ (v j : ℚ)) = isPairIndepZ u v := by
  simp only [isPairIndepQ, isPairIndepZ, decide_eq_decide, ne_eq]
  norm_cast

private lemma det3Q_cast_int (u v w : Fin 3 → ℤ) :
    det3Q (fun j ↦ (u j : ℚ)) (fun j ↦ (v j : ℚ)) (fun j ↦ (w j : ℚ)) =
      (det3Z u v w : ℚ) := by
  simp only [det3Q, det3Z]; push_cast; rfl

private lemma det3Q_cast_int_ne_zero (u v w : Fin 3 → ℤ) :
    det3Q (fun j ↦ (u j : ℚ)) (fun j ↦ (v j : ℚ)) (fun j ↦ (w j : ℚ)) ≠ 0 ↔
      det3Z u v w ≠ 0 := by
  rw [det3Q_cast_int]; exact Int.cast_ne_zero

private lemma linearIndependent_pair_fin3_rat_iff (u w : Fin 3 → ℚ) :
    (∀ c₀ c₁ : ℚ, c₀ • u + c₁ • w = 0 → c₀ = 0 ∧ c₁ = 0) ↔ isPairIndepQ u w = true := by
  simp only [isPairIndepQ, decide_eq_true_eq]
  constructor
  · intro hli
    by_contra hnot; push Not at hnot; obtain ⟨h01, h02, h12⟩ := hnot
    by_cases hu0 : u 0 ≠ 0
    · obtain ⟨_, hc1⟩ := hli (w 0) (-u 0) (by ext i; fin_cases i <;> simp <;> linarith)
      exact hu0 (neg_eq_zero.mp hc1)
    · push Not at hu0
      by_cases hu1 : u 1 ≠ 0
      · obtain ⟨_, hc1⟩ := hli (w 1) (-u 1) (by ext i; fin_cases i <;> simp <;> linarith)
        exact hu1 (neg_eq_zero.mp hc1)
      · push Not at hu1
        by_cases hu2 : u 2 ≠ 0
        · obtain ⟨_, hc1⟩ := hli (w 2) (-u 2) (by ext i; fin_cases i <;> simp <;> linarith)
          exact hu2 (neg_eq_zero.mp hc1)
        · push Not at hu2
          obtain ⟨hc0, _⟩ := hli 1 0 (by ext i; fin_cases i <;> simp [hu0, hu1, hu2])
          exact one_ne_zero hc0
  · rintro hdet c₀ c₁ hsum
    have h0 : c₀ * u 0 + c₁ * w 0 = 0 := by simpa using congr_fun hsum 0
    have h1 : c₀ * u 1 + c₁ * w 1 = 0 := by simpa using congr_fun hsum 1
    have h2 : c₀ * u 2 + c₁ * w 2 = 0 := by simpa using congr_fun hsum 2
    rcases hdet with h01 | h02 | h12
    · have hd : u 0 * w 1 - u 1 * w 0 ≠ 0 := sub_ne_zero.mpr h01
      have hc0 : (u 0 * w 1 - u 1 * w 0) * c₀ = 0 := by linear_combination w 1 * h0 - w 0 * h1
      have hc1 : (u 0 * w 1 - u 1 * w 0) * c₁ = 0 := by linear_combination -u 1 * h0 + u 0 * h1
      exact ⟨(mul_eq_zero.mp hc0).resolve_left hd, (mul_eq_zero.mp hc1).resolve_left hd⟩
    · have hd : u 0 * w 2 - u 2 * w 0 ≠ 0 := sub_ne_zero.mpr h02
      have hc0 : (u 0 * w 2 - u 2 * w 0) * c₀ = 0 := by linear_combination w 2 * h0 - w 0 * h2
      have hc1 : (u 0 * w 2 - u 2 * w 0) * c₁ = 0 := by linear_combination -u 2 * h0 + u 0 * h2
      exact ⟨(mul_eq_zero.mp hc0).resolve_left hd, (mul_eq_zero.mp hc1).resolve_left hd⟩
    · have hd : u 1 * w 2 - u 2 * w 1 ≠ 0 := sub_ne_zero.mpr h12
      have hc0 : (u 1 * w 2 - u 2 * w 1) * c₀ = 0 := by linear_combination w 2 * h1 - w 1 * h2
      have hc1 : (u 1 * w 2 - u 2 * w 1) * c₁ = 0 := by linear_combination -u 2 * h1 + u 1 * h2
      exact ⟨(mul_eq_zero.mp hc0).resolve_left hd, (mul_eq_zero.mp hc1).resolve_left hd⟩

private lemma linearIndependent_triple_fin3_rat_iff (u v w : Fin 3 → ℚ) :
    (∀ c₀ c₁ c₂ : ℚ, c₀ • u + c₁ • v + c₂ • w = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) ↔
      det3Q u v w ≠ 0 := by
  constructor
  · intro hli hdet0
    by_cases hp : isPairIndepQ u v = true
    · let c₀ := v 0 * w 1 - v 1 * w 0
      let c₁ := -(u 0 * w 1 - u 1 * w 0)
      let c₂ := u 0 * v 1 - u 1 * v 0
      by_cases hc2 : c₂ ≠ 0
      · obtain ⟨_, _, h20⟩ := hli c₀ c₁ c₂ (by
          ext i; rcases i with ⟨_ | _ | _ | _, hi⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            change c₀ * u 0 + c₁ * v 0 + c₂ * w 0 = 0; dsimp only [c₀, c₁, c₂]; ring
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            change c₀ * u 1 + c₁ * v 1 + c₂ * w 1 = 0; dsimp only [c₀, c₁, c₂]; ring
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            change c₀ * u 2 + c₁ * v 2 + c₂ * w 2 = 0; dsimp only [c₀, c₁, c₂]
            dsimp only [det3Q] at hdet0; linarith
          · omega)
        exact hc2 h20
      · push Not at hc2
        let d₀ := v 0 * w 2 - v 2 * w 0
        let d₁ := -(u 0 * w 2 - u 2 * w 0)
        let d₂ := u 0 * v 2 - u 2 * v 0
        by_cases hd2 : d₂ ≠ 0
        · obtain ⟨_, _, h20⟩ := hli d₀ d₁ d₂ (by
            ext i; rcases i with ⟨_ | _ | _ | _, hi⟩
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              change d₀ * u 0 + d₁ * v 0 + d₂ * w 0 = 0; dsimp only [d₀, d₁, d₂]; ring
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              change d₀ * u 1 + d₁ * v 1 + d₂ * w 1 = 0; dsimp only [d₀, d₁, d₂]
              dsimp only [det3Q] at hdet0; linarith
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              change d₀ * u 2 + d₁ * v 2 + d₂ * w 2 = 0; dsimp only [d₀, d₁, d₂]; ring
            · omega)
          exact hd2 h20
        · push Not at hd2
          let e₀ := v 1 * w 2 - v 2 * w 1
          let e₁ := -(u 1 * w 2 - u 2 * w 1)
          let e₂ := u 1 * v 2 - u 2 * v 1
          have he2 : e₂ ≠ 0 := by
            simp only [isPairIndepQ, decide_eq_true_eq] at hp
            rcases hp with h01 | h02 | h12
            · exact absurd (sub_eq_zero.mp hc2) h01
            · exact absurd (sub_eq_zero.mp hd2) h02
            · exact sub_ne_zero.mpr h12
          obtain ⟨_, _, h20⟩ := hli e₀ e₁ e₂ (by
            ext i; rcases i with ⟨_ | _ | _ | _, hi⟩
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              change e₀ * u 0 + e₁ * v 0 + e₂ * w 0 = 0; dsimp only [e₀, e₁, e₂]
              dsimp only [det3Q] at hdet0; linarith
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              change e₀ * u 1 + e₁ * v 1 + e₂ * w 1 = 0; dsimp only [e₀, e₁, e₂]; ring
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              change e₀ * u 2 + e₁ * v 2 + e₂ * w 2 = 0; dsimp only [e₀, e₁, e₂]; ring
            · omega)
          exact he2 h20
    · have hnot : ¬ ∀ c₀ c₁ : ℚ, c₀ • u + c₁ • v = 0 → c₀ = 0 ∧ c₁ = 0 := fun h ↦
        hp ((linearIndependent_pair_fin3_rat_iff u v).mp h)
      push Not at hnot; obtain ⟨c₀, c₁, hsum, hne⟩ := hnot
      obtain ⟨h0, h1, _⟩ := hli c₀ c₁ 0 (by simpa using hsum)
      exact hne h0 h1
  · intro hd c₀ c₁ c₂ hsum
    have h0 : c₀ * u 0 + c₁ * v 0 + c₂ * w 0 = 0 := by simpa using congr_fun hsum 0
    have h1 : c₀ * u 1 + c₁ * v 1 + c₂ * w 1 = 0 := by simpa using congr_fun hsum 1
    have h2 : c₀ * u 2 + c₁ * v 2 + c₂ * w 2 = 0 := by simpa using congr_fun hsum 2
    have hc0 : det3Q u v w * c₀ = 0 := by
      dsimp only [det3Q]
      linear_combination (v 1 * w 2 - v 2 * w 1) * h0 -
        (v 0 * w 2 - v 2 * w 0) * h1 + (v 0 * w 1 - v 1 * w 0) * h2
    have hc1 : det3Q u v w * c₁ = 0 := by
      dsimp only [det3Q]
      linear_combination -(u 1 * w 2 - u 2 * w 1) * h0 +
        (u 0 * w 2 - u 2 * w 0) * h1 - (u 0 * w 1 - u 1 * w 0) * h2
    have hc2 : det3Q u v w * c₂ = 0 := by
      dsimp only [det3Q]
      linear_combination (u 1 * v 2 - u 2 * v 1) * h0 -
        (u 0 * v 2 - u 2 * v 0) * h1 + (u 0 * v 1 - u 1 * v 0) * h2
    exact ⟨(mul_eq_zero.mp hc0).resolve_left hd,
      (mul_eq_zero.mp hc1).resolve_left hd,
      (mul_eq_zero.mp hc2).resolve_left hd⟩

private lemma vectorMatroid_fin6_indep_singleton (v : Fin 6 → Fin 3 → ℚ) (a : Fin 6) :
    (vectorMatroid ℚ v Set.univ).Indep ({a} : Set (Fin 6)) ↔ v a ≠ 0 := by
  rw [vectorMatroid_indep_iff, and_iff_right (subset_univ _), Fintype.linearIndependent_iff]
  refine ⟨fun hli ha0 ↦ one_ne_zero (hli (fun _ ↦ 1) (by simp [ha0]) ⟨a, mem_singleton a⟩),
    fun hne g hg x ↦ ?_⟩
  have hx : x = ⟨a, mem_singleton a⟩ := Subtype.ext (mem_singleton_iff.mp x.2)
  subst hx
  simp only [Finset.univ_unique, Finset.sum_singleton, smul_eq_zero] at hg
  exact hg.resolve_right hne

private lemma vectorMatroid_fin6_indep_pair (v : Fin 6 → Fin 3 → ℚ) {a b : Fin 6} (hab : a ≠ b) :
    (vectorMatroid ℚ v Set.univ).Indep ({a, b} : Set (Fin 6)) ↔
      isPairIndepQ (v a) (v b) = true := by
  classical
  rw [vectorMatroid_indep_iff, and_iff_right (subset_univ _), Fintype.linearIndependent_iff,
    ← linearIndependent_pair_fin3_rat_iff]
  let ha : ({a, b} : Set (Fin 6)) := ⟨a, by simp⟩
  let hb : ({a, b} : Set (Fin 6)) := ⟨b, by simp⟩
  have hneab : ha ≠ hb := fun h ↦ hab (congr_arg Subtype.val h)
  have huniv : (Finset.univ : Finset ({a, b} : Set (Fin 6))) = {ha, hb} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases x.2 with hx | hx
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (Subtype.ext (mem_singleton_iff.mp hx))
  refine ⟨fun h c₀ c₁ hsum ↦ ?_, fun h g hg x ↦ ?_⟩
  · have h1 := h (fun x ↦ if x = ha then c₀ else c₁) (by
      rw [huniv, Finset.sum_pair hneab]; simp [ha, hb, hneab.symm, hsum])
    exact ⟨by simpa [ha] using h1 ha, by simpa [hb, hneab.symm] using h1 hb⟩
  · rw [huniv, Finset.sum_pair hneab] at hg
    obtain ⟨hga, hgb⟩ := h (g ha) (g hb) hg
    rcases x.2 with hx | hx
    · exact (show x = ha from Subtype.ext hx) ▸ hga
    · exact (show x = hb from Subtype.ext (mem_singleton_iff.mp hx)) ▸ hgb

private lemma vectorMatroid_fin6_indep_triple (v : Fin 6 → Fin 3 → ℚ) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (vectorMatroid ℚ v Set.univ).Indep ({a, b, c} : Set (Fin 6)) ↔
      det3Q (v a) (v b) (v c) ≠ 0 := by
  classical
  rw [vectorMatroid_indep_iff, and_iff_right (subset_univ _), Fintype.linearIndependent_iff,
    ← linearIndependent_triple_fin3_rat_iff]
  let ha : ({a, b, c} : Set (Fin 6)) := ⟨a, by simp⟩
  let hb : ({a, b, c} : Set (Fin 6)) := ⟨b, by simp⟩
  let hc : ({a, b, c} : Set (Fin 6)) := ⟨c, by simp⟩
  have hneab : ha ≠ hb := fun h ↦ hab (congr_arg Subtype.val h)
  have hneac : ha ≠ hc := fun h ↦ hac (congr_arg Subtype.val h)
  have hnebc : hb ≠ hc := fun h ↦ hbc (congr_arg Subtype.val h)
  have huniv : (Finset.univ : Finset ({a, b, c} : Set (Fin 6))) = {ha, hb, hc} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases x.2 with hx | hx | hx
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (Or.inl (Subtype.ext hx))
    · exact Or.inr (Or.inr (Subtype.ext (mem_singleton_iff.mp hx)))
  refine ⟨fun h c₀ c₁ c₂ hsum ↦ ?_, fun h g hg x ↦ ?_⟩
  · have h1 := h (fun x ↦ if x = ha then c₀ else if x = hb then c₁ else c₂) (by
      rw [huniv, Finset.sum_insert (by simp [hneab, hneac]), Finset.sum_pair hnebc]
      simp [ha, hb, hc, hneab.symm, hneac.symm, hnebc.symm, ← add_assoc, hsum])
    exact ⟨by simpa [ha] using h1 ha, by simpa [hb, hneab.symm] using h1 hb,
      by simpa [hc, hneac.symm, hnebc.symm] using h1 hc⟩
  · rw [huniv, Finset.sum_insert (by simp [hneab, hneac]), Finset.sum_pair hnebc,
      ← add_assoc] at hg
    obtain ⟨hga, hgb, hgc⟩ := h (g ha) (g hb) (g hc) hg
    rcases x.2 with hx | hx | hx
    · exact (show x = ha from Subtype.ext hx) ▸ hga
    · exact (show x = hb from Subtype.ext hx) ▸ hgb
    · exact (show x = hc from Subtype.ext (mem_singleton_iff.mp hx)) ▸ hgc

private lemma vectorMatroid_fin6_not_indep_of_four_le (v : Fin 6 → Fin 3 → ℚ) {S : Set (Fin 6)}
    (hcard : 4 ≤ S.ncard) : ¬ (vectorMatroid ℚ v Set.univ).Indep S := by
  intro hind
  rw [vectorMatroid_indep_iff] at hind
  let _ : Fintype S := (Set.toFinite S).fintype
  have hle := hind.2.fintype_card_le_finrank
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Module.finrank_pi, Fintype.card_fin] at hle
  omega

private lemma sdiff_pair_left {α : Type*} {a b : α} (hab : a ≠ b) :
    ({a, b} : Set α) \ {a} = {b} := by
  ext w; exact ⟨fun ⟨hw, hn⟩ ↦ hw.resolve_left hn, fun h ↦ ⟨Or.inr h, h ▸ hab.symm⟩⟩

private lemma sdiff_triple_left {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Set α) \ {a} = {b, c} := by
  ext w
  exact ⟨fun ⟨hw, hn⟩ ↦ hw.resolve_left hn,
    fun h ↦ ⟨Or.inr h, by rintro rfl; exact h.elim hab hac⟩⟩

private lemma sdiff_quad_left {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ({a, b, c, d} : Set α) \ {a} = {b, c, d} := by
  ext w
  exact ⟨fun ⟨hw, hn⟩ ↦ hw.resolve_left hn,
    fun h ↦ ⟨Or.inr h, by rintro rfl; exact h.elim hab (fun h ↦ h.elim hac had)⟩⟩

private lemma vectorMatroid_fin6_circuitRel_pair (vZ : Fin 6 → Fin 3 → ℤ)
    (h1 : ∀ a : Fin 6, isNonzeroZ (vZ a) = true) {a b : Fin 6} (hab : a ≠ b)
    (hp : isPairIndepZ (vZ a) (vZ b) = false) :
    (vectorMatroid ℚ (fun i j ↦ (vZ i j : ℚ)) Set.univ).CircuitRel a b := by
  let v : Fin 6 → Fin 3 → ℚ := fun i j ↦ (vZ i j : ℚ)
  have hv_sing : ∀ x : Fin 6, (vectorMatroid ℚ v Set.univ).Indep {x} := fun x ↦
    (vectorMatroid_fin6_indep_singleton v x).mpr ((isNonzeroZ_iff (vZ x)).mp (h1 x))
  have hC : (vectorMatroid ℚ v Set.univ).IsCircuit {a, b} := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff,
      vectorMatroid_fin6_indep_pair v hab, isPairIndepZ_eq, hp]
    refine ⟨⟨by decide, subset_univ _⟩, fun u hu ↦ ?_⟩
    rcases hu with hu | hu <;> rw [hu]
    · rw [sdiff_pair_left hab]; exact hv_sing b
    · rw [pair_comm a b, sdiff_pair_left hab.symm]; exact hv_sing a
  exact hC.circuitRel (Or.inl rfl) (Or.inr rfl)

private lemma vectorMatroid_fin6_circuitRel_triple (vZ : Fin 6 → Fin 3 → ℤ)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : det3Z (vZ a) (vZ b) (vZ c) = 0)
    (hab_i : isPairIndepZ (vZ a) (vZ b) = true)
    (hac_i : isPairIndepZ (vZ a) (vZ c) = true)
    (hbc_i : isPairIndepZ (vZ b) (vZ c) = true) :
    (vectorMatroid ℚ (fun i j ↦ (vZ i j : ℚ)) Set.univ).CircuitRel a b ∧
    (vectorMatroid ℚ (fun i j ↦ (vZ i j : ℚ)) Set.univ).CircuitRel a c := by
  let v : Fin 6 → Fin 3 → ℚ := fun i j ↦ (vZ i j : ℚ)
  have hC : (vectorMatroid ℚ v Set.univ).IsCircuit {a, b, c} := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff,
      vectorMatroid_fin6_indep_triple v hab hac hbc, det3Q_cast_int_ne_zero]
    refine ⟨⟨not_not.mpr h0, subset_univ _⟩, fun u hu ↦ ?_⟩
    rcases hu with hu | hu | hu <;> rw [hu]
    · rw [sdiff_triple_left hab hac, vectorMatroid_fin6_indep_pair v hbc, isPairIndepZ_eq]
      exact hbc_i
    · rw [insert_comm a b {c}, sdiff_triple_left hab.symm hbc,
        vectorMatroid_fin6_indep_pair v hac, isPairIndepZ_eq]
      exact hac_i
    · rw [show ({a, b, c} : Set (Fin 6)) = {c, a, b} by
          ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto,
        sdiff_triple_left hac.symm hbc.symm, vectorMatroid_fin6_indep_pair v hab, isPairIndepZ_eq]
      exact hab_i
  exact ⟨hC.circuitRel (Or.inl rfl) (Or.inr (Or.inl rfl)),
    hC.circuitRel (Or.inl rfl) (Or.inr (Or.inr rfl))⟩

private lemma vectorMatroid_fin6_circuitRel_quad (vZ : Fin 6 → Fin 3 → ℤ)
    {a b c d : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : det3Z (vZ b) (vZ c) (vZ d) ≠ 0) (h2 : det3Z (vZ a) (vZ c) (vZ d) ≠ 0)
    (h3 : det3Z (vZ a) (vZ b) (vZ d) ≠ 0) (h4 : det3Z (vZ a) (vZ b) (vZ c) ≠ 0) :
    (vectorMatroid ℚ (fun i j ↦ (vZ i j : ℚ)) Set.univ).CircuitRel a b ∧
    (vectorMatroid ℚ (fun i j ↦ (vZ i j : ℚ)) Set.univ).CircuitRel a c ∧
    (vectorMatroid ℚ (fun i j ↦ (vZ i j : ℚ)) Set.univ).CircuitRel a d := by
  let v : Fin 6 → Fin 3 → ℚ := fun i j ↦ (vZ i j : ℚ)
  have hcard4 : ({a, b, c, d} : Set (Fin 6)).ncard = 4 := by
    rw [ncard_insert_of_notMem (by simp [hab, hac, had]),
      ncard_insert_of_notMem (by simp [hbc, hbd]), ncard_pair hcd]
  have hC : (vectorMatroid ℚ v Set.univ).IsCircuit {a, b, c, d} := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff]
    refine ⟨⟨vectorMatroid_fin6_not_indep_of_four_le v (by omega), subset_univ _⟩, fun u hu ↦ ?_⟩
    rcases hu with hu | hu | hu | hu <;> rw [hu]
    · rw [sdiff_quad_left hab hac had, vectorMatroid_fin6_indep_triple v hbc hbd hcd,
        det3Q_cast_int_ne_zero]; exact h1
    · rw [insert_comm a b {c, d}, sdiff_quad_left hab.symm hbc hbd,
        vectorMatroid_fin6_indep_triple v hac had hcd, det3Q_cast_int_ne_zero]; exact h2
    · rw [show ({a, b, c, d} : Set (Fin 6)) = {c, a, b, d} by
          ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto,
        sdiff_quad_left hac.symm hbc.symm hcd, vectorMatroid_fin6_indep_triple v hab had hbd,
        det3Q_cast_int_ne_zero]; exact h3
    · rw [show ({a, b, c, d} : Set (Fin 6)) = {d, a, b, c} by
          ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto,
        sdiff_quad_left had.symm hbd.symm hcd.symm, vectorMatroid_fin6_indep_triple v hab hac hbc,
        det3Q_cast_int_ne_zero]; exact h4
  exact ⟨hC.circuitRel (Or.inl rfl) (Or.inr (Or.inl rfl)),
    hC.circuitRel (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))),
    hC.circuitRel (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- `splitExclMinorS1`, `splitExclMinorS2`, `splitExclMinorS3`, and `splitExclMinorS4` are all
connected. -/
theorem splitExclMinorS1_connected : splitExclMinorS1.Connected := by
  have h01 := vectorMatroid_fin6_circuitRel_pair vecS1Z (by decide)
    (by decide : (0 : Fin 6) ≠ 1) (by decide)
  have h23 := vectorMatroid_fin6_circuitRel_pair vecS1Z (by decide)
    (by decide : (2 : Fin 6) ≠ 3) (by decide)
  obtain ⟨h02, h04, h05⟩ := vectorMatroid_fin6_circuitRel_quad vecS1Z
    (by decide : (0 : Fin 6) ≠ 2) (by decide : (0 : Fin 6) ≠ 4) (by decide : (0 : Fin 6) ≠ 5)
    (by decide : (2 : Fin 6) ≠ 4) (by decide : (2 : Fin 6) ≠ 5) (by decide : (4 : Fin 6) ≠ 5)
    (by decide) (by decide) (by decide) (by decide)
  have h03 := h02.trans h23
  refine connected_of_forall_circuitRel fun x _ y _ ↦ ?_
  have hto0 : ∀ z : Fin 6, splitExclMinorS1.CircuitRel 0 z := fun z ↦ by
    fin_cases z
    · exact circuitRel_refl (mem_univ _)
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h05
  exact (hto0 x).symm.trans (hto0 y)

theorem splitExclMinorS2_connected : splitExclMinorS2.Connected := by
  have h01 := vectorMatroid_fin6_circuitRel_pair vecS2Z (by decide)
    (by decide : (0 : Fin 6) ≠ 1) (by decide)
  obtain ⟨h02, h03⟩ := vectorMatroid_fin6_circuitRel_triple vecS2Z
    (by decide : (0 : Fin 6) ≠ 2) (by decide : (0 : Fin 6) ≠ 3) (by decide : (2 : Fin 6) ≠ 3)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h04, h05⟩ := vectorMatroid_fin6_circuitRel_triple vecS2Z
    (by decide : (0 : Fin 6) ≠ 4) (by decide : (0 : Fin 6) ≠ 5) (by decide : (4 : Fin 6) ≠ 5)
    (by decide) (by decide) (by decide) (by decide)
  refine connected_of_forall_circuitRel fun x _ y _ ↦ ?_
  have hto0 : ∀ z : Fin 6, splitExclMinorS2.CircuitRel 0 z := fun z ↦ by
    fin_cases z
    · exact circuitRel_refl (mem_univ _)
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h05
  exact (hto0 x).symm.trans (hto0 y)

theorem splitExclMinorS3_connected : splitExclMinorS3.Connected := by
  have h01 := vectorMatroid_fin6_circuitRel_pair vecS3Z (by decide)
    (by decide : (0 : Fin 6) ≠ 1) (by decide)
  obtain ⟨h02, h03⟩ := vectorMatroid_fin6_circuitRel_triple vecS3Z
    (by decide : (0 : Fin 6) ≠ 2) (by decide : (0 : Fin 6) ≠ 3) (by decide : (2 : Fin 6) ≠ 3)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h24, h25⟩ := vectorMatroid_fin6_circuitRel_triple vecS3Z
    (by decide : (2 : Fin 6) ≠ 4) (by decide : (2 : Fin 6) ≠ 5) (by decide : (4 : Fin 6) ≠ 5)
    (by decide) (by decide) (by decide) (by decide)
  have h04 := h02.trans h24
  have h05 := h02.trans h25
  refine connected_of_forall_circuitRel fun x _ y _ ↦ ?_
  have hto0 : ∀ z : Fin 6, splitExclMinorS3.CircuitRel 0 z := fun z ↦ by
    fin_cases z
    · exact circuitRel_refl (mem_univ _)
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h05
  exact (hto0 x).symm.trans (hto0 y)

theorem splitExclMinorS4_connected : splitExclMinorS4.Connected := by
  have h01 := vectorMatroid_fin6_circuitRel_pair vecS4Z (by decide)
    (by decide : (0 : Fin 6) ≠ 1) (by decide)
  obtain ⟨h02, h03⟩ := vectorMatroid_fin6_circuitRel_triple vecS4Z
    (by decide : (0 : Fin 6) ≠ 2) (by decide : (0 : Fin 6) ≠ 3) (by decide : (2 : Fin 6) ≠ 3)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h04, h05⟩ := vectorMatroid_fin6_circuitRel_quad vecS4Z
    (by decide : (0 : Fin 6) ≠ 2) (by decide : (0 : Fin 6) ≠ 4) (by decide : (0 : Fin 6) ≠ 5)
    (by decide : (2 : Fin 6) ≠ 4) (by decide : (2 : Fin 6) ≠ 5) (by decide : (4 : Fin 6) ≠ 5)
    (by decide) (by decide) (by decide) (by decide)
  refine connected_of_forall_circuitRel fun x _ y _ ↦ ?_
  have hto0 : ∀ z : Fin 6, splitExclMinorS4.CircuitRel 0 z := fun z ↦ by
    fin_cases z
    · exact circuitRel_refl (mem_univ _)
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h05
  exact (hto0 x).symm.trans (hto0 y)

private lemma excludedMinorElem_indep_iff (S : Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1)) :
    excludedMinorElem.Indep S ↔
      Sum.inl (Sum.inl 0) ∉ S ∧ ¬ ({Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1)} ⊆ S) := by
  rw [excludedMinorElem_def, sum_indep_iff, sum_indep_iff, unif_indep_iff, unif_indep_iff,
    unif_indep_iff]
  simp only [Nat.cast_zero, Nat.cast_one, nonpos_iff_eq_zero, encard_eq_zero]
  have h1 : Sum.inl ⁻¹' (Sum.inl ⁻¹' S) = ∅ ↔ Sum.inl (Sum.inl (0 : Fin 1)) ∉ S := by
    rw [eq_empty_iff_forall_notMem]
    exact ⟨fun h hm ↦ h 0 hm, fun h a hm ↦ by fin_cases a; exact h hm⟩
  have h2 : (Sum.inr ⁻¹' (Sum.inl ⁻¹' S)).encard ≤ 1 ↔
      ¬ ({Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1)} ⊆ S) := by
    rw [encard_le_one_iff]
    constructor
    · intro h hsub
      have h01 := h (a := 0) (b := 1) (hsub (Or.inl rfl)) (hsub (Or.inr rfl))
      exact absurd h01 (by decide)
    · intro hnot a b ha hb
      fin_cases a <;> fin_cases b <;> try rfl
      · exfalso; apply hnot; rintro x (rfl | rfl)
        · exact ha
        · exact hb
      · exfalso; apply hnot; rintro x (rfl | rfl)
        · exact hb
        · exact ha
  have h3 : (Sum.inr ⁻¹' S : Set (Fin 1)).encard ≤ 1 :=
    encard_le_one_iff.mpr fun a b _ _ ↦ Subsingleton.elim a b
  rw [h1, h2, and_iff_left h3]

private lemma contract_zero_delete_four_isIso_excludedMinorElem (vZ : Fin 6 → Fin 3 → ℤ)
    (h0 : isNonzeroZ (vZ 0) = true)
    (hpairs : ∀ x ∈ ({1, 2, 3, 5} : Finset (Fin 6)),
      isPairIndepZ (vZ 0) (vZ x) = decide (x ≠ 1))
    (htriples : ∀ x ∈ ({1, 2, 3, 5} : Finset (Fin 6)),
      ∀ y ∈ ({1, 2, 3, 5} : Finset (Fin 6)), x < y →
      decide (det3Z (vZ 0) (vZ x) (vZ y) ≠ 0) = decide ((x = 2 ∧ y = 5) ∨ (x = 3 ∧ y = 5))) :
    (((vectorMatroid ℚ (fun i j ↦ (vZ i j : ℚ)) Set.univ) ／ {(0 : Fin 6)}) ＼ {(4 : Fin 6)}).IsIso
      excludedMinorElem := by
  classical
  let v : Fin 6 → Fin 3 → ℚ := fun i j ↦ (vZ i j : ℚ)
  let g : Fin 6 → (Fin 1 ⊕ Fin 2) ⊕ Fin 1
    | 1 => Sum.inl (Sum.inl 0)
    | 2 => Sum.inl (Sum.inr 0)
    | 3 => Sum.inl (Sum.inr 1)
    | _ => Sum.inr 0
  let f : (((vectorMatroid ℚ v Set.univ) ／ {(0 : Fin 6)}) ＼ {(4 : Fin 6)}).E ≃
      excludedMinorElem.E :=
    { toFun := fun ⟨x, _⟩ ↦ ⟨g x, by rw [excludedMinorElem_ground]; exact mem_univ _⟩
      invFun := fun ⟨y, _⟩ ↦ match y with
        | Sum.inl (Sum.inl 0) => ⟨1, by simp [delete_ground, contract_ground]⟩
        | Sum.inl (Sum.inr 0) => ⟨2, by simp [delete_ground, contract_ground]⟩
        | Sum.inl (Sum.inr 1) => ⟨3, by simp [delete_ground, contract_ground]⟩
        | Sum.inr 0 => ⟨5, by simp [delete_ground, contract_ground]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rw [delete_ground, contract_ground] at hx
        fin_cases x <;> simp at hx <;> rfl
      right_inv := fun ⟨y, _⟩ ↦ by
        rcases y with (a | b) | c
        · fin_cases a; rfl
        · fin_cases b <;> rfl
        · fin_cases c; rfl }
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  let S : Set (Fin 6) := Subtype.val '' I
  have hS_sub : S ⊆ ({1, 2, 3, 5} : Finset (Fin 6)) := by
    rintro x ⟨⟨val, prop⟩, _, rfl⟩
    rw [delete_ground, contract_ground] at prop
    fin_cases val <;> simp at prop <;> simp
  have h0S : (0 : Fin 6) ∉ S := fun h ↦ by have := hS_sub h; revert this; decide
  have h4S : Disjoint (Subtype.val '' I) {(4 : Fin 6)} := disjoint_singleton_right.mpr fun h ↦ by
    have := hS_sub h; revert this; decide
  have h0S' : Disjoint (Subtype.val '' I) {(0 : Fin 6)} := disjoint_singleton_right.mpr h0S
  have h0ind : (vectorMatroid ℚ v Set.univ).Indep {(0 : Fin 6)} :=
    (vectorMatroid_fin6_indep_singleton v 0).mpr ((isNonzeroZ_iff (vZ 0)).mp h0)
  rw [delete_indep_iff, h0ind.contract_indep_iff, and_iff_left h4S, and_iff_right h0S',
    union_singleton]
  change (vectorMatroid ℚ v Set.univ).Indep (insert (0 : Fin 6) S) ↔
    excludedMinorElem.Indep (Subtype.val '' (f '' I))
  have hcard_eq : (Subtype.val '' (f '' I) : Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1)).ncard = S.ncard := by
    rw [ncard_image_of_injective _ Subtype.val_injective,
      ncard_image_of_injective _ f.injective,
      ← ncard_image_of_injective I Subtype.val_injective]
  have hSfin : S.Finite := Set.toFinite S
  rcases Nat.lt_trichotomy S.ncard 1 with h0c | h1c | hge2
  · have hS0 : S = ∅ := (ncard_eq_zero hSfin).mp (by omega)
    have hI0 : I = ∅ := by rwa [image_eq_empty] at hS0
    rw [hS0, hI0, insert_empty_eq]
    simp only [image_empty]
    exact iff_of_true h0ind excludedMinorElem.empty_indep
  · obtain ⟨x, hxS⟩ := ncard_eq_one.mp h1c
    have hx_mem : x ∈ ({1, 2, 3, 5} : Finset (Fin 6)) := hS_sub (hxS ▸ mem_singleton x)
    have h0x : (0 : Fin 6) ≠ x := fun h ↦ h0S (hxS ▸ h ▸ mem_singleton _)
    have himg : (Subtype.val '' (f '' I) : Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1)) = {g x} := by
      have hne : (Subtype.val '' (f '' I)).ncard = 1 := hcard_eq.trans h1c
      obtain ⟨y, hy⟩ := ncard_eq_one.mp hne
      have hy_mem : y ∈ Subtype.val '' (f '' I) := hy ▸ mem_singleton y
      obtain ⟨_, ⟨z, hzI, rfl⟩, rfl⟩ := hy_mem
      have hzS : z.1 ∈ S := ⟨z, hzI, rfl⟩
      rw [hxS, mem_singleton_iff] at hzS
      have hzg : (f z).1 = g x := by rw [← hzS]; rfl
      rwa [hzg] at hy
    rw [hxS, himg, vectorMatroid_fin6_indep_pair v h0x, isPairIndepZ_eq, hpairs x hx_mem,
      excludedMinorElem_indep_iff, decide_eq_true_iff]
    fin_cases x <;> simp at hx_mem <;> simp [g]
  · by_cases h2c : S.ncard = 2
    · obtain ⟨x, y, hxy, hSxy⟩ := ncard_eq_two.mp h2c
      have hx_mem : x ∈ ({1, 2, 3, 5} : Finset (Fin 6)) := hS_sub (hSxy ▸ Or.inl rfl)
      have hy_mem : y ∈ ({1, 2, 3, 5} : Finset (Fin 6)) := hS_sub (hSxy ▸ Or.inr rfl)
      have h0x : (0 : Fin 6) ≠ x := fun h ↦ h0S (hSxy ▸ h ▸ Or.inl rfl)
      have h0y : (0 : Fin 6) ≠ y := fun h ↦ h0S (hSxy ▸ h ▸ Or.inr rfl)
      have hgx : g x ≠ g y := by
        fin_cases x <;> fin_cases y <;> simp at hx_mem hy_mem hxy <;> simp [g]
      have himg : (Subtype.val '' (f '' I) : Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1)) = {g x, g y} := by
        apply eq_of_subset_of_ncard_le
        · rintro _ ⟨_, ⟨z, hzI, rfl⟩, rfl⟩
          have hzS : z.1 ∈ S := ⟨z, hzI, rfl⟩
          rw [hSxy] at hzS
          rcases hzS with hz | hz
          · exact Or.inl (by change g z.1 = g x; rw [hz])
          · exact Or.inr (by change g z.1 = g y; rw [hz])
        · rw [ncard_pair hgx, hcard_eq, h2c]
        · exact Set.toFinite _
      rw [hSxy, himg, vectorMatroid_fin6_indep_triple v h0x h0y hxy, det3Q_cast_int_ne_zero,
        excludedMinorElem_indep_iff]
      rcases lt_or_gt_of_ne hxy with hlt | hlt
      · have ht1 := htriples x hx_mem y hy_mem hlt
        simp only [decide_eq_decide] at ht1
        rw [ht1]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
        rcases hx_mem with rfl | rfl | rfl | rfl <;>
          rcases hy_mem with rfl | rfl | rfl | rfl <;>
          first | exact absurd hlt (by decide) | simp [g, insert_subset_iff]
      · have ht1 := htriples y hy_mem x hx_mem hlt
        simp only [decide_eq_decide] at ht1
        have hdet_symm : det3Z (vZ 0) (vZ x) (vZ y) ≠ 0 ↔ det3Z (vZ 0) (vZ y) (vZ x) ≠ 0 := by
          have h0 : det3Z (vZ 0) (vZ x) (vZ y) = -det3Z (vZ 0) (vZ y) (vZ x) := by
            simp only [det3Z]; ring
          rw [h0, neg_ne_zero]
        rw [hdet_symm, ht1]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
        rcases hy_mem with rfl | rfl | rfl | rfl <;>
          rcases hx_mem with rfl | rfl | rfl | rfl <;>
          first | exact absurd hlt (by decide) | simp [g, insert_subset_iff]
    · have hge3 : 3 ≤ S.ncard := by omega
      have h4 : 4 ≤ (insert (0 : Fin 6) S).ncard := by
        rw [ncard_insert_of_notMem h0S hSfin]; omega
      refine iff_of_false (vectorMatroid_fin6_not_indep_of_four_le v h4) fun hind ↦ ?_
      have hle := excludedMinorElem.rk_le_rank (Subtype.val '' (f '' I))
      rw [hind.rk_eq_ncard, hcard_eq, excludedMinorElem_rank] at hle
      omega

/-- Each of $S_1, S_2, S_3, S_4$ has `(Sᵢ ／ {0}) ＼ {4} ≅ excludedMinorElem`. -/
theorem splitExclMinorS1_contract_delete_isIso :
    ((splitExclMinorS1 ／ {(0 : Fin 6)}) ＼ {(4 : Fin 6)}).IsIso excludedMinorElem := by
  unfold splitExclMinorS1 vecS1
  exact contract_zero_delete_four_isIso_excludedMinorElem vecS1Z (by decide) (by decide) (by decide)

theorem splitExclMinorS2_contract_delete_isIso :
    ((splitExclMinorS2 ／ {(0 : Fin 6)}) ＼ {(4 : Fin 6)}).IsIso excludedMinorElem := by
  unfold splitExclMinorS2 vecS2
  exact contract_zero_delete_four_isIso_excludedMinorElem vecS2Z (by decide) (by decide) (by decide)

theorem splitExclMinorS3_contract_delete_isIso :
    ((splitExclMinorS3 ／ {(0 : Fin 6)}) ＼ {(4 : Fin 6)}).IsIso excludedMinorElem := by
  unfold splitExclMinorS3 vecS3
  exact contract_zero_delete_four_isIso_excludedMinorElem vecS3Z (by decide) (by decide) (by decide)

theorem splitExclMinorS4_contract_delete_isIso :
    ((splitExclMinorS4 ／ {(0 : Fin 6)}) ＼ {(4 : Fin 6)}).IsIso excludedMinorElem := by
  unfold splitExclMinorS4 vecS4
  exact contract_zero_delete_four_isIso_excludedMinorElem vecS4Z (by decide) (by decide) (by decide)

private lemma not_isHyperplaneSplitMatroid_of_connected_hasIsoMinor_excludedMinorElem
    {α : Type*} {M : Matroid α} [M.Finite] [M.Connected]
    (hmin : M.HasIsoMinor excludedMinorElem) : ¬ IsHyperplaneSplitMatroid M := by
  intro hsp
  have hes : IsElementarySplit M :=
    (isSplitMatroid_iff_isElementarySplit_of_connected M).mp
      ((isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected M).mp hsp)
  have h12 : IsElementarySplit M ↔ ¬ M.HasIsoMinor excludedMinorElem :=
    (elementarySplit_four_equiv M).out 1 2
  exact h12.mp hes hmin

/-- None of $S_1, S_2, S_3, S_4$ satisfies `IsHyperplaneSplitMatroid`. -/
theorem not_isHyperplaneSplitMatroid_splitExclMinorS1 :
    ¬ IsHyperplaneSplitMatroid splitExclMinorS1 := by
  have _ : splitExclMinorS1.Connected := splitExclMinorS1_connected
  exact not_isHyperplaneSplitMatroid_of_connected_hasIsoMinor_excludedMinorElem
    ((contract_delete_isMinor splitExclMinorS1 {0} {4}).hasIsoMinor.trans
      splitExclMinorS1_contract_delete_isIso.hasIsoMinor)

theorem not_isHyperplaneSplitMatroid_splitExclMinorS2 :
    ¬ IsHyperplaneSplitMatroid splitExclMinorS2 := by
  have _ : splitExclMinorS2.Connected := splitExclMinorS2_connected
  exact not_isHyperplaneSplitMatroid_of_connected_hasIsoMinor_excludedMinorElem
    ((contract_delete_isMinor splitExclMinorS2 {0} {4}).hasIsoMinor.trans
      splitExclMinorS2_contract_delete_isIso.hasIsoMinor)

theorem not_isHyperplaneSplitMatroid_splitExclMinorS3 :
    ¬ IsHyperplaneSplitMatroid splitExclMinorS3 := by
  have _ : splitExclMinorS3.Connected := splitExclMinorS3_connected
  exact not_isHyperplaneSplitMatroid_of_connected_hasIsoMinor_excludedMinorElem
    ((contract_delete_isMinor splitExclMinorS3 {0} {4}).hasIsoMinor.trans
      splitExclMinorS3_contract_delete_isIso.hasIsoMinor)

theorem not_isHyperplaneSplitMatroid_splitExclMinorS4 :
    ¬ IsHyperplaneSplitMatroid splitExclMinorS4 := by
  have _ : splitExclMinorS4.Connected := splitExclMinorS4_connected
  exact not_isHyperplaneSplitMatroid_of_connected_hasIsoMinor_excludedMinorElem
    ((contract_delete_isMinor splitExclMinorS4 {0} {4}).hasIsoMinor.trans
      splitExclMinorS4_contract_delete_isIso.hasIsoMinor)

end ExcludedMinorsS1ToS4

section SmallMatroidsAreSplit

variable {α : Type*}

private lemma iso_ncard_eq_local {γ δ : Type*} {A : Matroid γ} {B : Matroid δ} (e : A.Iso B) :
    A.E.ncard = B.E.ncard :=
  ncard_congr (fun x hx ↦ (e.toEquiv ⟨x, hx⟩).1) (fun x hx ↦ (e.toEquiv ⟨x, hx⟩).2)
    (fun _ _ _ _ h ↦ Subtype.mk.inj (e.toEquiv.injective (Subtype.ext h)))
    (fun y hy ↦ ⟨(e.toEquiv.symm ⟨y, hy⟩).1, (e.toEquiv.symm ⟨y, hy⟩).2,
      congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)⟩)

private lemma excludedMinorElem_ncard : excludedMinorElem.E.ncard = 4 := by
  simp [excludedMinorElem_ground]

private lemma not_connected_excludedMinorElem : ¬ excludedMinorElem.Connected := by
  intro hconn
  rw [connected_iff] at hconn
  have hsep : excludedMinorElem.IsSeparator {Sum.inl (Sum.inl (0 : Fin 1))} :=
    ⟨by rw [excludedMinorElem_ground]; exact subset_univ _, fun I _ ↦ by
      rw [excludedMinorElem_def, sum_indep_iff, sum_indep_iff, sum_indep_iff, sum_indep_iff,
        sum_indep_iff, sum_indep_iff]
      have h0 : Sum.inl ⁻¹' (Sum.inl ⁻¹' (I ∩ {Sum.inl (Sum.inl (0 : Fin 1))})) =
          Sum.inl ⁻¹' (Sum.inl ⁻¹' I) := by ext x; fin_cases x; simp
      have h1 : Sum.inr ⁻¹' (Sum.inl ⁻¹' (I ∩ {Sum.inl (Sum.inl (0 : Fin 1))})) = ∅ := by
        ext x; simp
      have h2 : Sum.inr ⁻¹' (I ∩ {Sum.inl (Sum.inl (0 : Fin 1))}) = ∅ := by ext x; simp
      have h3 : Sum.inl ⁻¹' (Sum.inl ⁻¹' (I \ {Sum.inl (Sum.inl (0 : Fin 1))})) = ∅ := by
        ext x; fin_cases x; simp
      have h4 : Sum.inr ⁻¹' (Sum.inl ⁻¹' (I \ {Sum.inl (Sum.inl (0 : Fin 1))})) =
          Sum.inr ⁻¹' (Sum.inl ⁻¹' I) := by ext x; simp [Sum.inl.injEq]
      have h5 : Sum.inr ⁻¹' (I \ {Sum.inl (Sum.inl (0 : Fin 1))}) = Sum.inr ⁻¹' I := by
        ext x; simp
      rw [h0, h1, h2, h3, h4, h5]; simp [and_assoc]⟩
  rcases hconn hsep with h0 | hgr
  · exact singleton_ne_empty _ h0
  · have : (Sum.inr (0 : Fin 1) : (Fin 1 ⊕ Fin 2) ⊕ Fin 1) ∈
        ({Sum.inl (Sum.inl (0 : Fin 1))} : Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1)) :=
      hgr ▸ (by rw [excludedMinorElem_ground]; exact mem_univ _)
    simp at this

private lemma not_connected_contractElem_isIso_excludedMinorElem {L : Matroid α}
    [L.Connected] (hcard : L.E.ncard = 5) {x : α} (_hxE : x ∈ L.E) :
    ¬ (L ／ {x}).IsIso excludedMinorElem := by
  intro hIso
  obtain ⟨e⟩ := hIso
  have hcol_ex : excludedMinorElem.IsColoop (Sum.inr 0) := by
    rw [← dual_isLoop_iff_isColoop, ← singleton_dep, dep_iff, dual_ground,
      excludedMinorElem_ground, and_iff_left (subset_univ _), excludedMinorElem_def,
      sum_dual, sum_dual, unif_dual_eq (by omega), sum_indep_iff, sum_indep_iff, unif_indep_iff]
    intro h
    have h1 := h.2
    rw [unif_dual_eq (by omega), unif_indep_iff] at h1
    have hsub : Sum.inr ⁻¹' ({Sum.inr (0 : Fin 1)} : Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1)) = {0} := by
      ext a; fin_cases a; simp
    rw [hsub, encard_singleton] at h1
    norm_num at h1
  let c : (L ／ {x}).E := e.toEquiv.symm ⟨Sum.inr 0, by simp⟩
  have hcol_c : (L ／ {x}).IsColoop c.1 := by
    rw [← dual_isLoop_iff_isColoop, ← singleton_dep, dep_iff, singleton_subset_iff,
      and_iff_left (by rw [dual_ground]; exact c.2)]
    intro hind
    have h1 := (e.dual.indep_image_iff (singleton_subset_iff.mpr c.2)).mpr hind
    have himg : e.dual.image {c.1} = {Sum.inr 0} := by
      rw [e.dual_image, Iso.image_def]
      ext y; simp only [mem_image, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨b, hb_c, rfl⟩, rfl⟩
        have hb_eq : b = c := Subtype.ext hb_c
        rw [hb_eq]
        exact congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨Sum.inr 0, by simp⟩)
      · rintro rfl
        exact ⟨e.toEquiv c, ⟨c, rfl, rfl⟩,
          congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨Sum.inr 0, by simp⟩)⟩
    rw [himg] at h1
    exact (dual_isLoop_iff_isColoop.mpr hcol_ex).dep.not_indep h1
  have hcol_L : L.IsColoop c.1 := ((contract_isColoop_iff).mp hcol_c).1
  rw [hcol_L.eq_singleton_of_connected, ncard_singleton] at hcard; omega

private lemma isHyperplaneSplitMatroid_of_connected_ncard_le_five {K : Matroid α} [K.Finite]
    [K.Connected] (hcard : K.E.ncard ≤ 5) : IsHyperplaneSplitMatroid K := by
  by_cases h3 : K.E.ncard ≤ 3
  · exact isHyperplaneSplitMatroid_of_isUniform (isUniform_of_connected_ncard_le_three h3)
  · rw [isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected,
      isSplitMatroid_iff_isElementarySplit_of_connected,
      isElementarySplit_iff_not_hasIsoMinor_excludedMinorElem]
    intro hhas
    obtain ⟨K', hK'K, hIso⟩ := hasIsoMinor_iff.mp hhas
    obtain ⟨e⟩ := hIso
    have hK'card : K'.E.ncard = 4 := (iso_ncard_eq_local e).trans excludedMinorElem_ncard
    by_cases h4 : K.E.ncard = 4
    · have hK'eq : K' = K :=
        (hK'K.eq_of_ground_subset
          (eq_of_subset_of_ncard_le hK'K.subset (by omega) K.ground_finite).symm.subset).symm
      subst hK'eq
      exact not_connected_excludedMinorElem (e.connected_iff.mp ‹K'.Connected›)
    · have h5 : K.E.ncard = 5 := by omega
      obtain ⟨C, D, hCE, hDE, hCD, rfl⟩ := hK'K.exists_eq_contract_delete_disjoint
      rw [delete_ground, contract_ground] at hK'card
      have hpart : ((K.E \ C) \ D).ncard + (C ∪ D).ncard = K.E.ncard := by
        have hEq : K.E \ (C ∪ D) = (K.E \ C) \ D := (sdiff_sdiff _ _ _).symm
        rw [← hEq]
        exact ncard_sdiff_add_ncard_of_subset (union_subset hCE hDE) K.ground_finite
      rw [hK'card, h5] at hpart
      obtain ⟨x, hxCD⟩ := ncard_eq_one.mp (by omega : (C ∪ D).ncard = 1)
      by_cases hxC : x ∈ C
      · have hCeq : C = {x} := Subset.antisymm (fun z hz ↦ hxCD ▸ Or.inl hz)
          (singleton_subset_iff.mpr hxC)
        have hDeq : D = ∅ := by
          ext z; simp only [mem_empty_iff_false, iff_false]; intro hzD
          have hzx : z = x := mem_singleton_iff.mp (hxCD ▸ Or.inr hzD)
          exact Set.disjoint_left.mp hCD hxC (hzx ▸ hzD)
        subst hCeq hDeq
        rw [delete_empty] at e
        exact not_connected_contractElem_isIso_excludedMinorElem h5 (hCE hxC) ⟨e⟩
      · have hxD : x ∈ D := (hxCD ▸ mem_singleton x : x ∈ C ∪ D).resolve_left hxC
        have hDeq : D = {x} := Subset.antisymm (fun z hz ↦ hxCD ▸ Or.inr hz)
          (singleton_subset_iff.mpr hxD)
        have hCeq : C = ∅ := by
          ext z; simp only [mem_empty_iff_false, iff_false]; intro hzC
          have hzx : z = x := mem_singleton_iff.mp (hxCD ▸ Or.inl hzC)
          exact Set.disjoint_left.mp hCD hzC (hzx ▸ hxD)
        subst hCeq hDeq
        rw [contract_empty] at e
        have _ : K✶.Connected := dual_connected_iff.mpr ‹K.Connected›
        have hdual_card : K✶.E.ncard = 5 := by rw [dual_ground]; exact h5
        have hdual_iso : (K✶ ／ {x}).IsIso excludedMinorElem := by
          have hd := e.dual
          rw [dual_delete] at hd
          exact IsIso.trans ⟨hd⟩ excludedMinorElem_dual_isIso
        exact not_connected_contractElem_isIso_excludedMinorElem hdual_card
          (by rw [dual_ground]; exact hDE hxD) hdual_iso

/-- Every finite matroid on at most `5` elements satisfies `IsHyperplaneSplitMatroid`. -/
theorem isHyperplaneSplitMatroid_of_ncard_le_five {K : Matroid α} [K.Finite]
    (hcard : K.E.ncard ≤ 5) : IsHyperplaneSplitMatroid K := by
  by_cases hconn : K.Connected
  · exact isHyperplaneSplitMatroid_of_connected_ncard_le_five hcard
  · rw [isHyperplaneSplitMatroid_iff_forall_connectedComponents]
    have hcomp_lt : ∀ C ∈ K.connectedComponents, C.ncard ≤ 4 := by
      intro C hC
      have hCsep : K.IsSeparator C := isSeparator_of_mem_connectedComponents hC
      have hCconn : (K ↾ C).Connected := restrict_connected_of_mem_connectedComponents hC
      have hCneE : C ≠ K.E := by
        rintro rfl
        rw [restrict_ground_eq_self] at hCconn
        exact hconn hCconn
      have hlt := ncard_lt_ncard (ssubset_of_subset_of_ne hCsep.subset_ground hCneE) K.ground_finite
      omega
    refine ⟨fun C hC ↦ ?_, ⟨fun ⟨C₁, hC₁, hn₁⟩ ⟨C₂, hC₂, hn₂⟩ ↦ Subtype.ext ?_⟩⟩
    · have _ : (K ↾ C).Finite :=
        ⟨(K.set_finite C (subset_ground_of_mem_connectedComponents hC)).to_subtype⟩
      have _ : (K ↾ C).Connected := restrict_connected_of_mem_connectedComponents hC
      exact isHyperplaneSplitMatroid_of_connected_ncard_le_five
        (by rw [restrict_ground_eq]; exact (hcomp_lt C hC).trans (by omega))
    · by_contra hC₁₂
      have _ : (K ↾ C₁).Finite :=
        ⟨(K.set_finite C₁ (subset_ground_of_mem_connectedComponents hC₁)).to_subtype⟩
      have _ : (K ↾ C₂).Finite :=
        ⟨(K.set_finite C₂ (subset_ground_of_mem_connectedComponents hC₂)).to_subtype⟩
      have _ : (K ↾ C₁).Connected := restrict_connected_of_mem_connectedComponents hC₁
      have _ : (K ↾ C₂).Connected := restrict_connected_of_mem_connectedComponents hC₂
      have hc₁ : 4 ≤ C₁.ncard := by
        by_contra hlt; apply hn₁
        exact isUniform_of_connected_ncard_le_three (by rw [restrict_ground_eq]; omega)
      have hc₂ : 4 ≤ C₂.ncard := by
        by_contra hlt; apply hn₂
        exact isUniform_of_connected_ncard_le_three (by rw [restrict_ground_eq]; omega)
      have hdisj : Disjoint C₁ C₂ := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        obtain ⟨e₁, _, rfl⟩ := mem_connectedComponents_iff.mp hC₁
        obtain ⟨e₂, _, rfl⟩ := mem_connectedComponents_iff.mp hC₂
        apply hC₁₂
        ext w
        exact ⟨fun hw ↦ ⟨hw.1, hz2.2.trans (hz1.2.symm.trans hw.2)⟩,
          fun hw ↦ ⟨hw.1, hz1.2.trans (hz2.2.symm.trans hw.2)⟩⟩
      have hun_le := ncard_le_ncard (union_subset (subset_ground_of_mem_connectedComponents hC₁)
        (subset_ground_of_mem_connectedComponents hC₂)) K.ground_finite
      rw [ncard_union_eq hdisj (K.set_finite C₁ (subset_ground_of_mem_connectedComponents hC₁))
        (K.set_finite C₂ (subset_ground_of_mem_connectedComponents hC₂))] at hun_le
      omega

/-- Every finite matroid on at most `5` elements is a split matroid (`IsSplitMatroid`). -/
theorem isSplitMatroid_of_ncard_le_five {K : Matroid α} [K.Finite]
    (hcard : K.E.ncard ≤ 5) : IsSplitMatroid K :=
  (isHyperplaneSplitMatroid_iff_isSplitMatroid K).mp
    (isHyperplaneSplitMatroid_of_ncard_le_five hcard)

/-- Backward direction helper: any matroid isomorphic to a `6`-element non-split matroid is a
minor-minimal non-split matroid. -/
theorem excludedMinor_backward_of_six_connected {M : Matroid α} [M.Finite]
    {S : Matroid (Fin 6)} [S.Finite] (hSnot : ¬ IsHyperplaneSplitMatroid S)
    (hScard : S.E.ncard = 6) (hIso : M.IsIso S) :
    ¬ IsHyperplaneSplitMatroid M ∧
      ∀ N : Matroid α, N ≤m M → N ≠ M → IsHyperplaneSplitMatroid N := by
  refine ⟨(isIso_isHyperplaneSplitMatroid_iff hIso).not.mpr hSnot, fun N hNM hneN ↦ ?_⟩
  obtain ⟨e⟩ := hIso
  have hhas : S.HasIsoMinor N :=
    HasIsoMinor.trans ⟨S, IsMinor.refl, ⟨e.symm⟩⟩ hNM.hasIsoMinor
  obtain ⟨N', hN's, hN'iso⟩ := hasIsoMinor_iff.mp hhas
  have hne' : N' ≠ S := fun hEq ↦ hneN (by
    subst hEq
    obtain ⟨e'⟩ := hN'iso
    have hcard : N.E.ncard = M.E.ncard := by
      rw [← iso_ncard_eq_local e', iso_ncard_eq_local e]
    exact (hNM.eq_of_ground_subset
      (eq_of_subset_of_ncard_le hNM.subset (by omega) M.ground_finite).symm.subset).symm)
  have _ : N'.Finite := ⟨S.ground_finite.subset hN's.subset⟩
  have hlt : N'.E.ncard < S.E.ncard :=
    ncard_lt_ncard (ssubset_of_subset_of_ne hN's.subset fun hEq ↦ hne'
      (hN's.eq_of_ground_subset hEq.symm.subset).symm) S.ground_finite
  exact (isIso_isHyperplaneSplitMatroid_iff hN'iso).mp
    (isHyperplaneSplitMatroid_of_ncard_le_five (by omega))

end SmallMatroidsAreSplit

section FrameRecognition

variable {α : Type*}

private lemma iso_vectorMatroid_of_basis_lines {M : Matroid α} [M.Finite]
    (vZ : Fin 6 → Fin 3 → ℤ) (g : Fin 6 ≃ M.E) (hrank : M.rank = 3)
    (hv0 : ∀ i : Fin 6, isNonzeroZ (vZ i) = true)
    (h1 : ∀ i : Fin 6, M.Indep {(g i).1})
    (h2 : ∀ i j : Fin 6, i < j →
      (M.Indep {(g i).1, (g j).1} ↔ isPairIndepZ (vZ i) (vZ j) = true))
    (h3 : ∀ i j k : Fin 6, i < j → j < k →
      (M.Indep {(g i).1, (g j).1, (g k).1} ↔ det3Z (vZ i) (vZ j) (vZ k) ≠ 0)) :
    M.IsIso (vectorMatroid ℚ (fun i j ↦ (vZ i j : ℚ)) Set.univ) := by
  let v : Fin 6 → Fin 3 → ℚ := fun i j ↦ (vZ i j : ℚ)
  let f : (vectorMatroid ℚ v Set.univ).E ≃ M.E :=
    { toFun := fun i ↦ g i.1, invFun := fun x ↦ ⟨g.symm x, mem_univ _⟩,
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (g.symm_apply_apply i),
      right_inv := fun x ↦ g.apply_symm_apply x }
  refine ⟨(Iso.ofForallIndep f fun I ↦ ?_).symm⟩
  let S : Set (Fin 6) := Subtype.val '' I
  have hSfin : S.Finite := Set.toFinite S
  have himg_eq : (Subtype.val '' (f '' I) : Set α) = (fun i ↦ (g i).1) '' S := by
    ext x; constructor
    · rintro ⟨_, ⟨i, hiI, rfl⟩, rfl⟩; exact ⟨i.1, ⟨i, hiI, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨i, hiI, rfl⟩, rfl⟩; exact ⟨f i, ⟨i, hiI, rfl⟩, rfl⟩
  rw [himg_eq]
  change (vectorMatroid ℚ v Set.univ).Indep S ↔ M.Indep ((fun i ↦ (g i).1) '' S)
  have hginj : Function.Injective (fun i : Fin 6 ↦ (g i).1) :=
    fun _ _ h ↦ g.injective (Subtype.ext h)
  rcases Nat.lt_trichotomy S.ncard 1 with h0c | h1c | hge2
  · have hS0 : S = ∅ := (ncard_eq_zero hSfin).mp (by omega)
    rw [hS0]; simp [M.empty_indep]
  · obtain ⟨a, haEq⟩ := ncard_eq_one.mp h1c
    rw [haEq, image_singleton, vectorMatroid_fin6_indep_singleton, ← isNonzeroZ_iff]
    exact iff_of_true (hv0 a) (h1 a)
  · by_cases h2c : S.ncard = 2
    · obtain ⟨a, b, hab, habEq⟩ := ncard_eq_two.mp h2c
      rw [habEq, image_pair]
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [vectorMatroid_fin6_indep_pair v hab, isPairIndepZ_eq, h2 a b hlt]
      · rw [pair_comm a b, pair_comm (g a).1 (g b).1,
          vectorMatroid_fin6_indep_pair v hab.symm, isPairIndepZ_eq, h2 b a hlt]
    · by_cases h3c : S.ncard = 3
      · obtain ⟨a, haS⟩ := nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
        have hS1card : (S \ {a}).ncard = 2 := by
          have h := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr haS) hSfin
          rw [ncard_singleton] at h; omega
        obtain ⟨b, c, hbc, hSbc⟩ := ncard_eq_two.mp hS1card
        have hab : a ≠ b := fun h ↦ by
          have : b ∈ S \ {a} := hSbc ▸ Or.inl rfl
          exact this.2 h.symm
        have hac : a ≠ c := fun h ↦ by
          have : c ∈ S \ {a} := hSbc ▸ Or.inr rfl
          exact this.2 h.symm
        have hSeq : S = {a, b, c} := by rw [← insert_sdiff_self_of_mem haS, hSbc]
        rw [hSeq, image_insert_eq, image_pair]
        have hperm : ∀ x y z : Fin 6,
            ({x, y, z} : Set (Fin 6)) = {a, b, c} →
            ({(g x).1, (g y).1, (g z).1} : Set α) = {(g a).1, (g b).1, (g c).1} →
            x < y → y < z →
            ((vectorMatroid ℚ v Set.univ).Indep {a, b, c} ↔
              M.Indep {(g a).1, (g b).1, (g c).1}) := by
          intro x y z hset1 hset2 hxy hyz
          rw [← hset1, ← hset2, vectorMatroid_fin6_indep_triple v hxy.ne (hxy.trans hyz).ne hyz.ne,
            det3Q_cast_int_ne_zero, h3 x y z hxy hyz]
        rcases lt_or_gt_of_ne hab with h_ab | h_ba <;>
          rcases lt_or_gt_of_ne hac with h_ac | h_ca <;>
          rcases lt_or_gt_of_ne hbc with h_bc | h_cb
        · exact hperm a b c rfl rfl h_ab h_bc
        · exact hperm a c b (by ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
            (by ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto) h_ac h_cb
        · exfalso; exact (h_ab.trans h_bc).asymm h_ca
        · exact hperm c a b (by ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
            (by ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto) h_ca h_ab
        · exact hperm b a c (by ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
            (by ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto) h_ba h_ac
        · exfalso; exact (h_ba.trans h_ac).asymm h_cb
        · exact hperm b c a (by ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
            (by ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto) h_bc h_ca
        · exact hperm c b a (by ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
            (by ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto) h_cb h_ba
      · have hge4 : 4 ≤ S.ncard := by omega
        refine iff_of_false (vectorMatroid_fin6_not_indep_of_four_le v hge4) fun hind ↦ ?_
        have hle := M.rk_le_rank ((fun i ↦ (g i).1) '' S)
        rw [hind.rk_eq_ncard, ncard_image_of_injective S hginj, hrank] at hle
        omega

private lemma iso_vectorMatroid_of_six_frame {M : Matroid α} [M.Finite]
    (vZ : Fin 6 → Fin 3 → ℤ) (g : Fin 6 ≃ M.E)
    (hv0 : ∀ i : Fin 6, isNonzeroZ (vZ i) = true)
    (hv01 : isPairIndepZ (vZ 0) (vZ 1) = false)
    (hv_p01 : isPairIndepZ (vZ 0) (vZ 2) = true ∧ isPairIndepZ (vZ 0) (vZ 3) = true ∧
      isPairIndepZ (vZ 1) (vZ 2) = true ∧ isPairIndepZ (vZ 1) (vZ 3) = true)
    (hv_p45 : ∀ i : Fin 4,
      isPairIndepZ (vZ i.castSucc.castSucc) (vZ 4) = true ∧
      isPairIndepZ (vZ i.castSucc.castSucc) (vZ 5) = true)
    (hv45 : isPairIndepZ (vZ 4) (vZ 5) = true)
    (hv_line : ∀ i j k : Fin 4, i < j → j < k →
      det3Z (vZ i.castSucc.castSucc) (vZ j.castSucc.castSucc) (vZ k.castSucc.castSucc) = 0)
    (hv_ext : ∀ i j : Fin 4, i < j → ∀ t : Fin 6, t = 4 ∨ t = 5 →
      (det3Z (vZ i.castSucc.castSucc) (vZ j.castSucc.castSucc) (vZ t) ≠ 0 ↔
        isPairIndepZ (vZ i.castSucc.castSucc) (vZ j.castSucc.castSucc) = true))
    (hrank : M.rank = 3) (h1 : ∀ i : Fin 6, M.Indep {(g i).1})
    (h01 : ¬ M.Indep {(g 0).1, (g 1).1})
    (h02 : M.Indep {(g 0).1, (g 2).1}) (h03 : M.Indep {(g 0).1, (g 3).1})
    (h12 : M.Indep {(g 1).1, (g 2).1}) (h13 : M.Indep {(g 1).1, (g 3).1})
    (h23 : M.Indep {(g 2).1, (g 3).1} ↔ isPairIndepZ (vZ 2) (vZ 3) = true)
    (h45 : M.Indep {(g 4).1, (g 5).1})
    (hrk0123 : M.rk {(g 0).1, (g 1).1, (g 2).1, (g 3).1} = 2)
    (h4cl : (g 4).1 ∉ M.closure {(g 0).1, (g 1).1, (g 2).1, (g 3).1})
    (h5cl : (g 5).1 ∉ M.closure {(g 0).1, (g 1).1, (g 2).1, (g 3).1})
    (h45_tri : ∀ i : Fin 4,
      M.Indep {(g i.castSucc.castSucc).1, (g 4).1, (g 5).1} ↔
        det3Z (vZ i.castSucc.castSucc) (vZ 4) (vZ 5) ≠ 0) :
    M.IsIso (vectorMatroid ℚ (fun i j ↦ (vZ i j : ℚ)) Set.univ) := by
  let P : Fin 6 → α := fun i ↦ (g i).1
  have hP_inj : Function.Injective P := fun _ _ h ↦ g.injective (Subtype.ext h)
  have hmem4 : ∀ i : Fin 6, i.1 < 4 → P i ∈ ({P 0, P 1, P 2, P 3} : Set α) := by
    intro i hi4
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd hi4 (by decide)
    · exact absurd hi4 (by decide)
  have hcl_sub : ∀ {i : Fin 6}, i.1 < 4 →
      M.closure {P i} ⊆ M.closure {P 0, P 1, P 2, P 3} := fun {i} hi4 ↦
    M.closure_subset_closure (singleton_subset_iff.mpr (hmem4 i hi4))
  have hcl_sub2 : ∀ {i j : Fin 6}, i.1 < 4 → j.1 < 4 →
      M.closure {P i, P j} ⊆ M.closure {P 0, P 1, P 2, P 3} := fun {i j} hi4 hj4 ↦
    M.closure_subset_closure fun x hx ↦ by
      rcases hx with rfl | hx
      · exact hmem4 i hi4
      · exact (mem_singleton_iff.mp hx) ▸ hmem4 j hj4
  have h_pair_4 : ∀ i : Fin 4, M.Indep {P i.castSucc.castSucc, P 4} := fun i ↦ by
    have hnot : P 4 ∉ M.closure {P i.castSucc.castSucc} :=
      fun hmem ↦ h4cl (hcl_sub i.2 hmem)
    have hne : P 4 ≠ P i.castSucc.castSucc := hP_inj.ne (Fin.ne_of_val_ne (by simp; omega))
    rw [pair_comm]
    exact ((h1 i.castSucc.castSucc).insert_indep_iff_of_notMem hne).mpr ⟨(g 4).2, hnot⟩
  have h_pair_5 : ∀ i : Fin 4, M.Indep {P i.castSucc.castSucc, P 5} := fun i ↦ by
    have hnot : P 5 ∉ M.closure {P i.castSucc.castSucc} :=
      fun hmem ↦ h5cl (hcl_sub i.2 hmem)
    have hne : P 5 ≠ P i.castSucc.castSucc := hP_inj.ne (Fin.ne_of_val_ne (by simp; omega))
    rw [pair_comm]
    exact ((h1 i.castSucc.castSucc).insert_indep_iff_of_notMem hne).mpr ⟨(g 5).2, hnot⟩
  have h_pair : ∀ i j : Fin 6, i < j →
      (M.Indep {P i, P j} ↔ isPairIndepZ (vZ i) (vZ j) = true) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact iff_of_false h01 (by change ¬ isPairIndepZ (vZ 0) (vZ 1) = true; rw [hv01]; decide)
    · exact iff_of_true h02 hv_p01.1
    · exact iff_of_true h03 hv_p01.2.1
    · exact iff_of_true (h_pair_4 0) (hv_p45 0).1
    · exact iff_of_true (h_pair_5 0) (hv_p45 0).2
    · exact iff_of_true h12 hv_p01.2.2.1
    · exact iff_of_true h13 hv_p01.2.2.2
    · exact iff_of_true (h_pair_4 1) (hv_p45 1).1
    · exact iff_of_true (h_pair_5 1) (hv_p45 1).2
    · exact h23
    · exact iff_of_true (h_pair_4 2) (hv_p45 2).1
    · exact iff_of_true (h_pair_5 2) (hv_p45 2).2
    · exact iff_of_true (h_pair_4 3) (hv_p45 3).1
    · exact iff_of_true (h_pair_5 3) (hv_p45 3).2
    · exact iff_of_true h45 hv45
  refine iso_vectorMatroid_of_basis_lines vZ g hrank hv0 h1 h_pair fun i j k hij hjk ↦ ?_
  by_cases hk4 : k.1 < 4
  · let i' : Fin 4 := ⟨i.1, Nat.lt_trans hij (Nat.lt_trans hjk hk4)⟩
    let j' : Fin 4 := ⟨j.1, Nat.lt_trans hjk hk4⟩
    let k' : Fin 4 := ⟨k.1, hk4⟩
    have hsub : ({P i, P j, P k} : Set α) ⊆ {P 0, P 1, P 2, P 3} := by
      intro x hx
      rcases hx with rfl | rfl | hx
      · exact hmem4 i (Nat.lt_trans hij (Nat.lt_trans hjk hk4))
      · exact hmem4 j (Nat.lt_trans hjk hk4)
      · exact (mem_singleton_iff.mp hx) ▸ hmem4 k hk4
    have hdep : ¬ M.Indep {P i, P j, P k} := fun hind ↦ by
      have hcard : ({P i, P j, P k} : Set α).ncard = 3 := by
        rw [ncard_insert_of_notMem (by simp [hP_inj.ne hij.ne, hP_inj.ne (hij.trans hjk).ne]),
          ncard_pair (hP_inj.ne hjk.ne)]
      have hle := M.rk_mono hsub
      rw [hind.rk_eq_ncard, hcard, hrk0123] at hle; omega
    have hz := hv_line i' j' k' hij hjk
    have hi_eq : i'.castSucc.castSucc = i := Fin.ext rfl
    have hj_eq : j'.castSucc.castSucc = j := Fin.ext rfl
    have hk_eq : k'.castSucc.castSucc = k := Fin.ext rfl
    rw [hi_eq, hj_eq, hk_eq] at hz
    exact iff_of_false hdep (not_not.mpr hz)
  · by_cases hj4 : j.1 < 4
    · let i' : Fin 4 := ⟨i.1, Nat.lt_trans hij hj4⟩
      let j' : Fin 4 := ⟨j.1, hj4⟩
      have hk45 : k = 4 ∨ k = 5 := by rcases k with ⟨k, hk⟩; omega
      have hnot_cl : P k ∉ M.closure {P i, P j} := by
        have h_cl_k : P k ∉ M.closure {P 0, P 1, P 2, P 3} := by
          rcases hk45 with rfl | rfl <;> assumption
        exact fun hmem ↦ h_cl_k (hcl_sub2 i'.2 j'.2 hmem)
      have h_ins_iff : M.Indep {P i, P j, P k} ↔ M.Indep {P i, P j} := by
        have hset : ({P i, P j, P k} : Set α) = insert (P k) {P i, P j} := by
          ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto
        rw [hset]
        constructor
        · exact fun h ↦ h.subset (fun x hx ↦ by
            rcases hx with rfl | hx
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (mem_singleton_iff.mp hx)))
        · intro hij_ind
          have hne : P k ∉ ({P i, P j} : Set α) := by
            simp only [mem_insert_iff, mem_singleton_iff, not_or]
            exact ⟨hP_inj.ne (hij.trans hjk).ne.symm, hP_inj.ne hjk.ne.symm⟩
          exact (hij_ind.insert_indep_iff_of_notMem hne).mpr ⟨(g k).2, hnot_cl⟩
      have hext := hv_ext i' j' hij k hk45
      have hi_eq : i'.castSucc.castSucc = i := Fin.ext rfl
      have hj_eq : j'.castSucc.castSucc = j := Fin.ext rfl
      rw [hi_eq, hj_eq] at hext
      rw [h_ins_iff, h_pair i j hij, hext]
    · have hi4 : i.1 < 4 := by
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩; omega
      have hj_eq : j = 4 := by rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩; omega
      have hk_eq : k = 5 := by rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩; omega
      subst hj_eq hk_eq
      exact h45_tri ⟨i.1, hi4⟩

/-- Frame recognition theorem for $S_1$. -/
theorem iso_splitExclMinorS1_of_frame {M : Matroid α} [M.Finite] (g : Fin 6 ≃ M.E)
    (hrank : M.rank = 3) (h1 : ∀ i : Fin 6, M.Indep {(g i).1})
    (h01 : ¬ M.Indep {(g 0).1, (g 1).1})
    (h02 : M.Indep {(g 0).1, (g 2).1}) (h03 : M.Indep {(g 0).1, (g 3).1})
    (h12 : M.Indep {(g 1).1, (g 2).1}) (h13 : M.Indep {(g 1).1, (g 3).1})
    (h23 : ¬ M.Indep {(g 2).1, (g 3).1}) (h45 : M.Indep {(g 4).1, (g 5).1})
    (hrk0123 : M.rk {(g 0).1, (g 1).1, (g 2).1, (g 3).1} = 2)
    (h4cl : (g 4).1 ∉ M.closure {(g 0).1, (g 1).1, (g 2).1, (g 3).1})
    (h5cl : (g 5).1 ∉ M.closure {(g 0).1, (g 1).1, (g 2).1, (g 3).1})
    (h045 : M.Indep {(g 0).1, (g 4).1, (g 5).1}) (h145 : M.Indep {(g 1).1, (g 4).1, (g 5).1})
    (h245 : M.Indep {(g 2).1, (g 4).1, (g 5).1}) (h345 : M.Indep {(g 3).1, (g 4).1, (g 5).1}) :
    M.IsIso splitExclMinorS1 := by
  unfold splitExclMinorS1 vecS1
  refine iso_vectorMatroid_of_six_frame vecS1Z g (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hrank h1 h01 h02 h03 h12 h13
    (iff_of_false h23 (by decide)) h45 hrk0123 h4cl h5cl fun i ↦ ?_
  fin_cases i
  · exact iff_of_true h045 (by decide)
  · exact iff_of_true h145 (by decide)
  · exact iff_of_true h245 (by decide)
  · exact iff_of_true h345 (by decide)

/-- Frame recognition theorem for $S_2$. -/
theorem iso_splitExclMinorS2_of_frame {M : Matroid α} [M.Finite] (g : Fin 6 ≃ M.E)
    (hrank : M.rank = 3) (h1 : ∀ i : Fin 6, M.Indep {(g i).1})
    (h01 : ¬ M.Indep {(g 0).1, (g 1).1})
    (h02 : M.Indep {(g 0).1, (g 2).1}) (h03 : M.Indep {(g 0).1, (g 3).1})
    (h12 : M.Indep {(g 1).1, (g 2).1}) (h13 : M.Indep {(g 1).1, (g 3).1})
    (h23 : M.Indep {(g 2).1, (g 3).1}) (h45 : M.Indep {(g 4).1, (g 5).1})
    (hrk0123 : M.rk {(g 0).1, (g 1).1, (g 2).1, (g 3).1} = 2)
    (h4cl : (g 4).1 ∉ M.closure {(g 0).1, (g 1).1, (g 2).1, (g 3).1})
    (h5cl : (g 5).1 ∉ M.closure {(g 0).1, (g 1).1, (g 2).1, (g 3).1})
    (h045 : ¬ M.Indep {(g 0).1, (g 4).1, (g 5).1})
    (h145 : ¬ M.Indep {(g 1).1, (g 4).1, (g 5).1})
    (h245 : M.Indep {(g 2).1, (g 4).1, (g 5).1}) (h345 : M.Indep {(g 3).1, (g 4).1, (g 5).1}) :
    M.IsIso splitExclMinorS2 := by
  unfold splitExclMinorS2 vecS2
  refine iso_vectorMatroid_of_six_frame vecS2Z g (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hrank h1 h01 h02 h03 h12 h13
    (iff_of_true h23 (by decide)) h45 hrk0123 h4cl h5cl fun i ↦ ?_
  fin_cases i
  · exact iff_of_false h045 (by decide)
  · exact iff_of_false h145 (by decide)
  · exact iff_of_true h245 (by decide)
  · exact iff_of_true h345 (by decide)

/-- Frame recognition theorem for $S_3$. -/
theorem iso_splitExclMinorS3_of_frame {M : Matroid α} [M.Finite] (g : Fin 6 ≃ M.E)
    (hrank : M.rank = 3) (h1 : ∀ i : Fin 6, M.Indep {(g i).1})
    (h01 : ¬ M.Indep {(g 0).1, (g 1).1})
    (h02 : M.Indep {(g 0).1, (g 2).1}) (h03 : M.Indep {(g 0).1, (g 3).1})
    (h12 : M.Indep {(g 1).1, (g 2).1}) (h13 : M.Indep {(g 1).1, (g 3).1})
    (h23 : M.Indep {(g 2).1, (g 3).1}) (h45 : M.Indep {(g 4).1, (g 5).1})
    (hrk0123 : M.rk {(g 0).1, (g 1).1, (g 2).1, (g 3).1} = 2)
    (h4cl : (g 4).1 ∉ M.closure {(g 0).1, (g 1).1, (g 2).1, (g 3).1})
    (h5cl : (g 5).1 ∉ M.closure {(g 0).1, (g 1).1, (g 2).1, (g 3).1})
    (h045 : M.Indep {(g 0).1, (g 4).1, (g 5).1}) (h145 : M.Indep {(g 1).1, (g 4).1, (g 5).1})
    (h245 : ¬ M.Indep {(g 2).1, (g 4).1, (g 5).1})
    (h345 : M.Indep {(g 3).1, (g 4).1, (g 5).1}) :
    M.IsIso splitExclMinorS3 := by
  unfold splitExclMinorS3 vecS3
  refine iso_vectorMatroid_of_six_frame vecS3Z g (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hrank h1 h01 h02 h03 h12 h13
    (iff_of_true h23 (by decide)) h45 hrk0123 h4cl h5cl fun i ↦ ?_
  fin_cases i
  · exact iff_of_true h045 (by decide)
  · exact iff_of_true h145 (by decide)
  · exact iff_of_false h245 (by decide)
  · exact iff_of_true h345 (by decide)

/-- Frame recognition theorem for $S_4$. -/
theorem iso_splitExclMinorS4_of_frame {M : Matroid α} [M.Finite] (g : Fin 6 ≃ M.E)
    (hrank : M.rank = 3) (h1 : ∀ i : Fin 6, M.Indep {(g i).1})
    (h01 : ¬ M.Indep {(g 0).1, (g 1).1})
    (h02 : M.Indep {(g 0).1, (g 2).1}) (h03 : M.Indep {(g 0).1, (g 3).1})
    (h12 : M.Indep {(g 1).1, (g 2).1}) (h13 : M.Indep {(g 1).1, (g 3).1})
    (h23 : M.Indep {(g 2).1, (g 3).1}) (h45 : M.Indep {(g 4).1, (g 5).1})
    (hrk0123 : M.rk {(g 0).1, (g 1).1, (g 2).1, (g 3).1} = 2)
    (h4cl : (g 4).1 ∉ M.closure {(g 0).1, (g 1).1, (g 2).1, (g 3).1})
    (h5cl : (g 5).1 ∉ M.closure {(g 0).1, (g 1).1, (g 2).1, (g 3).1})
    (h045 : M.Indep {(g 0).1, (g 4).1, (g 5).1}) (h145 : M.Indep {(g 1).1, (g 4).1, (g 5).1})
    (h245 : M.Indep {(g 2).1, (g 4).1, (g 5).1}) (h345 : M.Indep {(g 3).1, (g 4).1, (g 5).1}) :
    M.IsIso splitExclMinorS4 := by
  unfold splitExclMinorS4 vecS4
  refine iso_vectorMatroid_of_six_frame vecS4Z g (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hrank h1 h01 h02 h03 h12 h13
    (iff_of_true h23 (by decide)) h45 hrk0123 h4cl h5cl fun i ↦ ?_
  fin_cases i
  · exact iff_of_true h045 (by decide)
  · exact iff_of_true h145 (by decide)
  · exact iff_of_true h245 (by decide)
  · exact iff_of_true h345 (by decide)

end FrameRecognition

end Papers.arxiv_2202_04371
