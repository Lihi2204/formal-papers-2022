module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Amigó, Angel Giménez, "A simplified
   algorithm for the topological entropy of multimodal maps", arXiv:2204.05722 (v1),
   https://arxiv.org/abs/2204.05722, DOI: https://doi.org/10.3390/e16020627. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05722.BoundaryExtensionBase

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Boundary-Anchored Extension and Theorem 3

Re-exports `Papers.arxiv_2204_05722.BoundaryExtensionBase` (Appendix background identities,
constructive boundary-anchored extension `extMap`, and erratum counterexample
`refute_appendix_nonwandering_decomp`) and formalizes Theorem 3
(`SIMPLIFIEDALGOarXiv2022.tex:571-573`, Appendix `L1194-1218`) of Amigó and Giménez,
*"A simplified algorithm for the topological entropy of multimodal maps"*, `arXiv:2204.05722v1`:

- Lower and upper iterate lap-number sandwiching (`lapNumber_le_lapNumber_extMap`,
  `lapNumber_extMap_le`).
- Repaired direct proof of Theorem 3 via Misiurewicz–Szlenk (`theorem3`).

## Source correspondence

- `SIMPLIFIEDALGOarXiv2022.tex:1182, 1191, 1198-1212`: re-exported from
  `BoundaryExtensionBase`.
- `SIMPLIFIEDALGOarXiv2022.tex:571-573`, `1194-1218`: `lapNumber_le_lapNumber_extMap`,
  `lapNumber_extMap_le`, `theorem3`, `refute_appendix_unextended_right_endpoint`.

## Formalization Notes

- `SIMPLIFIEDALGOarXiv2022.tex:1199-1200`: Choosing `b' = b` when `f(b) = a` (`l` odd) fails
  boundary-anchoring on `[a', b]` whenever `f(a) ≠ a` (`refute_appendix_unextended_right_endpoint`).
- `SIMPLIFIEDALGOarXiv2022.tex:1210-1212`: The Appendix nonwandering decomposition claim is false
  in general (`refute_appendix_nonwandering_decomp`, re-exported from `BoundaryExtensionBase`).
  Theorem 3 remains true and is proved directly via `lapNumber_extMap_le` and Misiurewicz–Szlenk.
-/

public section

namespace Papers.arxiv_2204_05722

open Set Filter Topology

/-! ### Lap-Number Sandwiching and Theorem 3 -/

section Theorem3

private lemma extMap_iterate_eq_of_mem_Icc {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {posShape : Bool}
    (hmaps : MapsTo f (Icc a b) (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) (n : ℕ) :
    (extMap f a b l posShape)^[n] x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact extMap_eqOn f a b l posShape (hmaps.iterate n hx)

/-- Lower lap-number bound: every turning point of `f^[n]` on `[a, b]` remains a turning point
of `(extMap f ...)^[n]` on `[a - 1, b + 1]`. -/
theorem lapNumber_le_lapNumber_extMap {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) (n : ℕ) :
    Dynamics.lapNumber (f^[n]) a b ≤
      Dynamics.lapNumber ((extMap f a b l posShape)^[n]) (a - 1) (b + 1) := by
  have hF := extMap_isMultimodal hf
  rw [hf.lapNumber_iterate_eq_one_add_ncard_critPts n,
    hF.lapNumber_iterate_eq_one_add_ncard_critPts n]
  have hsub : critPts f a b c n ⊆ critPts (extMap f a b l posShape) (a - 1) (b + 1) c n := by
    intro x hx
    rw [mem_critPts_iff] at hx ⊢
    obtain ⟨hx_ioo, μ, hμ, k, hfx⟩ := hx
    refine ⟨⟨by linarith [hx_ioo.1], by linarith [hx_ioo.2]⟩, μ, hμ, k, ?_⟩
    rw [extMap_iterate_eq_of_mem_Icc hf.hf_maps (Ioo_subset_Icc_self hx_ioo) μ]
    exact hfx
  exact Nat.add_le_add_left (Set.ncard_le_ncard hsub (hF.finite_critPts n)) 1

private lemma extMap_injOn_left_wing {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) :
    InjOn (extMap f a b l posShape) (Iic a) := by
  have hfa : f a ∈ Icc a b := hf.hf_maps ⟨le_rfl, hf.hab.le⟩
  intro x₁ hx₁ x₂ hx₂ heq
  rw [extMap_of_le_left f a b l posShape hx₁, extMap_of_le_left f a b l posShape hx₂] at heq
  cases posShape
  · simp only [Bool.false_eq_true, ↓reduceIte] at heq
    have hslope : f a < b + 1 := by linarith [hfa.2]
    nlinarith
  · simp only [↓reduceIte] at heq
    have hslope : a - 1 < f a := by linarith [hfa.1]
    nlinarith

private lemma extMap_injOn_right_wing {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) :
    InjOn (extMap f a b l posShape) (Ici b) := by
  have hfb : f b ∈ Icc a b := hf.hf_maps ⟨hf.hab.le, le_rfl⟩
  intro x₁ hx₁ x₂ hx₂ heq
  rw [extMap_of_right_le f hf.hab l posShape hx₁,
    extMap_of_right_le f hf.hab l posShape hx₂] at heq
  cases posShape
  · by_cases hodd : Odd l
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at heq
      have hslope : f b < b + 1 := by linarith [hfb.2]
      nlinarith
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at heq
      have hslope : a - 1 < f b := by linarith [hfb.1]
      nlinarith
  · by_cases hodd : Odd l
    · simp only [hodd, ↓reduceIte] at heq
      have hslope : a - 1 < f b := by linarith [hfb.1]
      nlinarith
    · simp only [hodd, ↓reduceIte] at heq
      have hslope : f b < b + 1 := by linarith [hfb.2]
      nlinarith

private lemma extMap_left_wing_step {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) {x : ℝ}
    (hx : x ∈ Ioo (a - 1) a) (hx_out : extMap f a b l posShape x ∉ Icc a b) :
    if posShape then extMap f a b l posShape x ∈ Ioo (a - 1) a
    else extMap f a b l posShape x ∈ Ioo b (b + 1) := by
  have hfa : f a ∈ Icc a b := hf.hf_maps ⟨le_rfl, hf.hab.le⟩
  rw [extMap_of_le_left f a b l posShape hx.2.le] at hx_out ⊢
  have h1 : 0 < a - x := by linarith [hx.2]
  have h2 : 0 < x - (a - 1) := by linarith [hx.1]
  cases posShape
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx_out ⊢
    have hlt : b < (a - x) * (b + 1) + (x - (a - 1)) * f a := by
      by_contra! hle
      have hge_a : a ≤ (a - x) * (b + 1) + (x - (a - 1)) * f a := by
        nlinarith [hf.hab, hfa.1]
      exact hx_out ⟨hge_a, hle⟩
    have hhi : (a - x) * (b + 1) + (x - (a - 1)) * f a < b + 1 := by nlinarith [hfa.2]
    exact ⟨hlt, hhi⟩
  · simp only [↓reduceIte] at hx_out ⊢
    have hlo : a - 1 < (a - x) * (a - 1) + (x - (a - 1)) * f a := by nlinarith [hfa.1]
    have hlt : (a - x) * (a - 1) + (x - (a - 1)) * f a < a := by
      by_contra! hge
      have hle_b : (a - x) * (a - 1) + (x - (a - 1)) * f a ≤ b := by
        nlinarith [hf.hab, hfa.2]
      exact hx_out ⟨hge, hle_b⟩
    exact ⟨hlo, hlt⟩

private lemma extMap_right_wing_step {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) {x : ℝ}
    (hx : x ∈ Ioo b (b + 1)) (hx_out : extMap f a b l posShape x ∉ Icc a b) :
    if posShape == decide (Odd l) then extMap f a b l posShape x ∈ Ioo (a - 1) a
    else extMap f a b l posShape x ∈ Ioo b (b + 1) := by
  have hfb : f b ∈ Icc a b := hf.hf_maps ⟨hf.hab.le, le_rfl⟩
  rw [extMap_of_right_le f hf.hab l posShape hx.1.le] at hx_out ⊢
  have h1 : 0 < (b + 1) - x := by linarith [hx.2]
  have h2 : 0 < x - b := by linarith [hx.1]
  have step_to_left
      (hx_out' : ¬ (((b + 1) - x) * f b + (x - b) * (a - 1) ∈ Icc a b)) :
      ((b + 1) - x) * f b + (x - b) * (a - 1) ∈ Ioo (a - 1) a := by
    have hlo : a - 1 < ((b + 1) - x) * f b + (x - b) * (a - 1) := by nlinarith [hfb.1]
    have hlt : ((b + 1) - x) * f b + (x - b) * (a - 1) < a := by
      by_contra! hge
      have hle_b : ((b + 1) - x) * f b + (x - b) * (a - 1) ≤ b := by
        nlinarith [hf.hab, hfb.2]
      exact hx_out' ⟨hge, hle_b⟩
    exact ⟨hlo, hlt⟩
  have step_to_right
      (hx_out' : ¬ (((b + 1) - x) * f b + (x - b) * (b + 1) ∈ Icc a b)) :
      ((b + 1) - x) * f b + (x - b) * (b + 1) ∈ Ioo b (b + 1) := by
    have hlt : b < ((b + 1) - x) * f b + (x - b) * (b + 1) := by
      by_contra! hle
      have hge_a : a ≤ ((b + 1) - x) * f b + (x - b) * (b + 1) := by
        nlinarith [hf.hab, hfb.1]
      exact hx_out' ⟨hge_a, hle⟩
    have hhi : ((b + 1) - x) * f b + (x - b) * (b + 1) < b + 1 := by nlinarith [hfb.2]
    exact ⟨hlt, hhi⟩
  cases posShape
  · by_cases hodd : Odd l
    · rw [show (false == decide (Odd l)) = false by simp [hodd]]
      simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hx_out ⊢
      exact step_to_right hx_out
    · rw [show (false == decide (Odd l)) = true by simp [hodd]]
      simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hx_out ⊢
      exact step_to_left hx_out
  · by_cases hodd : Odd l
    · rw [show (true == decide (Odd l)) = true by simp [hodd]]
      simp only [hodd, ↓reduceIte] at hx_out ⊢
      exact step_to_left hx_out
    · rw [show (true == decide (Odd l)) = false by simp [hodd]]
      simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hx_out ⊢
      exact step_to_right hx_out

private lemma extMap_iterate_injOn_same_wing {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) (t : ℕ) :
    ∀ ⦃x₁ x₂ : ℝ⦄,
      ((x₁ ∈ Ioo (a - 1) a ∧ x₂ ∈ Ioo (a - 1) a) ∨
        (x₁ ∈ Ioo b (b + 1) ∧ x₂ ∈ Ioo b (b + 1))) →
      (∀ s < t, (extMap f a b l posShape)^[s] x₁ ∉ Icc a b) →
      (∀ s < t, (extMap f a b l posShape)^[s] x₂ ∉ Icc a b) →
      (extMap f a b l posShape)^[t] x₁ = (extMap f a b l posShape)^[t] x₂ →
      x₁ = x₂ := by
  induction t with
  | zero =>
    intro x₁ x₂ _ _ _ heq
    exact heq
  | succ t ih =>
    intro x₁ x₂ hwing h1 h2 heq
    cases t with
    | zero =>
      change extMap f a b l posShape x₁ = extMap f a b l posShape x₂ at heq
      rcases hwing with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · exact extMap_injOn_left_wing hf hx1.2.le hx2.2.le heq
      · exact extMap_injOn_right_wing hf hx1.1.le hx2.1.le heq
    | succ t =>
      let F := extMap f a b l posShape
      have h1_step : F x₁ ∉ Icc a b := by
        simpa only [Function.iterate_one] using h1 1 (by omega)
      have h2_step : F x₂ ∉ Icc a b := by
        simpa only [Function.iterate_one] using h2 1 (by omega)
      have hwing' : (F x₁ ∈ Ioo (a - 1) a ∧ F x₂ ∈ Ioo (a - 1) a) ∨
          (F x₁ ∈ Ioo b (b + 1) ∧ F x₂ ∈ Ioo b (b + 1)) := by
        rcases hwing with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · have s1 := extMap_left_wing_step hf hx1 h1_step
          have s2 := extMap_left_wing_step hf hx2 h2_step
          cases posShape
          · simp only [Bool.false_eq_true, ↓reduceIte] at s1 s2
            exact Or.inr ⟨s1, s2⟩
          · simp only [↓reduceIte] at s1 s2
            exact Or.inl ⟨s1, s2⟩
        · have s1 := extMap_right_wing_step hf hx1 h1_step
          have s2 := extMap_right_wing_step hf hx2 h2_step
          cases hdir : (posShape == decide (Odd l))
          · rw [hdir] at s1 s2
            simp only [Bool.false_eq_true, ↓reduceIte] at s1 s2
            exact Or.inr ⟨s1, s2⟩
          · rw [hdir] at s1 s2
            simp only [↓reduceIte] at s1 s2
            exact Or.inl ⟨s1, s2⟩
      have h1' : ∀ s < t + 1, F^[s] (F x₁) ∉ Icc a b := fun s hs ↦ by
        rw [← Function.iterate_succ_apply]
        exact h1 (s + 1) (by omega)
      have h2' : ∀ s < t + 1, F^[s] (F x₂) ∉ Icc a b := fun s hs ↦ by
        rw [← Function.iterate_succ_apply]
        exact h2 (s + 1) (by omega)
      have heq' : F^[t + 1] (F x₁) = F^[t + 1] (F x₂) := by
        simpa only [← Function.iterate_succ_apply] using heq
      have hF_eq : F x₁ = F x₂ := ih hwing' h1' h2' heq'
      rcases hwing with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · exact extMap_injOn_left_wing hf hx1.2.le hx2.2.le hF_eq
      · exact extMap_injOn_right_wing hf hx1.1.le hx2.1.le hF_eq

private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset α) (g : α → Set β) :
    (⋃ i ∈ s, g i).ncard ≤ ∑ i ∈ s, (g i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hU : (⋃ i ∈ insert a s, g i) = g a ∪ ⋃ i ∈ s, g i := by
      ext x; simp
    rw [hU, Finset.sum_insert has]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Upper lap-number bound (`1 ≤ n`): extending `f` via `extMap` inflates the $n$-th iterate's
lap number by at most a polynomial factor `2 * n * (l + 3) + 4`. -/
theorem lapNumber_extMap_le {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) {n : ℕ} (hn : 1 ≤ n) :
    Dynamics.lapNumber ((extMap f a b l posShape)^[n]) (a - 1) (b + 1) ≤
      (2 * n * (l + 3) + 4) * Dynamics.lapNumber (f^[n]) a b := by
  classical
  let F := extMap f a b l posShape
  have hF := extMap_isMultimodal hf
  rw [hF.lapNumber_iterate_eq_one_add_ncard_critPts n]
  let T : Set ℝ := critPts f a b c n ∪ {a, b}
  have hT_fin : T.Finite := (hf.finite_critPts n).union (Set.toFinite _)
  have hpair : ({a, b} : Set ℝ).ncard ≤ 2 :=
    (Set.ncard_insert_le a ({b} : Set ℝ)).trans (by rw [Set.ncard_singleton])
  have hT_card : T.ncard ≤ Dynamics.lapNumber (f^[n]) a b + 1 := by
    calc T.ncard ≤ (critPts f a b c n).ncard + ({a, b} : Set ℝ).ncard :=
          Set.ncard_union_le _ _
      _ ≤ (critPts f a b c n).ncard + 2 := Nat.add_le_add_left hpair _
      _ = Dynamics.lapNumber (f^[n]) a b + 1 := by
          rw [hf.lapNumber_iterate_eq_one_add_ncard_critPts n]; omega
  let leftSet : ℕ → Set ℝ := fun t ↦
    {x ∈ Ioo (a - 1) a | (∀ s < t, F^[s] x ∉ Icc a b) ∧ F^[t] x ∈ T}
  let rightSet : ℕ → Set ℝ := fun t ↦
    {x ∈ Ioo b (b + 1) | (∀ s < t, F^[s] x ∉ Icc a b) ∧ F^[t] x ∈ T}
  have hleft_card : ∀ t : ℕ, (leftSet t).ncard ≤ T.ncard := by
    intro t
    refine Set.ncard_le_ncard_of_injOn (F^[t]) (fun _ hx ↦ hx.2.2) ?_ hT_fin
    intro x₁ hx₁ x₂ hx₂ heq
    exact extMap_iterate_injOn_same_wing hf t (Or.inl ⟨hx₁.1, hx₂.1⟩) hx₁.2.1 hx₂.2.1 heq
  have hright_card : ∀ t : ℕ, (rightSet t).ncard ≤ T.ncard := by
    intro t
    refine Set.ncard_le_ncard_of_injOn (F^[t]) (fun _ hx ↦ hx.2.2) ?_ hT_fin
    intro x₁ hx₁ x₂ hx₂ heq
    exact extMap_iterate_injOn_same_wing hf t (Or.inr ⟨hx₁.1, hx₂.1⟩) hx₁.2.1 hx₂.2.1 heq
  let LUnion : Set ℝ := ⋃ t ∈ Finset.Ico 1 n, leftSet t
  let RUnion : Set ℝ := ⋃ t ∈ Finset.Ico 1 n, rightSet t
  have hcover : critPts F (a - 1) (b + 1) c n ⊆ T ∪ (LUnion ∪ RUnion) := by
    intro x hx
    rw [mem_critPts_iff] at hx
    obtain ⟨hx_ioo, μ, hμ, k, hFμ⟩ := hx
    by_cases hx_ab : x ∈ Icc a b
    · left
      by_cases hxa : x = a
      · exact Or.inr (by simp [hxa])
      · by_cases hxb : x = b
        · exact Or.inr (by simp [hxb])
        · left
          refine mem_critPts_iff.mpr ⟨⟨lt_of_le_of_ne hx_ab.1 (Ne.symm hxa),
            lt_of_le_of_ne hx_ab.2 hxb⟩, μ, hμ, k, ?_⟩
          rw [← extMap_iterate_eq_of_mem_Icc hf.hf_maps hx_ab μ]
          exact hFμ
    · right
      have hex_hit : ∃ s : ℕ, F^[s] x ∈ Icc a b :=
        ⟨μ, hFμ ▸ Ioo_subset_Icc_self (hf.hc_mem k)⟩
      let t := Nat.find hex_hit
      have ht_le : t ≤ μ := Nat.find_min' hex_hit (hFμ ▸ Ioo_subset_Icc_self (hf.hc_mem k))
      have ht_lt : t < n := lt_of_le_of_lt ht_le hμ
      have ht_pos : 1 ≤ t := by
        by_contra! ht0
        have h0 : t = 0 := by omega
        have hspec : F^[t] x ∈ Icc a b := Nat.find_spec hex_hit
        rw [h0] at hspec
        exact hx_ab hspec
      have ht_min : ∀ s < t, F^[s] x ∉ Icc a b := fun s hs ↦ Nat.find_min hex_hit hs
      have hy_ab : F^[t] x ∈ Icc a b := Nat.find_spec hex_hit
      have hy_T : F^[t] x ∈ T := by
        by_cases hya : F^[t] x = a
        · exact Or.inr (by simp [hya])
        · by_cases hyb : F^[t] x = b
          · exact Or.inr (by simp [hyb])
          · left
            refine mem_critPts_iff.mpr ⟨⟨lt_of_le_of_ne hy_ab.1 (Ne.symm hya),
              lt_of_le_of_ne hy_ab.2 hyb⟩, μ - t, by omega, k, ?_⟩
            rw [← extMap_iterate_eq_of_mem_Icc hf.hf_maps hy_ab (μ - t),
              ← Function.iterate_add_apply, Nat.sub_add_cancel ht_le]
            exact hFμ
      have hwing : x ∈ Ioo (a - 1) a ∨ x ∈ Ioo b (b + 1) := by
        rcases lt_or_ge x a with hxa | hax
        · exact Or.inl ⟨hx_ioo.1, hxa⟩
        · have hbx : b < x := by
            by_contra! hxb
            exact hx_ab ⟨hax, hxb⟩
          exact Or.inr ⟨hbx, hx_ioo.2⟩
      rcases hwing with hxL | hxR
      · left
        exact mem_biUnion (Finset.mem_Ico.mpr ⟨ht_pos, ht_lt⟩) ⟨hxL, ht_min, hy_T⟩
      · right
        exact mem_biUnion (Finset.mem_Ico.mpr ⟨ht_pos, ht_lt⟩) ⟨hxR, ht_min, hy_T⟩
  have hL_fin : LUnion.Finite := (Finset.finite_toSet _).biUnion fun t _ ↦
    (hT_fin.subset (image_subset_iff.mpr fun _ hx ↦ by
      dsimp only [leftSet] at hx; exact hx.2.2)).of_finite_image
      fun x₁ hx₁ x₂ hx₂ heq ↦
        extMap_iterate_injOn_same_wing hf t (Or.inl ⟨hx₁.1, hx₂.1⟩) hx₁.2.1 hx₂.2.1 heq
  have hR_fin : RUnion.Finite := (Finset.finite_toSet _).biUnion fun t _ ↦
    (hT_fin.subset (image_subset_iff.mpr fun _ hx ↦ by
      dsimp only [rightSet] at hx; exact hx.2.2)).of_finite_image
      fun x₁ hx₁ x₂ hx₂ heq ↦
        extMap_iterate_injOn_same_wing hf t (Or.inr ⟨hx₁.1, hx₂.1⟩) hx₁.2.1 hx₂.2.1 heq
  have hL_card : LUnion.ncard ≤ (n - 1) * T.ncard := by
    calc LUnion.ncard ≤ ∑ t ∈ Finset.Ico 1 n, (leftSet t).ncard :=
          ncard_biUnion_finset_le (Finset.Ico 1 n) leftSet
      _ ≤ ∑ _t ∈ Finset.Ico 1 n, T.ncard := Finset.sum_le_sum fun t _ ↦ hleft_card t
      _ = (Finset.Ico 1 n).card * T.ncard := by simp
      _ = (n - 1) * T.ncard := by rw [Nat.card_Ico]
  have hR_card : RUnion.ncard ≤ (n - 1) * T.ncard := by
    calc RUnion.ncard ≤ ∑ t ∈ Finset.Ico 1 n, (rightSet t).ncard :=
          ncard_biUnion_finset_le (Finset.Ico 1 n) rightSet
      _ ≤ ∑ _t ∈ Finset.Ico 1 n, T.ncard := Finset.sum_le_sum fun t _ ↦ hright_card t
      _ = (Finset.Ico 1 n).card * T.ncard := by simp
      _ = (n - 1) * T.ncard := by rw [Nat.card_Ico]
  have hcrit_card : (critPts F (a - 1) (b + 1) c n).ncard ≤
      T.ncard + LUnion.ncard + RUnion.ncard := by
    calc (critPts F (a - 1) (b + 1) c n).ncard
        ≤ (T ∪ (LUnion ∪ RUnion)).ncard :=
          Set.ncard_le_ncard hcover (hT_fin.union (hL_fin.union hR_fin))
      _ ≤ T.ncard + (LUnion ∪ RUnion).ncard := Set.ncard_union_le _ _
      _ ≤ T.ncard + (LUnion.ncard + RUnion.ncard) :=
          Nat.add_le_add_left (Set.ncard_union_le _ _) _
      _ = T.ncard + LUnion.ncard + RUnion.ncard := by omega
  set L := Dynamics.lapNumber (f^[n]) a b
  have hL_pos : 1 ≤ L := by
    rw [show L = Dynamics.lapNumber (f^[n]) a b from rfl,
      hf.lapNumber_iterate_eq_one_add_ncard_critPts n]
    omega
  have hn1 : (n - 1) * T.ncard ≤ n * (L + 1) :=
    Nat.mul_le_mul (Nat.sub_le n 1) hT_card
  have hnL : n ≤ n * L := Nat.le_mul_of_pos_right n hL_pos
  have hnlL : 0 ≤ 2 * n * l * L := Nat.zero_le _
  have h2nL : 0 ≤ 2 * n * L := Nat.zero_le _
  calc 1 + (critPts F (a - 1) (b + 1) c n).ncard
      ≤ 1 + T.ncard + LUnion.ncard + RUnion.ncard := by omega
    _ ≤ 1 + (L + 1) + n * (L + 1) + n * (L + 1) := by
        linarith [hT_card, hL_card, hR_card, hn1]
    _ = 2 * n * L + 2 * n + L + 2 := by ring
    _ ≤ 2 * n * l * L + 6 * n * L + 4 * L := by
        linarith [hnL, hL_pos, hnlL, h2nL]
    _ = (2 * n * (l + 3) + 4) * L := by ring

/-- **Theorem 3** (`SIMPLIFIEDALGOarXiv2022.tex:571-573`, Appendix `L1194-1218`): every
$l$-modal continuous self-map $f$ on $[a, b]$ extends to a boundary-anchored $l$-modal continuous
self-map $F$ on a compact super-interval $[a', b'] \supseteq [a, b]$ with the same critical
points, shape, and Bowen–Dinaburg topological entropy. -/
theorem theorem3 {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) :
    ∃ (F : ℝ → ℝ) (a' b' : ℝ), a' ≤ a ∧ b ≤ b' ∧
      IsMultimodal F a' b' l c posShape ∧ IsBoundaryAnchored F a' b' ∧
      Set.EqOn F f (Icc a b) ∧
      Dynamics.coverEntropy F (Icc a' b') = Dynamics.coverEntropy f (Icc a b) := by
  let F := extMap f a b l posShape
  have hF := extMap_isMultimodal hf
  refine ⟨F, a - 1, b + 1, by linarith, by linarith, hF, extMap_isBoundaryAnchored hf,
    extMap_eqOn f a b l posShape, ?_⟩
  rw [Dynamics.coverEntropy_Icc_eq_lapGrowthRate hF.hab.le hF.hf_cont hF.hf_maps
      hF.isPiecewiseMonotoneOnIcc,
    Dynamics.coverEntropy_Icc_eq_lapGrowthRate hf.hab.le hf.hf_cont hf.hf_maps
      hf.isPiecewiseMonotoneOnIcc]
  congr 1
  have ht_f := Dynamics.tendsto_log_lapNumber_div_atTop
    hf.isPiecewiseMonotoneOnIcc hf.hf_cont hf.hf_maps
  have ht_F := Dynamics.tendsto_log_lapNumber_div_atTop
    hF.isPiecewiseMonotoneOnIcc hF.hf_cont hF.hf_maps
  have h_le : Dynamics.lapGrowthRate f a b ≤ Dynamics.lapGrowthRate F (a - 1) (b + 1) := by
    refine le_of_tendsto_of_tendsto ht_f ht_F ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hf_pos : (0 : ℝ) < (Dynamics.lapNumber (f^[n]) a b : ℝ) := by
      exact_mod_cast
        (hf.isPiecewiseMonotoneOnIcc.iterate hf.hf_cont hf.hf_maps hn).one_le_lapNumber
    have h_nat := lapNumber_le_lapNumber_extMap hf n
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hf_pos (by exact_mod_cast h_nat)) (Nat.cast_nonneg n)
  have h_err_tend : Tendsto
      (fun n : ℕ ↦ Real.log ((2 * n * (l + 3) + 4 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    let C : ℝ := 2 * (l + 3 : ℝ) + 4
    have hC_pos : 0 < C := by positivity
    have h_sqrt_tend :
        Tendsto (fun n : ℕ ↦ 2 * Real.sqrt C / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have h_inf : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        refine ⟨Nat.ceil (max B 0 ^ 2) + 1, fun n hn ↦ ?_⟩
        have h1 : max B 0 ^ 2 ≤ (n : ℝ) := by
          have hceil : max B 0 ^ 2 ≤ (Nat.ceil (max B 0 ^ 2) : ℝ) := Nat.le_ceil _
          have hn' : (Nat.ceil (max B 0 ^ 2) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil (max B 0 ^ 2) ≤ n)
          exact hceil.trans hn'
        exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le h1)
      simpa using tendsto_const_nhds.div_atTop h_inf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sqrt_tend ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _hn
      refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg n)
      exact_mod_cast (by omega : 1 ≤ 2 * n * (l + 3) + 4)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpoly_pos : (0 : ℝ) < ((2 * n * (l + 3) + 4 : ℕ) : ℝ) := by positivity
      have hpoly_le : ((2 * n * (l + 3) + 4 : ℕ) : ℝ) ≤ C * (n : ℝ) := by
        push_cast
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [C]; nlinarith
      have hlog1 : Real.log ((2 * n * (l + 3) + 4 : ℕ) : ℝ) ≤ Real.log (C * (n : ℝ)) :=
        Real.log_le_log hpoly_pos hpoly_le
      have hCn_pos : 0 < C * (n : ℝ) := mul_pos hC_pos hn_pos
      have hsq : Real.sqrt (C * (n : ℝ)) * Real.sqrt (C * (n : ℝ)) = C * (n : ℝ) :=
        Real.mul_self_sqrt hCn_pos.le
      have hsqrt_pos : 0 < Real.sqrt (C * (n : ℝ)) := Real.sqrt_pos.mpr hCn_pos
      have hlog2 : Real.log (C * (n : ℝ)) ≤ 2 * Real.sqrt (C * (n : ℝ)) := by
        calc Real.log (C * (n : ℝ))
            = Real.log (Real.sqrt (C * (n : ℝ)) * Real.sqrt (C * (n : ℝ))) := by rw [hsq]
          _ = Real.log (Real.sqrt (C * (n : ℝ))) + Real.log (Real.sqrt (C * (n : ℝ))) :=
              Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne'
          _ = 2 * Real.log (Real.sqrt (C * (n : ℝ))) := by ring
          _ ≤ 2 * (Real.sqrt (C * (n : ℝ)) - 1) := by
              gcongr; exact Real.log_le_sub_one_of_pos hsqrt_pos
          _ ≤ 2 * Real.sqrt (C * (n : ℝ)) := by linarith
      have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hdiv : 2 * Real.sqrt (C * (n : ℝ)) / (n : ℝ) =
          2 * Real.sqrt C / Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_mul hC_pos.le]
        have hnsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt hn_pos.le
        calc 2 * (Real.sqrt C * Real.sqrt (n : ℝ)) / (n : ℝ)
            = 2 * (Real.sqrt C * Real.sqrt (n : ℝ)) /
                (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hnsq]
          _ = 2 * Real.sqrt C / Real.sqrt (n : ℝ) := by
              field_simp [hsqrt_n_pos.ne']
      calc Real.log ((2 * n * (l + 3) + 4 : ℕ) : ℝ) / (n : ℝ)
          ≤ (2 * Real.sqrt (C * (n : ℝ))) / (n : ℝ) :=
            div_le_div_of_nonneg_right (hlog1.trans hlog2) hn_pos.le
        _ = 2 * Real.sqrt C / Real.sqrt (n : ℝ) := hdiv
  have ht_rhs : Tendsto
      (fun n : ℕ ↦ Real.log ((2 * n * (l + 3) + 4 : ℕ) : ℝ) / (n : ℝ) +
        Real.log (Dynamics.lapNumber (f^[n]) a b : ℝ) / (n : ℝ))
      atTop (𝓝 (0 + Dynamics.lapGrowthRate f a b)) := h_err_tend.add ht_f
  have h_ge : Dynamics.lapGrowthRate F (a - 1) (b + 1) ≤ Dynamics.lapGrowthRate f a b := by
    have h_le' := le_of_tendsto_of_tendsto ht_F ht_rhs ?_
    · simpa using h_le'
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hf_pos : (0 : ℝ) < (Dynamics.lapNumber (f^[n]) a b : ℝ) := by
        exact_mod_cast
          (hf.isPiecewiseMonotoneOnIcc.iterate hf.hf_cont hf.hf_maps hn).one_le_lapNumber
      have hF_pos : (0 : ℝ) < (Dynamics.lapNumber (F^[n]) (a - 1) (b + 1) : ℝ) := by
        exact_mod_cast
          (hF.isPiecewiseMonotoneOnIcc.iterate hF.hf_cont hF.hf_maps hn).one_le_lapNumber
      have hpoly_pos : (0 : ℝ) < ((2 * n * (l + 3) + 4 : ℕ) : ℝ) := by positivity
      have h_nat := lapNumber_extMap_le hf hn
      have h_real : (Dynamics.lapNumber (F^[n]) (a - 1) (b + 1) : ℝ) ≤
          ((2 * n * (l + 3) + 4 : ℕ) : ℝ) * (Dynamics.lapNumber (f^[n]) a b : ℝ) := by
        exact_mod_cast h_nat
      calc Real.log (Dynamics.lapNumber (F^[n]) (a - 1) (b + 1) : ℝ) / (n : ℝ)
          ≤ Real.log (((2 * n * (l + 3) + 4 : ℕ) : ℝ) *
              (Dynamics.lapNumber (f^[n]) a b : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (Real.log_le_log hF_pos h_real) (Nat.cast_nonneg n)
        _ = (Real.log ((2 * n * (l + 3) + 4 : ℕ) : ℝ) +
              Real.log (Dynamics.lapNumber (f^[n]) a b : ℝ)) / (n : ℝ) := by
            rw [Real.log_mul hpoly_pos.ne' hf_pos.ne']
        _ = Real.log ((2 * n * (l + 3) + 4 : ℕ) : ℝ) / (n : ℝ) +
              Real.log (Dynamics.lapNumber (f^[n]) a b : ℝ) / (n : ℝ) := add_div _ _ _
  exact le_antisymm h_ge h_le

/-- **Errata Counterexample for Appendix `b' = b` construction**
(`SIMPLIFIEDALGOarXiv2022.tex:1199-1200`, standard Lean axioms only): `ce1Map` is 1-modal (`l` odd)
with `ce1Map 1 = 0 = a` and `ce1Map 0 = 1/4 ≠ 0`. Yet for every `a' ≤ 0`, no extension `F` agreeing
with `ce1Map` on `[0, 1]` can be boundary-anchored on `[a', 1]`. -/
theorem refute_appendix_unextended_right_endpoint {a' : ℝ} (ha' : a' ≤ 0) {F : ℝ → ℝ}
    (hF_eq : Set.EqOn F ce1Map (Icc 0 1)) : ¬ IsBoundaryAnchored F a' 1 := by
  rw [isBoundaryAnchored_def]
  rintro ⟨hFa', hF1⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hFa' hF1
  rcases eq_or_lt_of_le ha' with rfl | hlt
  · have hF0 : F 0 = 1 / 4 := by
      rw [hF_eq ⟨le_rfl, zero_le_one⟩, ce1Map_apply]
      norm_num
    rw [hF0] at hFa'
    rcases hFa' with h | h <;> norm_num at h
  · have hF1_eq : F 1 = 0 := by
      rw [hF_eq ⟨zero_le_one, le_rfl⟩, ce1Map_apply]
      norm_num
    rw [hF1_eq] at hF1
    rcases hF1 with h | h <;> linarith

end Theorem3

end Papers.arxiv_2204_05722
