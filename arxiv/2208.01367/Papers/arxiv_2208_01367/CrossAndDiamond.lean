module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Gutiérrez, Hugo Parlier, Paul Turner,
   "Quadratis Puzzles", arXiv:2208.01367, https://arxiv.org/abs/2208.01367. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01367.ExampleBoards

import Mathlib.Tactic.FinCases

/-!
# Quadratis Puzzles: Cross-Board Transitivity and Diamond Move Verification

Formalization of the alternating-group transitivity and connectedness proof for the `(1, 4, 4)`
cross-board configuration graph (Figure 3 / Figure 6(b)) and the Figure 4 diamond-board middle-row
move verification (`move.pdf`) from `QuadratisPuzzlesFinalVersion.tex` (`arXiv:2208.01367`).

## Main declarations

- `Papers.arxiv_2208_01367.alternatingGroup_le_moveGroup_cross`,
  `Papers.arxiv_2208_01367.cross_configGraph_connected`: proof that
  `alternatingGroup crossSquares ≤ moveGroup crossOrigami`, yielding connectivity of the Figure 3
  / Figure 6(b) `(1, 4, 4)` cross-board configuration graph.
- `Papers.arxiv_2208_01367.fig4DiamondSquares`, `Papers.arxiv_2208_01367.fig4Scheme`,
  `Papers.arxiv_2208_01367.fig4Before`, `Papers.arxiv_2208_01367.fig4After`,
  `Papers.arxiv_2208_01367.fig4_horizMove_eq`: verification of the middle-row right push move on
  the 13-square diamond board of Figure 4.

## Source correspondence

`QuadratisPuzzlesFinalVersion.tex` (`arXiv:2208.01367`):
- Section *Defining puzzles* (L128–L135, Figure 4 `move.pdf`): `fig4DiamondSquares`,
  `fig4Scheme`, `fig4Before`, `fig4After`, `fig4_horizMove_eq`.
- Section *Beyond tori* (L223, Figure 6(b)): `alternatingGroup_le_moveGroup_cross`,
  `cross_configGraph_connected`.

## Formalization notes

None in this module (see `Papers/arxiv_2208_01367/README.md` under `## Formalization Notes` for
the Figure 8(b) configuration count).
-/

public section

namespace Papers.arxiv_2208_01367

open scoped Nat

section CrossConnected

private lemma perm_zpow_preserve {α β : Type*} (σ : Equiv.Perm α) (f : α → β)
    (hf : ∀ x, f (σ x) = f x) (n : ℤ) (x : α) : f ((σ ^ n) x) = f x := by
  have hinv : ∀ y, f (σ⁻¹ y) = f y := fun y ↦ by
    have h := hf (σ⁻¹ y)
    have hself : σ (σ⁻¹ y) = y := by rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
    rw [hself] at h
    exact h.symm
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ m ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hf]
  | pred m ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih, hinv]

private def crossTargetFinset : Finset (ℤ × ℤ) :=
  { (-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0), (0, -2), (0, -1), (0, 1), (0, 2) }

private lemma crossSquares_eq_target : crossSquares = crossTargetFinset := by
  have hsub : crossSquares ⊆ crossTargetFinset := by
    intro p hp
    by_contra hpnot
    let s : crossSquares := ⟨p, hp⟩
    have hp_not_mem : p ≠ (-2, 0) ∧ p ≠ (-1, 0) ∧ p ≠ (0, 0) ∧ p ≠ (1, 0) ∧ p ≠ (2, 0) ∧
        p ≠ (0, -2) ∧ p ≠ (0, -1) ∧ p ≠ (0, 1) ∧ p ≠ (0, 2) := by
      simpa [crossTargetFinset] using hpnot
    have hσa : crossOrigami.σa s = s := by
      apply Subtype.ext
      have hv := crossOrigami_σa_val s
      rcases p with ⟨x, y⟩
      change (crossOrigami.σa s).1 = match (x, y) with
        | (-2, 0) => (-1, 0) | (-1, 0) => (0, 0) | (0, 0) => (1, 0)
        | (1, 0) => (2, 0) | (2, 0) => (-2, 0) | q => q at hv
      split at hv <;> simp_all [s]
    have hσb : crossOrigami.σb s = s := by
      apply Subtype.ext
      have hv := crossOrigami_σb_val s
      rcases p with ⟨x, y⟩
      change (crossOrigami.σb s).1 = match (x, y) with
        | (0, -2) => (0, -1) | (0, -1) => (0, 0) | (0, 0) => (0, 1)
        | (0, 1) => (0, 2) | (0, 2) => (0, -2) | q => q at hv
      split at hv <;> simp_all [s]
    have hfix : ∀ g ∈ crossOrigami.monodromySubgroup, g s = s := by
      intro g hg
      rw [Dynamics.Origami.monodromySubgroup_def] at hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · exact hσa
        · rw [Set.mem_singleton_iff.mp hx']; exact hσb
      | one => rfl
      | mul x y _ _ ihx ihy => rw [Equiv.Perm.mul_apply, ihy, ihx]
      | inv x _ ih => exact Equiv.Perm.inv_eq_iff_eq.mpr ih.symm
    have hnt : Nontrivial crossSquares :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe, card_crossSquares]; decide)
    obtain ⟨t, hts⟩ := exists_ne s
    obtain ⟨g, hg, hgt⟩ := crossOrigami_isConnected.exists_monodromy_apply s t
    exact hts (hgt.symm.trans (hfix g hg))
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_crossSquares]; decide)

private lemma mem_crossSquares_of_mem_target {p : ℤ × ℤ} (hp : p ∈ crossTargetFinset) :
    p ∈ crossSquares :=
  crossSquares_eq_target ▸ hp

private lemma cross_σa_snd (x : crossSquares) : (crossOrigami.σa x).1.2 = x.1.2 := by
  have hv := crossOrigami_σa_val x
  rcases x with ⟨⟨a, b⟩, _⟩
  dsimp only at hv ⊢
  split at hv <;> simp_all

private lemma cross_σb_fst (x : crossSquares) : (crossOrigami.σb x).1.1 = x.1.1 := by
  have hv := crossOrigami_σb_val x
  rcases x with ⟨⟨a, b⟩, _⟩
  dsimp only at hv ⊢
  split at hv <;> simp_all

private lemma horizMovePerm_cross_eq_σa :
    horizMovePerm crossOrigami ⟨(0, 0), mem_crossSquares_of_mem_target (by decide)⟩ =
      crossOrigami.σa := by
  let s0 : crossSquares := ⟨(0, 0), mem_crossSquares_of_mem_target (by decide)⟩
  let s1 : crossSquares := ⟨(1, 0), mem_crossSquares_of_mem_target (by decide)⟩
  let s2 : crossSquares := ⟨(2, 0), mem_crossSquares_of_mem_target (by decide)⟩
  let sm2 : crossSquares := ⟨(-2, 0), mem_crossSquares_of_mem_target (by decide)⟩
  let sm1 : crossSquares := ⟨(-1, 0), mem_crossSquares_of_mem_target (by decide)⟩
  have h01 : crossOrigami.σa s0 = s1 := Subtype.ext (crossOrigami_σa_val s0)
  have h12 : crossOrigami.σa s1 = s2 := Subtype.ext (crossOrigami_σa_val s1)
  have h2m2 : crossOrigami.σa s2 = sm2 := Subtype.ext (crossOrigami_σa_val s2)
  have hm2m1 : crossOrigami.σa sm2 = sm1 := Subtype.ext (crossOrigami_σa_val sm2)
  have hsc0 : crossOrigami.σa.SameCycle s0 s0 := Equiv.Perm.SameCycle.refl _ _
  have hsc1 : crossOrigami.σa.SameCycle s0 s1 := ⟨1, by simpa using h01⟩
  have hsc2 : crossOrigami.σa.SameCycle s0 s2 := hsc1.trans ⟨1, by simpa using h12⟩
  have hscm2 : crossOrigami.σa.SameCycle s0 sm2 := hsc2.trans ⟨1, by simpa using h2m2⟩
  have hscm1 : crossOrigami.σa.SameCycle s0 sm1 := hscm2.trans ⟨1, by simpa using hm2m1⟩
  change horizMovePerm crossOrigami s0 = crossOrigami.σa
  ext1 x
  rw [horizMovePerm_apply]
  by_cases hy : x.1.2 = 0
  · have hp : x.1 ∈ crossTargetFinset := crossSquares_eq_target ▸ x.2
    simp only [crossTargetFinset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h | h | h | h | h | h | h
    · obtain rfl : x = sm2 := Subtype.ext h; simp [hscm2]
    · obtain rfl : x = sm1 := Subtype.ext h; simp [hscm1]
    · obtain rfl : x = s0 := Subtype.ext h; simp [hsc0]
    · obtain rfl : x = s1 := Subtype.ext h; simp [hsc1]
    · obtain rfl : x = s2 := Subtype.ext h; simp [hsc2]
    all_goals exact absurd (hy.symm.trans (congrArg Prod.snd h)) (by decide)
  · have hnot : ¬ crossOrigami.σa.SameCycle s0 x := by
      rintro ⟨n, rfl⟩
      exact hy ((perm_zpow_preserve crossOrigami.σa (fun t ↦ t.1.2)
        cross_σa_snd n s0).trans rfl)
    simp only [hnot, ↓reduceIte]
    apply Subtype.ext
    have hv := crossOrigami_σa_val x
    rcases x with ⟨⟨a, b⟩, _⟩
    dsimp only at hy hv
    split at hv <;> simp_all

private lemma vertMovePerm_cross_eq_σb :
    vertMovePerm crossOrigami ⟨(0, 0), mem_crossSquares_of_mem_target (by decide)⟩ =
      crossOrigami.σb := by
  let s0 : crossSquares := ⟨(0, 0), mem_crossSquares_of_mem_target (by decide)⟩
  let s1 : crossSquares := ⟨(0, 1), mem_crossSquares_of_mem_target (by decide)⟩
  let s2 : crossSquares := ⟨(0, 2), mem_crossSquares_of_mem_target (by decide)⟩
  let sm2 : crossSquares := ⟨(0, -2), mem_crossSquares_of_mem_target (by decide)⟩
  let sm1 : crossSquares := ⟨(0, -1), mem_crossSquares_of_mem_target (by decide)⟩
  have h01 : crossOrigami.σb s0 = s1 := Subtype.ext (crossOrigami_σb_val s0)
  have h12 : crossOrigami.σb s1 = s2 := Subtype.ext (crossOrigami_σb_val s1)
  have h2m2 : crossOrigami.σb s2 = sm2 := Subtype.ext (crossOrigami_σb_val s2)
  have hm2m1 : crossOrigami.σb sm2 = sm1 := Subtype.ext (crossOrigami_σb_val sm2)
  have hsc0 : crossOrigami.σb.SameCycle s0 s0 := Equiv.Perm.SameCycle.refl _ _
  have hsc1 : crossOrigami.σb.SameCycle s0 s1 := ⟨1, by simpa using h01⟩
  have hsc2 : crossOrigami.σb.SameCycle s0 s2 := hsc1.trans ⟨1, by simpa using h12⟩
  have hscm2 : crossOrigami.σb.SameCycle s0 sm2 := hsc2.trans ⟨1, by simpa using h2m2⟩
  have hscm1 : crossOrigami.σb.SameCycle s0 sm1 := hscm2.trans ⟨1, by simpa using hm2m1⟩
  change vertMovePerm crossOrigami s0 = crossOrigami.σb
  ext1 x
  rw [vertMovePerm_apply]
  by_cases hx : x.1.1 = 0
  · have hp : x.1 ∈ crossTargetFinset := crossSquares_eq_target ▸ x.2
    simp only [crossTargetFinset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h | h | h | h | h | h | h
    · exact absurd (hx.symm.trans (congrArg Prod.fst h)) (by decide)
    · exact absurd (hx.symm.trans (congrArg Prod.fst h)) (by decide)
    · obtain rfl : x = s0 := Subtype.ext h; simp [hsc0]
    · exact absurd (hx.symm.trans (congrArg Prod.fst h)) (by decide)
    · exact absurd (hx.symm.trans (congrArg Prod.fst h)) (by decide)
    · obtain rfl : x = sm2 := Subtype.ext h; simp [hscm2]
    · obtain rfl : x = sm1 := Subtype.ext h; simp [hscm1]
    · obtain rfl : x = s1 := Subtype.ext h; simp [hsc1]
    · obtain rfl : x = s2 := Subtype.ext h; simp [hsc2]
  · have hnot : ¬ crossOrigami.σb.SameCycle s0 x := by
      rintro ⟨n, rfl⟩
      exact hx ((perm_zpow_preserve crossOrigami.σb (fun t ↦ t.1.1)
        cross_σb_fst n s0).trans rfl)
    simp only [hnot, ↓reduceIte]
    apply Subtype.ext
    have hv := crossOrigami_σb_val x
    rcases x with ⟨⟨a, b⟩, _⟩
    dsimp only at hx hv
    split at hv <;> simp_all

private lemma conj_swap_mul_swap {α : Type*} [DecidableEq α]
    (g : Equiv.Perm α) (u v x : α) :
    g * (Equiv.swap u x * Equiv.swap u v) * g⁻¹ =
      Equiv.swap (g u) (g x) * Equiv.swap (g u) (g v) := by
  have hconj : ∀ p q : α, g * Equiv.swap p q * g⁻¹ = Equiv.swap (g p) (g q) := by
    intro p q
    ext z
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    simp only [Equiv.swap_apply_def, Equiv.symm_apply_eq]
    split_ifs <;> simp
  calc
    g * (Equiv.swap u x * Equiv.swap u v) * g⁻¹
        = (g * Equiv.swap u x * g⁻¹) * (g * Equiv.swap u v * g⁻¹) := by
          simp only [mul_assoc, inv_mul_cancel_left]
    _ = Equiv.swap (g u) (g x) * Equiv.swap (g u) (g v) := by rw [hconj, hconj]

/-- The move group of the 9-square cross board (Figure 2(b)) contains the alternating group
$A_9$. -/
theorem alternatingGroup_le_moveGroup_cross :
    alternatingGroup crossSquares ≤ moveGroup crossOrigami := by
  let h : Equiv.Perm crossSquares := crossOrigami.σa
  let v : Equiv.Perm crossSquares := crossOrigami.σb
  have hh_mem : h ∈ moveGroup crossOrigami := by
    dsimp only [h]
    rw [← horizMovePerm_cross_eq_σa]
    exact horizMovePerm_mem_moveGroup crossOrigami _
  have hv_mem : v ∈ moveGroup crossOrigami := by
    dsimp only [v]
    rw [← vertMovePerm_cross_eq_σb]
    exact vertMovePerm_mem_moveGroup crossOrigami _
  let a : crossSquares := ⟨(-2, 0), mem_crossSquares_of_mem_target (by decide)⟩
  let b : crossSquares := ⟨(-1, 0), mem_crossSquares_of_mem_target (by decide)⟩
  let p00 : crossSquares := ⟨(0, 0), mem_crossSquares_of_mem_target (by decide)⟩
  let p10 : crossSquares := ⟨(1, 0), mem_crossSquares_of_mem_target (by decide)⟩
  let p20 : crossSquares := ⟨(2, 0), mem_crossSquares_of_mem_target (by decide)⟩
  let p01 : crossSquares := ⟨(0, 1), mem_crossSquares_of_mem_target (by decide)⟩
  let p02 : crossSquares := ⟨(0, 2), mem_crossSquares_of_mem_target (by decide)⟩
  let p0m2 : crossSquares := ⟨(0, -2), mem_crossSquares_of_mem_target (by decide)⟩
  let p0m1 : crossSquares := ⟨(0, -1), mem_crossSquares_of_mem_target (by decide)⟩
  have ha_a : h a = b := Subtype.ext (crossOrigami_σa_val a)
  have ha_b : h b = p00 := Subtype.ext (crossOrigami_σa_val b)
  have ha_p00 : h p00 = p10 := Subtype.ext (crossOrigami_σa_val p00)
  have ha_p10 : h p10 = p20 := Subtype.ext (crossOrigami_σa_val p10)
  have ha_p20 : h p20 = a := Subtype.ext (crossOrigami_σa_val p20)
  have ha_p0m2 : h p0m2 = p0m2 := Subtype.ext (crossOrigami_σa_val p0m2)
  have ha_p0m1 : h p0m1 = p0m1 := Subtype.ext (crossOrigami_σa_val p0m1)
  have ha_p01 : h p01 = p01 := Subtype.ext (crossOrigami_σa_val p01)
  have ha_p02 : h p02 = p02 := Subtype.ext (crossOrigami_σa_val p02)
  have hai_b : h⁻¹ b = a := Equiv.Perm.inv_eq_iff_eq.mpr ha_a.symm
  have hai_p00 : h⁻¹ p00 = b := Equiv.Perm.inv_eq_iff_eq.mpr ha_b.symm
  have hai_p10 : h⁻¹ p10 = p00 := Equiv.Perm.inv_eq_iff_eq.mpr ha_p00.symm
  have hai_p20 : h⁻¹ p20 = p10 := Equiv.Perm.inv_eq_iff_eq.mpr ha_p10.symm
  have hai_a : h⁻¹ a = p20 := Equiv.Perm.inv_eq_iff_eq.mpr ha_p20.symm
  have hai_p0m2 : h⁻¹ p0m2 = p0m2 := Equiv.Perm.inv_eq_iff_eq.mpr ha_p0m2.symm
  have hai_p0m1 : h⁻¹ p0m1 = p0m1 := Equiv.Perm.inv_eq_iff_eq.mpr ha_p0m1.symm
  have hai_p01 : h⁻¹ p01 = p01 := Equiv.Perm.inv_eq_iff_eq.mpr ha_p01.symm
  have hai_p02 : h⁻¹ p02 = p02 := Equiv.Perm.inv_eq_iff_eq.mpr ha_p02.symm
  have hv_a : v a = a := Subtype.ext (crossOrigami_σb_val a)
  have hv_b : v b = b := Subtype.ext (crossOrigami_σb_val b)
  have hv_p10 : v p10 = p10 := Subtype.ext (crossOrigami_σb_val p10)
  have hv_p20 : v p20 = p20 := Subtype.ext (crossOrigami_σb_val p20)
  have hv_p0m2 : v p0m2 = p0m1 := Subtype.ext (crossOrigami_σb_val p0m2)
  have hv_p0m1 : v p0m1 = p00 := Subtype.ext (crossOrigami_σb_val p0m1)
  have hv_p00 : v p00 = p01 := Subtype.ext (crossOrigami_σb_val p00)
  have hv_p01 : v p01 = p02 := Subtype.ext (crossOrigami_σb_val p01)
  have hv_p02 : v p02 = p0m2 := Subtype.ext (crossOrigami_σb_val p02)
  have hvi_a : v⁻¹ a = a := Equiv.Perm.inv_eq_iff_eq.mpr hv_a.symm
  have hvi_b : v⁻¹ b = b := Equiv.Perm.inv_eq_iff_eq.mpr hv_b.symm
  have hvi_p10 : v⁻¹ p10 = p10 := Equiv.Perm.inv_eq_iff_eq.mpr hv_p10.symm
  have hvi_p20 : v⁻¹ p20 = p20 := Equiv.Perm.inv_eq_iff_eq.mpr hv_p20.symm
  have hvi_p0m1 : v⁻¹ p0m1 = p0m2 := Equiv.Perm.inv_eq_iff_eq.mpr hv_p0m2.symm
  have hvi_p00 : v⁻¹ p00 = p0m1 := Equiv.Perm.inv_eq_iff_eq.mpr hv_p0m1.symm
  have hvi_p01 : v⁻¹ p01 = p00 := Equiv.Perm.inv_eq_iff_eq.mpr hv_p00.symm
  have hvi_p02 : v⁻¹ p02 = p01 := Equiv.Perm.inv_eq_iff_eq.mpr hv_p01.symm
  have hvi_p0m2 : v⁻¹ p0m2 = p02 := Equiv.Perm.inv_eq_iff_eq.mpr hv_p02.symm
  let c : Equiv.Perm crossSquares := h * v * h⁻¹ * v⁻¹
  have hc_mem : c ∈ moveGroup crossOrigami :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hh_mem hv_mem)
      (Subgroup.inv_mem _ hh_mem)) (Subgroup.inv_mem _ hv_mem)
  have hc_eq : c = Equiv.swap p00 p01 * Equiv.swap p00 p10 := by
    ext1 s
    have hmem : s = a ∨ s = b ∨ s = p00 ∨ s = p10 ∨ s = p20 ∨
        s = p0m2 ∨ s = p0m1 ∨ s = p01 ∨ s = p02 := by
      have hp : s.1 ∈ crossTargetFinset := crossSquares_eq_target ▸ s.2
      simp only [crossTargetFinset, Finset.mem_insert, Finset.mem_singleton] at hp
      simpa only [Subtype.ext_iff] using hp
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [c, Equiv.Perm.mul_apply, hvi_a, hai_a, hv_p20, ha_p20]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    · simp only [c, Equiv.Perm.mul_apply, hvi_b, hai_b, hv_a, ha_a]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    · simp only [c, Equiv.Perm.mul_apply, hvi_p00, hai_p0m1, hv_p0m1, ha_p00,
        Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    · simp only [c, Equiv.Perm.mul_apply, hvi_p10, hai_p10, hv_p00, ha_p01,
        Equiv.swap_apply_right, Equiv.swap_apply_left]
    · simp only [c, Equiv.Perm.mul_apply, hvi_p20, hai_p20, hv_p10, ha_p10]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    · simp only [c, Equiv.Perm.mul_apply, hvi_p0m2, hai_p02, hv_p02, ha_p0m2]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    · simp only [c, Equiv.Perm.mul_apply, hvi_p0m1, hai_p0m2, hv_p0m2, ha_p0m1]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    · simp only [c, Equiv.Perm.mul_apply, hvi_p01, hai_p00, hv_b, ha_b]
      rw [Equiv.swap_apply_of_ne_of_ne (a := p00) (b := p10) (x := p01) (by decide) (by decide),
        Equiv.swap_apply_right]
    · simp only [c, Equiv.Perm.mul_apply, hvi_p02, hai_p01, hv_p01, ha_p02]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  let s01 : Equiv.Perm crossSquares := h⁻¹ ^ 2 * c * h ^ 2
  have hs01_mem : s01 ∈ moveGroup crossOrigami :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.inv_mem _ hh_mem) 2)
      hc_mem) (Subgroup.pow_mem _ hh_mem 2)
  have hh_inv_p00 : (h⁻¹ ^ 2) p00 = a := by
    rw [pow_two, Equiv.Perm.mul_apply, hai_p00, hai_b]
  have hh_inv_p10 : (h⁻¹ ^ 2) p10 = b := by
    rw [pow_two, Equiv.Perm.mul_apply, hai_p10, hai_p00]
  have hh_inv_p01 : (h⁻¹ ^ 2) p01 = p01 := by
    rw [pow_two, Equiv.Perm.mul_apply, hai_p01, hai_p01]
  have hs01_eq : s01 = Equiv.swap a p01 * Equiv.swap a b := by
    have hconj := conj_swap_mul_swap (h⁻¹ ^ 2) p00 p10 p01
    rw [hh_inv_p00, hh_inv_p10, hh_inv_p01, ← hc_eq] at hconj
    simpa [s01, mul_assoc, inv_pow] using hconj
  have hp01_mem : Equiv.swap a p01 * Equiv.swap a b ∈ moveGroup crossOrigami :=
    hs01_eq ▸ hs01_mem
  have hv_step : ∀ x : crossSquares,
      Equiv.swap a x * Equiv.swap a b ∈ moveGroup crossOrigami →
        Equiv.swap a (v x) * Equiv.swap a b ∈ moveGroup crossOrigami := by
    intro x hx
    have hm : v * (Equiv.swap a x * Equiv.swap a b) * v⁻¹ ∈ moveGroup crossOrigami :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ hv_mem hx) (Subgroup.inv_mem _ hv_mem)
    have hconj := conj_swap_mul_swap v a b x
    rw [hv_a, hv_b] at hconj
    rwa [← hconj]
  have hp02_mem : Equiv.swap a p02 * Equiv.swap a b ∈ moveGroup crossOrigami :=
    hv_p01 ▸ hv_step p01 hp01_mem
  have hp0m2_mem : Equiv.swap a p0m2 * Equiv.swap a b ∈ moveGroup crossOrigami :=
    hv_p02 ▸ hv_step p02 hp02_mem
  have hp0m1_mem : Equiv.swap a p0m1 * Equiv.swap a b ∈ moveGroup crossOrigami :=
    hv_p0m2 ▸ hv_step p0m2 hp0m2_mem
  have hp00_mem : Equiv.swap a p00 * Equiv.swap a b ∈ moveGroup crossOrigami :=
    hv_p0m1 ▸ hv_step p0m1 hp0m1_mem
  let s012 : Equiv.Perm crossSquares := Equiv.swap a p00 * Equiv.swap a b
  let w : Equiv.Perm crossSquares := h ^ 2 * s012 * h⁻¹ ^ 2
  have hw_mem : w ∈ moveGroup crossOrigami :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ hh_mem 2) hp00_mem)
      (Subgroup.pow_mem _ (Subgroup.inv_mem _ hh_mem) 2)
  have hh2_a : (h ^ 2) a = p00 := by rw [pow_two, Equiv.Perm.mul_apply, ha_a, ha_b]
  have hh2_b : (h ^ 2) b = p10 := by rw [pow_two, Equiv.Perm.mul_apply, ha_b, ha_p00]
  have hh2_p00 : (h ^ 2) p00 = p20 := by rw [pow_two, Equiv.Perm.mul_apply, ha_p00, ha_p10]
  have hw_eq : w = Equiv.swap p00 p20 * Equiv.swap p00 p10 := by
    have hconj := conj_swap_mul_swap (h ^ 2) a b p00
    rw [hh2_a, hh2_b, hh2_p00] at hconj
    simpa [w, s012, inv_pow] using hconj
  have hwa : w a = a := by
    rw [hw_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hwb : w b = b := by
    rw [hw_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hw_step : ∀ x : crossSquares,
      Equiv.swap a x * Equiv.swap a b ∈ moveGroup crossOrigami →
        Equiv.swap a (w x) * Equiv.swap a b ∈ moveGroup crossOrigami := by
    intro x hx
    have hm : w * (Equiv.swap a x * Equiv.swap a b) * w⁻¹ ∈ moveGroup crossOrigami :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ hw_mem hx) (Subgroup.inv_mem _ hw_mem)
    have hconj := conj_swap_mul_swap w a b x
    rw [hwa, hwb] at hconj
    rwa [← hconj]
  have hp10_mem : Equiv.swap a p10 * Equiv.swap a b ∈ moveGroup crossOrigami := by
    have hwp00 : w p00 = p10 := by
      rw [hw_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    exact hwp00 ▸ hw_step p00 hp00_mem
  have hp20_mem : Equiv.swap a p20 * Equiv.swap a b ∈ moveGroup crossOrigami := by
    have hwp10 : w p10 = p20 := by
      rw [hw_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact hwp10 ▸ hw_step p10 hp10_mem
  refine alternatingGroup_le_of_basePair_threeCycles (a := a) (b := b) fun x hxa hxb ↦ ?_
  have hp_mem : x.1 ∈ crossTargetFinset := crossSquares_eq_target ▸ x.2
  simp only [crossTargetFinset, Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with hx | hx | hx | hx | hx | hx | hx | hx | hx
  · exact absurd (Subtype.ext hx) hxa
  · exact absurd (Subtype.ext hx) hxb
  · exact (Subtype.ext hx : x = p00) ▸ hp00_mem
  · exact (Subtype.ext hx : x = p10) ▸ hp10_mem
  · exact (Subtype.ext hx : x = p20) ▸ hp20_mem
  · exact (Subtype.ext hx : x = p0m2) ▸ hp0m2_mem
  · exact (Subtype.ext hx : x = p0m1) ▸ hp0m1_mem
  · exact (Subtype.ext hx : x = p01) ▸ hp01_mem
  · exact (Subtype.ext hx : x = p02) ▸ hp02_mem

/-- The Figure 3 / Figure 6(b) `(1, 4, 4)` cross-board configuration graph is connected. -/
theorem cross_configGraph_connected :
    (configGraph crossOrigami crossScheme).Connected :=
  configGraph_connected_of_alternatingGroup_le crossOrigami crossScheme
    ⟨crossHomeConfig⟩ alternatingGroup_le_moveGroup_cross ⟨1, by simp⟩

end CrossConnected

section Figure4DiamondMove

/-- The 13-square L1 diamond shape `{(x, y) | |x| + |y| ≤ 2}` shown in Figure 4 (`move.pdf`). -/
def fig4DiamondSquares : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-2 : ℤ) 2) ×ˢ (Finset.Icc (-2 : ℤ) 2)).filter
    fun p ↦ p.1.natAbs + p.2.natAbs ≤ 2

/-- `fig4DiamondSquares` has cardinality 13. -/
theorem card_fig4DiamondSquares : fig4DiamondSquares.card = 13 := by decide

/-- Color scheme for Figure 4 (`0` = pink, `1` = cyan, `2` = purple): `(5, 4, 4)`. -/
def fig4Scheme : Fin 3 → ℕ
  | 0 => 5
  | 1 => 4
  | 2 => 4

/-- Initial configuration shown on the left of Figure 4 (`move.pdf`). -/
def fig4Before : Config fig4DiamondSquares (Fin 3) fig4Scheme where
  color s := match s.1 with
    | (0, 2) | (-1, 0) | (2, 0) | (0, -1) | (1, -1) => 0
    | (-1, 1) | (1, 1) | (1, 0) | (0, -2) => 1
    | _ => 2
  card_fiber c := by
    fin_cases c <;> decide

/-- Resulting configuration shown on the right of Figure 4 (`move.pdf`). -/
def fig4After : Config fig4DiamondSquares (Fin 3) fig4Scheme where
  color s := match s.1 with
    | (0, 2) | (-2, 0) | (0, 0) | (0, -1) | (1, -1) => 0
    | (-1, 1) | (1, 1) | (2, 0) | (0, -2) => 1
    | _ => 2
  card_fiber c := by
    fin_cases c <;> decide

private lemma fig4_σa_row0 (x : ℤ) (hx : (x, 0) ∈ fig4DiamondSquares) :
    ((standardPasting fig4DiamondSquares).σa ⟨(x, 0), hx⟩).1 =
      if x = 2 then (-2, 0) else (x + 1, 0) := by
  have hx_abs : -2 ≤ x ∧ x ≤ 2 := by
    simp only [fig4DiamondSquares, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    omega
  rcases (by omega : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2) with
    rfl | rfl | rfl | rfl | rfl
  · exact standardPasting_σa_of_right_mem ⟨(-2, 0), by decide⟩ (by decide)
  · exact standardPasting_σa_of_right_mem ⟨(-1, 0), by decide⟩ (by decide)
  · exact standardPasting_σa_of_right_mem ⟨(0, 0), by decide⟩ (by decide)
  · exact standardPasting_σa_of_right_mem ⟨(1, 0), by decide⟩ (by decide)
  · exact standardPasting_σa_of_right_notMem ⟨(2, 0), by decide⟩ (-2) (by decide)
      (by dsimp only; omega) (by decide) fun z hz1 hz2 ↦ by
        dsimp only at hz2
        rcases (by omega : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2) with
          rfl | rfl | rfl | rfl | rfl <;> decide

private def fig4Row0Prev (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.2 = 0 then
    if p.1 = -2 then (2, 0) else (p.1 - 1, 0)
  else p

private lemma fig4Before_match_eq :
    ∀ p ∈ fig4DiamondSquares,
      (match fig4Row0Prev p with
        | (0, 2) | (-1, 0) | (2, 0) | (0, -1) | (1, -1) => (0 : Fin 3)
        | (-1, 1) | (1, 1) | (1, 0) | (0, -2) => 1
        | _ => 2) =
      (match p with
        | (0, 2) | (-2, 0) | (0, 0) | (0, -1) | (1, -1) => (0 : Fin 3)
        | (-1, 1) | (1, 1) | (2, 0) | (0, -2) => 1
        | _ => 2) := by
  decide

/-- Shifting the middle row of `fig4Before` one step to the right yields `fig4After`
(Figure 4, `move.pdf`). -/
theorem fig4_horizMove_eq :
    applyMove (horizMovePerm (standardPasting fig4DiamondSquares) ⟨(0, 0), by decide⟩)
      fig4Before = fig4After := by
  classical
  let O := standardPasting fig4DiamondSquares
  let s₀ : fig4DiamondSquares := ⟨(0, 0), by decide⟩
  have hnot : ∀ t : fig4DiamondSquares, t.1.2 ≠ 0 → horizMovePerm O s₀ t = t := by
    intro t ht
    rw [horizMovePerm_apply]
    have hnot_sc : ¬ O.σa.SameCycle s₀ t := by
      rintro ⟨n, rfl⟩
      exact ht ((perm_zpow_preserve O.σa (fun x ↦ x.1.2)
        (standardPasting_σa_snd fig4DiamondSquares) n s₀).trans rfl)
    simp [hnot_sc]
  have h10 : O.σa s₀ = ⟨(1, 0), by decide⟩ := Subtype.ext (fig4_σa_row0 0 (by decide))
  have h20 : O.σa ⟨(1, 0), by decide⟩ = ⟨(2, 0), by decide⟩ :=
    Subtype.ext (fig4_σa_row0 1 (by decide))
  have hm20 : O.σa ⟨(2, 0), by decide⟩ = ⟨(-2, 0), by decide⟩ :=
    Subtype.ext (fig4_σa_row0 2 (by decide))
  have hm10 : O.σa ⟨(-2, 0), by decide⟩ = ⟨(-1, 0), by decide⟩ :=
    Subtype.ext (fig4_σa_row0 (-2) (by decide))
  have h00 : O.σa ⟨(-1, 0), by decide⟩ = s₀ :=
    Subtype.ext (fig4_σa_row0 (-1) (by decide))
  have hsc0 : O.σa.SameCycle s₀ s₀ := Equiv.Perm.SameCycle.refl _ _
  have hsc10 : O.σa.SameCycle s₀ ⟨(1, 0), by decide⟩ := ⟨1, by simpa using h10⟩
  have hsc20 : O.σa.SameCycle s₀ ⟨(2, 0), by decide⟩ := hsc10.trans ⟨1, by simpa using h20⟩
  have hscm20 : O.σa.SameCycle s₀ ⟨(-2, 0), by decide⟩ := hsc20.trans ⟨1, by simpa using hm20⟩
  have hscm10 : O.σa.SameCycle s₀ ⟨(-1, 0), by decide⟩ := hscm20.trans ⟨1, by simpa using hm10⟩
  have hm20' : horizMovePerm O s₀ ⟨(2, 0), by decide⟩ = ⟨(-2, 0), by decide⟩ := by
    rw [horizMovePerm_apply]; simp only [hsc20, ↓reduceIte]; exact hm20
  have hmm10' : horizMovePerm O s₀ ⟨(-2, 0), by decide⟩ = ⟨(-1, 0), by decide⟩ := by
    rw [horizMovePerm_apply]; simp only [hscm20, ↓reduceIte]; exact hm10
  have hm00' : horizMovePerm O s₀ ⟨(-1, 0), by decide⟩ = s₀ := by
    rw [horizMovePerm_apply]; simp only [hscm10, ↓reduceIte]; exact h00
  have hm10' : horizMovePerm O s₀ s₀ = ⟨(1, 0), by decide⟩ := by
    rw [horizMovePerm_apply]; simp only [hsc0, ↓reduceIte]; exact h10
  have hm2' : horizMovePerm O s₀ ⟨(1, 0), by decide⟩ = ⟨(2, 0), by decide⟩ := by
    rw [horizMovePerm_apply]; simp only [hsc10, ↓reduceIte]; exact h20
  have h_inv_val : ∀ s : fig4DiamondSquares,
      ((horizMovePerm O s₀)⁻¹ s).1 = fig4Row0Prev s.1 := by
    intro ⟨⟨x, y⟩, hs⟩
    by_cases hy : y = 0
    · subst hy
      have hx : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by
        simp only [fig4DiamondSquares, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hs
        omega
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · change ((horizMovePerm O s₀)⁻¹ ⟨(-2, 0), by decide⟩).1 = fig4Row0Prev (-2, 0)
        rw [Equiv.Perm.inv_eq_iff_eq.mpr hm20'.symm]; decide
      · change ((horizMovePerm O s₀)⁻¹ ⟨(-1, 0), by decide⟩).1 = fig4Row0Prev (-1, 0)
        rw [Equiv.Perm.inv_eq_iff_eq.mpr hmm10'.symm]; decide
      · change ((horizMovePerm O s₀)⁻¹ s₀).1 = fig4Row0Prev (0, 0)
        rw [Equiv.Perm.inv_eq_iff_eq.mpr hm00'.symm]; decide
      · change ((horizMovePerm O s₀)⁻¹ ⟨(1, 0), by decide⟩).1 = fig4Row0Prev (1, 0)
        rw [Equiv.Perm.inv_eq_iff_eq.mpr hm10'.symm]; decide
      · change ((horizMovePerm O s₀)⁻¹ ⟨(2, 0), by decide⟩).1 = fig4Row0Prev (2, 0)
        rw [Equiv.Perm.inv_eq_iff_eq.mpr hm2'.symm]; decide
    · have hinv : (horizMovePerm O s₀)⁻¹ ⟨(x, y), hs⟩ = ⟨(x, y), hs⟩ :=
        Equiv.Perm.inv_eq_iff_eq.mpr (hnot ⟨(x, y), hs⟩ hy).symm
      rw [hinv]; simp [fig4Row0Prev, hy]
  have h_before_eq : ∀ (t : fig4DiamondSquares) (p : ℤ × ℤ), t.1 = p →
      fig4Before.color t = match p with
        | (0, 2) | (-1, 0) | (2, 0) | (0, -1) | (1, -1) => 0
        | (-1, 1) | (1, 1) | (1, 0) | (0, -2) => 1
        | _ => 2 := fun t p hp ↦ by dsimp only [fig4Before]; rw [hp]
  have h_after_eq : ∀ (t : fig4DiamondSquares) (p : ℤ × ℤ), t.1 = p →
      fig4After.color t = match p with
        | (0, 2) | (-2, 0) | (0, 0) | (0, -1) | (1, -1) => 0
        | (-1, 1) | (1, 1) | (2, 0) | (0, -2) => 1
        | _ => 2 := fun t p hp ↦ by dsimp only [fig4After]; rw [hp]
  refine Config.ext (funext fun s ↦ ?_)
  rw [applyMove_color, h_before_eq _ _ (h_inv_val s), h_after_eq _ s.1 rfl]
  exact fig4Before_match_eq s.1 s.2

end Figure4DiamondMove

end Papers.arxiv_2208_01367
