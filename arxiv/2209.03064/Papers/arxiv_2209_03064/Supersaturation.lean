module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, Oliver Roche-Newton,
   "Counting arcs in $\mathbb F_q^2$", arXiv:2209.03064, https://arxiv.org/abs/2209.03064.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03064.Basic
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Karamata's Inequality and Supersaturation for Collinear Triples

This module formalizes Section 2.2 and Section 3.1 (`\eqref{Acases}`–`\eqref{dbound}`) of
*Counting arcs in $\mathbb F_q^2$* (`arXiv:2209.03064`):

1. **Majorization and Karamata's inequality (`IsMajorizedBy`, `karamata_inequality`)**:
   For two non-increasing finite sequences `x, y : Fin n → ℝ` in a convex domain `I` with
   `∑ i < m, y i ≤ ∑ i < m, x i` (`\eqref{major1}`) and `∑ i, y i = ∑ i, x i` (`\eqref{major2}`),
   every convex function `f : ℝ → ℝ` on `I` satisfies `∑ i, f (y i) ≤ ∑ i, f (x i)`.
2. **Point-weight lower bound and supersaturation (`weight_ge_of_card_eq`,
   `collinearTripleCount_ge_of_card_eq`)**:
   For `P ⊆ F × F` with `#P = k * (q + 1) + x + 1` and `0 ≤ x ≤ q + 1`, each point `v ∈ P` has
   weight `W(v) ≥ (k.choose 2 * (q + 1) + k * x) / 3`, yielding
   `T(P) ≥ (1 / 3) * (k.choose 2 * (q + 1) + k * x) * #P`.
3. **Corollaries and hypergraph degree bounds (`card_le_of_collinearTripleCount_le`,
   `collinearTripleCount_ge_cube_div`, `card_le_max_two_mul_or_four_rpow`,
   `avgDegree_inducedCollinearHypergraph_ge`)**:
   - : `4 / q < γ ≤ 1` and `T(P) ≤ γ * q ^ 2 / 6` imply `#P ≤ (1 + γ) * q`.
   - : `q ≥ 8` and `#P ≥ 2 * q` imply `T(P) ≥ #P ^ 3 / (64 * q)`.
   - `\eqref{Acases}` and `\eqref{dbound}`: `#A ≤ max (2 * q) (4 * q ^ (1 / 3) * T(A) ^ (1 / 3))`
     and `T(A) ≥ q ^ 2 → d(ℋ[A]) ≥ 3 * T(A) ^ (2 / 3) / (4 * q ^ (1 / 3))`.

## Main declarations

- `Papers.arxiv_2209_03064.IsMajorizedBy`, `karamata_inequality`
- `Papers.arxiv_2209_03064.weight_ge_of_card_eq`,
  `Papers.arxiv_2209_03064.collinearTripleCount_ge_of_card_eq`
- `Papers.arxiv_2209_03064.card_le_of_collinearTripleCount_le`,
  `Papers.arxiv_2209_03064.collinearTripleCount_ge_cube_div`
- `Papers.arxiv_2209_03064.card_le_max_two_mul_or_four_rpow`,
  `Papers.arxiv_2209_03064.avgDegree_inducedCollinearHypergraph_ge`
-/

public section

open Finset

namespace Papers.arxiv_2209_03064

section Karamata

/-- Majorization `\eqref{major1}`–`\eqref{major2}` for two finite sequences `x, y : Fin n → ℝ`:
both are non-increasing, every prefix sum of `x` dominates that of `y`, and their total sums
agree. -/
@[expose] def IsMajorizedBy {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  Antitone x ∧ Antitone y ∧
    (∀ m ≤ n, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), y i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), x i) ∧
    ∑ i : Fin n, y i = ∑ i : Fin n, x i

theorem isMajorizedBy_def {n : ℕ} (x y : Fin n → ℝ) :
    IsMajorizedBy x y ↔
      Antitone x ∧ Antitone y ∧
        (∀ m ≤ n, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), y i ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), x i) ∧
        ∑ i : Fin n, y i = ∑ i : Fin n, x i :=
  Iff.rfl

private lemma slope_le_slope_of_lt {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {a b c : ℝ} (ha : a ∈ I) (hc : c ∈ I) (hab : a < b) (hbc : b < c) :
    (f b - f a) / (b - a) ≤ (f c - f a) / (c - a) ∧
      (f c - f a) / (c - a) ≤ (f c - f b) / (c - b) := by
  have hsl := hf.slope_mono_adjacent ha hc hab hbc
  have hab0 : 0 < b - a := sub_pos.mpr hab
  have hbc0 : 0 < c - b := sub_pos.mpr hbc
  have hac0 : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  rw [div_le_div_iff₀ hab0 hbc0] at hsl
  constructor
  · rw [div_le_div_iff₀ hab0 hac0]
    nlinarith
  · rw [div_le_div_iff₀ hac0 hbc0]
    nlinarith

private lemma slope_le_slope_of_le {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ∈ I) (hb₁ : b₁ ∈ I) (ha₂ : a₂ ∈ I) (hb₂ : b₂ ∈ I)
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (f b₁ - f a₁) / (b₁ - a₁) ≤ (f b₂ - f a₂) / (b₂ - a₂) := by
  rcases eq_or_lt_of_le ha with rfl | ha_lt
  · rcases eq_or_lt_of_le hb with rfl | hb_lt
    · exact le_rfl
    · exact (slope_le_slope_of_lt hf ha₁ hb₂ hab₁ hb_lt).1
  · rcases lt_trichotomy b₁ a₂ with hb₁a₂ | rfl | ha₂b₁
    · have h1 := hf.slope_mono_adjacent ha₁ ha₂ hab₁ hb₁a₂
      have h2 := hf.slope_mono_adjacent hb₁ hb₂ hb₁a₂ hab₂
      exact h1.trans h2
    · exact hf.slope_mono_adjacent ha₁ hb₂ hab₁ hab₂
    · have h1 := (slope_le_slope_of_lt hf ha₁ hb₁ ha_lt ha₂b₁).2
      rcases eq_or_lt_of_le hb with rfl | hb_lt
      · exact h1
      · exact h1.trans (slope_le_slope_of_lt hf ha₂ hb₂ ha₂b₁ hb_lt).1

private lemma abel_sum_nonneg (n : ℕ) (c d : ℕ → ℝ)
    (hc : ∀ k < n, k + 1 < n → c (k + 1) ≤ c k)
    (hpart : ∀ m ≤ n, 0 ≤ ∑ i ∈ range m, d i)
    (htot : ∑ i ∈ range n, d i = 0) :
    0 ≤ ∑ i ∈ range n, c i * d i := by
  let S : ℕ → ℝ := fun m ↦ ∑ i ∈ range m, d i
  have hS0 : S 0 = 0 := by simp [S]
  have hSn : S n = 0 := htot
  have hd : ∀ k : ℕ, d k = S (k + 1) - S k := fun k ↦ by
    simp [S, sum_range_succ]
  have hidentity : ∀ m : ℕ,
      ∑ i ∈ range m, c i * d i =
        (∑ k ∈ range (m - 1), (c k - c (k + 1)) * S (k + 1)) +
          (if m = 0 then 0 else c (m - 1) * S m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.add_sub_cancel]
      rcases eq_or_ne m 0 with rfl | hm
      · simp [hd 0, hS0]
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          sum_range_succ, hd (k + 1)]
        ring
  rw [hidentity n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, hSn, mul_zero, add_zero]
    refine sum_nonneg fun k hk ↦ ?_
    rw [mem_range] at hk
    have hck : 0 ≤ c k - c (k + 1) := sub_nonneg.mpr (hc k (by omega) (by omega))
    have hSk : 0 ≤ S (k + 1) := hpart (k + 1) (by omega)
    exact mul_nonneg hck hSk

/-- **Karamata's inequality**: if `f : ℝ → ℝ` is convex on `I` and
`x, y : Fin n → ℝ` are non-increasing sequences in `I` with `x` majorizing `y`, then
`∑ i, f (y i) ≤ ∑ i, f (x i)`. -/
theorem karamata_inequality {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {x y : Fin n → ℝ} (hxI : ∀ i, x i ∈ I) (hyI : ∀ i, y i ∈ I)
    (hmaj : IsMajorizedBy x y) :
    ∑ i : Fin n, f (y i) ≤ ∑ i : Fin n, f (x i) := by
  rcases hmaj with ⟨hx_anti, hy_anti, hpart, htot⟩
  by_cases hAllEq : ∀ i : Fin n, x i = y i
  · exact le_of_eq (sum_congr rfl fun i _ ↦ by rw [hAllEq i])
  · push Not at hAllEq
    let active : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i)
    have hactive_ne : active.Nonempty := by
      rcases hAllEq with ⟨i₀, hi₀⟩
      exact ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hi₀⟩⟩
    let slope : Fin n → ℝ := fun i ↦ (f (x i) - f (y i)) / (x i - y i)
    have hslope_anti : ∀ {i j : Fin n}, i ∈ active → j ∈ active → i ≤ j → slope j ≤ slope i := by
      intro i j hi hj hij
      have hne_i : x i ≠ y i := (mem_filter.mp hi).2
      have hne_j : x j ≠ y j := (mem_filter.mp hj).2
      let a₁ := min (x j) (y j)
      let b₁ := max (x j) (y j)
      let a₂ := min (x i) (y i)
      let b₂ := max (x i) (y i)
      have ha₁ : a₁ ∈ I := by
        dsimp only [a₁]; rcases le_total (x j) (y j) with h | h
        · rw [min_eq_left h]; exact hxI j
        · rw [min_eq_right h]; exact hyI j
      have hb₁ : b₁ ∈ I := by
        dsimp only [b₁]; rcases le_total (x j) (y j) with h | h
        · rw [max_eq_right h]; exact hyI j
        · rw [max_eq_left h]; exact hxI j
      have ha₂ : a₂ ∈ I := by
        dsimp only [a₂]; rcases le_total (x i) (y i) with h | h
        · rw [min_eq_left h]; exact hxI i
        · rw [min_eq_right h]; exact hyI i
      have hb₂ : b₂ ∈ I := by
        dsimp only [b₂]; rcases le_total (x i) (y i) with h | h
        · rw [max_eq_right h]; exact hyI i
        · rw [max_eq_left h]; exact hxI i
      have hab₁ : a₁ < b₁ := min_lt_max.mpr hne_j
      have hab₂ : a₂ < b₂ := min_lt_max.mpr hne_i
      have ha_le : a₁ ≤ a₂ := min_le_min (hx_anti hij) (hy_anti hij)
      have hb_le : b₁ ≤ b₂ := max_le_max (hx_anti hij) (hy_anti hij)
      have hsl := slope_le_slope_of_le hf ha₁ hb₁ ha₂ hb₂ hab₁ hab₂ ha_le hb_le
      have h_eq_j : slope j = (f b₁ - f a₁) / (b₁ - a₁) := by
        dsimp only [slope, a₁, b₁]
        rcases lt_or_gt_of_ne hne_j with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          have h1 : x j - y j ≠ 0 := sub_ne_zero.mpr hne_j
          have h2 : y j - x j ≠ 0 := sub_ne_zero.mpr hne_j.symm
          field_simp [h1, h2]
          ring
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      have h_eq_i : slope i = (f b₂ - f a₂) / (b₂ - a₂) := by
        dsimp only [slope, a₂, b₂]
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          have h1 : x i - y i ≠ 0 := sub_ne_zero.mpr hne_i
          have h2 : y i - x i ≠ 0 := sub_ne_zero.mpr hne_i.symm
          field_simp [h1, h2]
          ring
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      rw [h_eq_j, h_eq_i]
      exact hsl
    let upSet : Fin n → Finset ℝ := fun i ↦ (active.filter (fun j ↦ i ≤ j)).image slope
    let loSet : Fin n → Finset ℝ := fun i ↦ (active.filter (fun j ↦ j ≤ i)).image slope
    let c : Fin n → ℝ := fun i ↦
      if h : (upSet i).Nonempty then (upSet i).max' h
      else if h' : (loSet i).Nonempty then (loSet i).min' h'
      else 0
    have hc_eq_slope : ∀ i ∈ active, c i = slope i := by
      intro i hi
      have hup : (upSet i).Nonempty :=
        ⟨slope i, mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, le_rfl⟩, rfl⟩⟩
      dsimp only [c]
      split_ifs
      refine le_antisymm ?_ (le_max' _ _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, le_rfl⟩, rfl⟩))
      rw [max'_le_iff]
      intro s hs
      rcases mem_image.mp hs with ⟨j, hj, rfl⟩
      exact hslope_anti hi (mem_filter.mp hj).1 (mem_filter.mp hj).2
    have hc_anti : Antitone c := by
      intro i₁ i₂ hi₁₂
      by_cases hup₂ : (upSet i₂).Nonempty
      · have hup₁ : (upSet i₁).Nonempty := by
          rcases hup₂ with ⟨s, hs⟩
          rcases mem_image.mp hs with ⟨j, hj, rfl⟩
          exact ⟨slope j, mem_image.mpr ⟨j, mem_filter.mpr
            ⟨(mem_filter.mp hj).1, hi₁₂.trans (mem_filter.mp hj).2⟩, rfl⟩⟩
        dsimp only [c]
        split_ifs
        rw [max'_le_iff]
        intro s hs
        rcases mem_image.mp hs with ⟨j, hj, rfl⟩
        exact le_max' (upSet i₁) _ (mem_image.mpr ⟨j, mem_filter.mpr
          ⟨(mem_filter.mp hj).1, hi₁₂.trans (mem_filter.mp hj).2⟩, rfl⟩)
      · have hlo₂ : (loSet i₂).Nonempty := by
          rcases hactive_ne with ⟨j₀, hj₀⟩
          have hj₀_le : j₀ ≤ i₂ := by
            by_contra hlt
            push Not at hlt
            exact hup₂ ⟨slope j₀, mem_image.mpr ⟨j₀, mem_filter.mpr ⟨hj₀, hlt.le⟩, rfl⟩⟩
          exact ⟨slope j₀, mem_image.mpr ⟨j₀, mem_filter.mpr ⟨hj₀, hj₀_le⟩, rfl⟩⟩
        by_cases hup₁ : (upSet i₁).Nonempty
        · dsimp only [c]
          split_ifs
          rcases hup₁ with ⟨s, hs⟩
          rcases mem_image.mp hs with ⟨j, hj, rfl⟩
          have hj_act : j ∈ active := (mem_filter.mp hj).1
          have hj_le₂ : j ≤ i₂ := by
            by_contra hlt
            push Not at hlt
            exact hup₂ ⟨slope j, mem_image.mpr ⟨j, mem_filter.mpr ⟨hj_act, hlt.le⟩, rfl⟩⟩
          have hmem_lo₂ : slope j ∈ loSet i₂ :=
            mem_image.mpr ⟨j, mem_filter.mpr ⟨hj_act, hj_le₂⟩, rfl⟩
          exact (min'_le (loSet i₂) _ hmem_lo₂).trans (le_max' (upSet i₁) _ hs)
        · have hlo₁ : (loSet i₁).Nonempty := by
            rcases hactive_ne with ⟨j₀, hj₀⟩
            have hj₀_le : j₀ ≤ i₁ := by
              by_contra hlt
              push Not at hlt
              exact hup₁ ⟨slope j₀, mem_image.mpr ⟨j₀, mem_filter.mpr ⟨hj₀, hlt.le⟩, rfl⟩⟩
            exact ⟨slope j₀, mem_image.mpr ⟨j₀, mem_filter.mpr ⟨hj₀, hj₀_le⟩, rfl⟩⟩
          dsimp only [c]
          split_ifs
          rw [le_min'_iff]
          intro s hs
          rcases mem_image.mp hs with ⟨j, hj, rfl⟩
          have hj_le₁ : j ≤ i₁ := (mem_filter.mp hj).2
          exact min'_le (loSet i₂) _ (mem_image.mpr ⟨j, mem_filter.mpr
            ⟨(mem_filter.mp hj).1, hj_le₁.trans hi₁₂⟩, rfl⟩)
    have hterm : ∀ i : Fin n, f (x i) - f (y i) = c i * (x i - y i) := by
      intro i
      by_cases hxy : x i = y i
      · simp [hxy]
      · have hi : i ∈ active := mem_filter.mpr ⟨mem_univ i, hxy⟩
        rw [hc_eq_slope i hi]
        dsimp only [slope]
        exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)).symm
    let cN : ℕ → ℝ := fun k ↦ if hk : k < n then c ⟨k, hk⟩ else 0
    let dN : ℕ → ℝ := fun k ↦ if hk : k < n then x ⟨k, hk⟩ - y ⟨k, hk⟩ else 0
    have hsum_d : ∀ m ≤ n,
        ∑ k ∈ range m, dN k =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), x i) -
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), y i) := by
      intro m hm
      rw [← sum_sub_distrib]
      refine sum_bij (fun k hk ↦ (⟨k, (mem_range.mp hk).trans_le hm⟩ : Fin n))
        (fun k hk ↦ mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩)
        (fun _ _ _ _ hEq ↦ congrArg Fin.val hEq)
        (fun i hi ↦ ⟨i.1, mem_range.mpr (mem_filter.mp hi).2, Fin.ext rfl⟩)
        (fun k hk ↦ ?_)
      have hkn : k < n := (mem_range.mp hk).trans_le hm
      simp [dN, hkn]
    have hnonneg := abel_sum_nonneg n cN dN
      (fun k hk hk1 ↦ by
        dsimp only [cN]
        split_ifs
        exact hc_anti (Fin.mk_le_mk.mpr (Nat.le_succ k)))
      (fun m hm ↦ by
        rw [hsum_d m hm]
        exact sub_nonneg.mpr (hpart m hm))
      (by
        rw [hsum_d n le_rfl]
        have huniv : Finset.univ.filter (fun i : Fin n ↦ i.1 < n) = Finset.univ := by
          ext i; simp
        rw [huniv, htot, sub_self])
    have hsum_eq : ∑ i : Fin n, c i * (x i - y i) = ∑ k ∈ range n, cN k * dN k := by
      refine sum_bij (fun i _ ↦ i.1) (fun i _ ↦ mem_range.mpr i.2)
        (fun _ _ _ _ hEq ↦ Fin.ext hEq) (fun k hk ↦ ⟨⟨k, mem_range.mp hk⟩, mem_univ _, rfl⟩)
        (fun i _ ↦ ?_)
      simp [cN, dN]
    have hdiff_nonneg : 0 ≤ ∑ i : Fin n, (f (x i) - f (y i)) := by
      simp_rw [hterm, hsum_eq]
      exact hnonneg
    rw [sum_sub_distrib, sub_nonneg] at hdiff_nonneg
    exact hdiff_nonneg

end Karamata

section Supersaturation

private noncomputable def quadChooseTwo (t : ℝ) : ℝ := t * (t - 1) / 2

private lemma quadChooseTwo_natCast (m : ℕ) :
    quadChooseTwo (m : ℝ) = (m.choose 2 : ℝ) := by
  dsimp only [quadChooseTwo]
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · simp
  · rcases eq_or_lt_of_le (by omega : 1 ≤ m) with rfl | hm2
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have hchoose2 : (k + 2).choose 2 * 2 = (k + 2) * (k + 1) := by
        have h1 : (k + 2).choose 2 * Nat.factorial 2 * Nat.factorial k = Nat.factorial (k + 2) := by
          simpa using Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ k + 2)
        have h2 : Nat.factorial (k + 2) = (k + 2) * (k + 1) * Nat.factorial k := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
          ring
        have h3 : Nat.factorial 2 = 2 := rfl
        rw [h3, h2] at h1
        have h4 := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) h1
        simpa using h4
      have hcast : (((k + 2).choose 2 * 2 : ℕ) : ℝ) = (((k + 2) * (k + 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hchoose2
      push_cast at hcast ⊢
      linarith

private lemma convexOn_quadChooseTwo : ConvexOn ℝ Set.univ quadChooseTwo := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only [quadChooseTwo, smul_eq_mul]
  have hid :
      a * (u * (u - 1) / 2) + b * (v * (v - 1) / 2) -
        ((a * u + b * v) * (a * u + b * v - 1) / 2) =
      a * b * (u - v) ^ 2 / 2 + (1 - a - b) * (a * u ^ 2 + b * v ^ 2) / 2 := by
    ring
  have h1 : 1 - a - b = 0 := by linarith
  rw [h1, zero_mul, zero_div, add_zero] at hid
  have hnn : 0 ≤ a * b * (u - v) ^ 2 / 2 := by positivity
  linarith

private lemma sum_weights_through_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {P : Finset (F × F)} {v : F × F} (hv : v ∈ P) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : FiniteFieldIncidence.AffineLine F ↦
      FiniteFieldIncidence.AffineLine.mem v ℓ),
      ((P ∩ FiniteFieldIncidence.lineFinset ℓ).card - 1) = #P - 1 := by
  let L := Finset.univ.filter (fun ℓ : FiniteFieldIncidence.AffineLine F ↦
    FiniteFieldIncidence.AffineLine.mem v ℓ)
  have hterm :
      ∀ ℓ ∈ L, (P ∩ FiniteFieldIncidence.lineFinset ℓ).card - 1 =
        ((P.erase v) ∩ FiniteFieldIncidence.lineFinset ℓ).card := by
    intro ℓ hℓ
    have hv_mem : v ∈ P ∩ FiniteFieldIncidence.lineFinset ℓ :=
      mem_inter.mpr ⟨hv, FiniteFieldIncidence.mem_lineFinset_iff.mpr (mem_filter.mp hℓ).2⟩
    have herase : (P ∩ FiniteFieldIncidence.lineFinset ℓ).erase v =
        (P.erase v) ∩ FiniteFieldIncidence.lineFinset ℓ := by
      ext p; simp
    rw [← herase, card_erase_of_mem hv_mem]
  have hpart : P.erase v = L.biUnion (fun ℓ ↦ (P.erase v) ∩ FiniteFieldIncidence.lineFinset ℓ) := by
    ext p
    simp only [mem_erase, mem_biUnion, mem_filter, mem_univ, true_and, mem_inter,
      FiniteFieldIncidence.mem_lineFinset_iff, L]
    constructor
    · rintro ⟨hpv, hpP⟩
      refine ⟨FiniteFieldIncidence.lineThrough v p,
        FiniteFieldIncidence.left_mem_lineThrough v p, ⟨hpv, hpP⟩,
        FiniteFieldIncidence.right_mem_lineThrough v p⟩
    · rintro ⟨_, _, hp, _⟩
      exact hp
  have hdisj :
      (L : Set (FiniteFieldIncidence.AffineLine F)).PairwiseDisjoint
        (fun ℓ ↦ (P.erase v) ∩ FiniteFieldIncidence.lineFinset ℓ) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [Function.onFun, disjoint_left]
    intro p hp₁ hp₂
    rcases mem_inter.mp hp₁ with ⟨hpv, hp_line₁⟩
    rcases mem_inter.mp hp₂ with ⟨_, hp_line₂⟩
    have hp_ne : v ≠ p := (mem_erase.mp hpv).1.symm
    exact hne (FiniteFieldIncidence.eq_of_mem_of_mem_of_ne hp_ne
      (mem_filter.mp hℓ₁).2 (FiniteFieldIncidence.mem_lineFinset_iff.mp hp_line₁)
      (mem_filter.mp hℓ₂).2 (FiniteFieldIncidence.mem_lineFinset_iff.mp hp_line₂))
  calc ∑ ℓ ∈ L, ((P ∩ FiniteFieldIncidence.lineFinset ℓ).card - 1)
      = ∑ ℓ ∈ L, ((P.erase v) ∩ FiniteFieldIncidence.lineFinset ℓ).card :=
        sum_congr rfl hterm
    _ = (L.biUnion (fun ℓ ↦ (P.erase v) ∩ FiniteFieldIncidence.lineFinset ℓ)).card :=
        (card_biUnion hdisj).symm
    _ = (P.erase v).card := by rw [← hpart]
    _ = #P - 1 := card_erase_of_mem hv

private lemma majorizes_balanced_of_antitone_nat {n k x : ℕ} (hx : x ≤ n)
    (w : Fin n → ℕ) (hw_anti : Antitone w) (hw_sum : ∑ i : Fin n, w i = k * n + x) :
    IsMajorizedBy (fun i : Fin n ↦ (w i : ℝ))
      (fun i : Fin n ↦ if i.1 < x then ((k + 1 : ℕ) : ℝ) else (k : ℝ)) := by
  refine ⟨fun i j hij ↦ Nat.cast_le.mpr (hw_anti hij), ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have hij' : i.1 ≤ j.1 := hij
      omega
    · exact Nat.cast_le.mpr (Nat.le_succ k)
    · exact le_rfl
  · intro m hm
    have hnat_part :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), (if i.1 < x then k + 1 else k) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), w i := by
      let P_idx := Finset.univ.filter (fun i : Fin n ↦ i.1 < m)
      let Q_idx := Finset.univ.filter (fun i : Fin n ↦ m ≤ i.1)
      have hcardP : #P_idx = m := by
        have hbij : #P_idx = #(range m) := by
          refine card_bij (fun i _ ↦ i.1)
            (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
            (fun _ _ _ _ hEq ↦ Fin.ext hEq)
            (fun r hr ↦ ⟨⟨r, (mem_range.mp hr).trans_le hm⟩,
              mem_filter.mpr ⟨mem_univ _, mem_range.mp hr⟩, rfl⟩)
        rw [hbij, card_range]
      have hcardQ : #Q_idx = n - m := by
        have hcompl : P_idx ∪ Q_idx = Finset.univ := by
          ext i; simp [P_idx, Q_idx]; omega
        have hdisj : Disjoint P_idx Q_idx := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hunion := card_union_of_disjoint hdisj
        rw [hcompl, card_univ, Fintype.card_fin, hcardP] at hunion
        omega
      have hsplit : (∑ i ∈ P_idx, w i) + (∑ i ∈ Q_idx, w i) = k * n + x := by
        have hcompl : P_idx ∪ Q_idx = Finset.univ := by
          ext i; simp [P_idx, Q_idx]; omega
        have hdisj : Disjoint P_idx Q_idx := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        rw [← sum_union hdisj, hcompl, hw_sum]
      change ∑ i ∈ P_idx, (if i.1 < x then k + 1 else k) ≤ ∑ i ∈ P_idx, w i
      rcases le_or_gt m x with hmx | hxm
      · have hlhs : ∑ i ∈ P_idx, (if i.1 < x then k + 1 else k) = m * (k + 1) := by
          have hcongr : ∀ i ∈ P_idx, (if i.1 < x then k + 1 else k) = k + 1 := fun i hi ↦
            ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ((mem_filter.mp hi).2.trans_le hmx))
          rw [sum_congr rfl hcongr, sum_const, hcardP, smul_eq_mul]
        rw [hlhs]
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · by_contra hlt
          push Not at hlt
          let im : Fin n := ⟨m - 1, by omega⟩
          have him : w im ≤ k := by
            by_contra hk1
            push Not at hk1
            have hge : m * (k + 1) ≤ ∑ i ∈ P_idx, w i := by
              calc m * (k + 1)
                  = ∑ _i ∈ P_idx, (k + 1) := by rw [sum_const, hcardP, smul_eq_mul]
                _ ≤ ∑ i ∈ P_idx, w i := sum_le_sum fun i hi ↦ by
                    have hle : i ≤ im := by
                      change i.1 ≤ m - 1
                      have := (mem_filter.mp hi).2
                      omega
                    exact (by omega : k + 1 ≤ w im).trans (hw_anti hle)
            omega
          have hQ_le : ∑ i ∈ Q_idx, w i ≤ (n - m) * k := by
            calc ∑ i ∈ Q_idx, w i
                ≤ ∑ _i ∈ Q_idx, k := sum_le_sum fun i hi ↦ by
                  have hge : im ≤ i := by
                    change m - 1 ≤ i.1
                    have := (mem_filter.mp hi).2
                    omega
                  exact (hw_anti hge).trans him
              _ = (n - m) * k := by rw [sum_const, hcardQ, smul_eq_mul]
          have hbal : m * (k + 1) + (n - m) * k = k * n + m := by
            zify [hm]
            ring
          omega
      · have hlhs : ∑ i ∈ P_idx, (if i.1 < x then k + 1 else k) = m * k + x := by
          let P₁ := P_idx.filter (fun i : Fin n ↦ i.1 < x)
          let P₂ := P_idx.filter (fun i : Fin n ↦ ¬ i.1 < x)
          have hP12 : P₁ ∪ P₂ = P_idx := by
            ext i; simp only [mem_union, mem_filter, P₁, P₂]
            exact ⟨fun h ↦ by rcases h with h | h <;> exact h.1,
              fun h ↦ by by_cases hx' : i.1 < x <;> simp [h, hx']⟩
          have hdisj12 : Disjoint P₁ P₂ := disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
          have hcardP₁ : #P₁ = x := by
            have hbij : #P₁ = #(range x) := by
              refine card_bij (fun i _ ↦ i.1)
                (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
                (fun _ _ _ _ hEq ↦ Fin.ext hEq)
                (fun r hr ↦ ⟨⟨r, (mem_range.mp hr).trans (hxm.trans_le hm)⟩,
                  mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_range.mp hr).trans hxm⟩,
                    mem_range.mp hr⟩, rfl⟩)
            rw [hbij, card_range]
          have hcardP₂ : #P₂ = m - x := by
            have hunion := card_union_of_disjoint hdisj12
            rw [hP12, hcardP, hcardP₁] at hunion
            omega
          rw [← hP12, sum_union hdisj12]
          have hs1 : ∑ i ∈ P₁, (if i.1 < x then k + 1 else k) = x * (k + 1) := by
            rw [sum_congr rfl (fun i hi ↦ ite_eq_left_iff.mpr fun hnot ↦
              False.elim (hnot (mem_filter.mp hi).2)), sum_const, hcardP₁, smul_eq_mul]
          have hs2 : ∑ i ∈ P₂, (if i.1 < x then k + 1 else k) = (m - x) * k := by
            have hcongr : ∀ i ∈ P₂, (if i.1 < x then k + 1 else k) = k := fun i hi ↦ by
              have hi2 : ¬ i.1 < x := (mem_filter.mp hi).2
              exact ite_eq_right_iff.mpr fun hyes ↦ False.elim (hi2 hyes)
            rw [sum_congr rfl hcongr, sum_const, hcardP₂, smul_eq_mul]
          rw [hs1, hs2]
          zify [hxm.le]
          ring
        rw [hlhs]
        rcases eq_or_lt_of_le hm with rfl | hmn
        · have huniv : P_idx = Finset.univ := by ext i; simp [P_idx]
          rw [huniv, hw_sum]
          ring_nf
          exact le_rfl
        · let im : Fin n := ⟨m, hmn⟩
          rcases le_or_gt (w im) k with hwk | hwk
          · have hQ_le : ∑ i ∈ Q_idx, w i ≤ (n - m) * k := by
              calc ∑ i ∈ Q_idx, w i
                  ≤ ∑ _i ∈ Q_idx, k :=
                    sum_le_sum fun i hi ↦ (hw_anti (mem_filter.mp hi).2).trans hwk
                _ = (n - m) * k := by rw [sum_const, hcardQ, smul_eq_mul]
            have hbal : m * k + x + (n - m) * k = k * n + x := by
              zify [hm]
              ring
            omega
          · calc m * k + x
                ≤ m * (k + 1) := by nlinarith
              _ = ∑ _i ∈ P_idx, (k + 1) := by rw [sum_const, hcardP, smul_eq_mul]
              _ ≤ ∑ i ∈ P_idx, w i := sum_le_sum fun i hi ↦ by
                  have hle : i ≤ im := Nat.le_of_lt (mem_filter.mp hi).2
                  exact (by omega : k + 1 ≤ w im).trans (hw_anti hle)
    dsimp only
    exact_mod_cast hnat_part
  · have hnat_tot : ∑ i : Fin n, (if i.1 < x then k + 1 else k) = ∑ i : Fin n, w i := by
      rw [hw_sum]
      let P₁ := Finset.univ.filter (fun i : Fin n ↦ i.1 < x)
      let P₂ := Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < x)
      have hP12 : P₁ ∪ P₂ = Finset.univ := by
        ext i; simp only [mem_union, mem_filter, mem_univ, true_and, P₁, P₂]
        by_cases hx' : i.1 < x <;> simp [hx']
      have hdisj12 : Disjoint P₁ P₂ := disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hcardP₁ : #P₁ = x := by
        have hbij : #P₁ = #(range x) := by
          refine card_bij (fun i _ ↦ i.1)
            (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
            (fun _ _ _ _ hEq ↦ Fin.ext hEq)
            (fun r hr ↦ ⟨⟨r, (mem_range.mp hr).trans_le hx⟩,
              mem_filter.mpr ⟨mem_univ _, mem_range.mp hr⟩, rfl⟩)
        rw [hbij, card_range]
      have hcardP₂ : #P₂ = n - x := by
        have hunion := card_union_of_disjoint hdisj12
        rw [hP12, card_univ, Fintype.card_fin, hcardP₁] at hunion
        omega
      rw [← hP12, sum_union hdisj12]
      have hs1 : ∑ i ∈ P₁, (if i.1 < x then k + 1 else k) = x * (k + 1) := by
        rw [sum_congr rfl (fun i hi ↦ ite_eq_left_iff.mpr fun hnot ↦
          False.elim (hnot (mem_filter.mp hi).2)), sum_const, hcardP₁, smul_eq_mul]
      have hs2 : ∑ i ∈ P₂, (if i.1 < x then k + 1 else k) = (n - x) * k := by
        have hcongr : ∀ i ∈ P₂, (if i.1 < x then k + 1 else k) = k := fun i hi ↦ by
          have hi2 : ¬ i.1 < x := (mem_filter.mp hi).2
          exact ite_eq_right_iff.mpr fun hyes ↦ False.elim (hi2 hyes)
        rw [sum_congr rfl hcongr, sum_const, hcardP₂, smul_eq_mul]
      rw [hs1, hs2]
      zify [hx]
      ring
    dsimp only
    exact_mod_cast hnat_tot

/-- Point-weight lower bound: when `#P = k * (q + 1) + x + 1` with
`0 ≤ x ≤ q + 1`, every point `v ∈ P` satisfies
`W(v) ≥ (1 / 3) * (k.choose 2 * (q + 1) + k * x)`. -/
theorem weight_ge_of_card_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {P : Finset (F × F)} {k x : ℕ} (hx : x ≤ Fintype.card F + 1)
    (hcard : #P = k * (Fintype.card F + 1) + x + 1) {v : F × F} (hv : v ∈ P) :
    (1 / 3 : ℝ) * ((k.choose 2 : ℝ) * ((Fintype.card F : ℝ) + 1) + (k : ℝ) * (x : ℝ)) ≤
      (1 / 3 : ℝ) *
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : FiniteFieldIncidence.AffineLine F ↦
          FiniteFieldIncidence.AffineLine.mem v ℓ),
          (((P ∩ FiniteFieldIncidence.lineFinset ℓ).card - 1).choose 2 : ℝ) := by
  let L := Finset.univ.filter (fun ℓ : FiniteFieldIncidence.AffineLine F ↦
    FiniteFieldIncidence.AffineLine.mem v ℓ)
  have hL_card : #L = Fintype.card F + 1 := FiniteFieldIncidence.card_lines_through v
  let ms : Multiset ℕ := L.val.map (fun ℓ ↦ (P ∩ FiniteFieldIncidence.lineFinset ℓ).card - 1)
  let xs : List ℕ := ms.sort (· ≥ ·)
  have hxs_len : xs.length = Fintype.card F + 1 := by
    rw [Multiset.length_sort, Multiset.card_map, ← Finset.card_def]
    exact hL_card
  let w : Fin (Fintype.card F + 1) → ℕ := fun i ↦ xs[i.1]'(hxs_len.symm ▸ i.2)
  have hw_anti : Antitone w := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij'
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort ms (· ≥ ·))) i.1 j.1
        (hxs_len.symm ▸ i.2) (hxs_len.symm ▸ j.2) hij'
  have hxs_coe : (xs : Multiset ℕ) = ms := Multiset.sort_eq ms (· ≥ ·)
  have hw_sum : ∑ i : Fin (Fintype.card F + 1), w i = k * (Fintype.card F + 1) + x := by
    have hlist : ∑ i : Fin (Fintype.card F + 1), w i = xs.sum := by
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp [hxs_len]) fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_ofFn]
    rw [hlist, ← Multiset.sum_coe, hxs_coe, Finset.sum_map_val]
    have hsum := sum_weights_through_eq hv
    rw [hcard, Nat.add_sub_cancel] at hsum
    exact hsum
  have hmaj := majorizes_balanced_of_antitone_nat hx w hw_anti hw_sum
  have hkar := karamata_inequality convexOn_quadChooseTwo
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _) hmaj
  have hsum_x :
      ∑ i : Fin (Fintype.card F + 1), quadChooseTwo (w i : ℝ) =
        ∑ ℓ ∈ L, (((P ∩ FiniteFieldIncidence.lineFinset ℓ).card - 1).choose 2 : ℝ) := by
    have hlist :
        ∑ i : Fin (Fintype.card F + 1), quadChooseTwo (w i : ℝ) =
          (xs.map (fun m : ℕ ↦ quadChooseTwo (m : ℝ))).sum := by
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp [hxs_len]) fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_ofFn, List.getElem_map]
    have hmap :
        Multiset.ofList (xs.map (fun m : ℕ ↦ quadChooseTwo (m : ℝ))) =
          Multiset.map (fun m : ℕ ↦ quadChooseTwo (m : ℝ)) ↑xs :=
      Multiset.map_coe _ _
    rw [hlist, ← Multiset.sum_coe, hmap, hxs_coe, Multiset.map_map, Finset.sum_map_val]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    simp [quadChooseTwo_natCast]
  have hsum_y :
      ∑ i : Fin (Fintype.card F + 1),
          quadChooseTwo (if i.1 < x then ((k + 1 : ℕ) : ℝ) else (k : ℝ)) =
        (k.choose 2 : ℝ) * ((Fintype.card F : ℝ) + 1) + (k : ℝ) * (x : ℝ) := by
    let P₁ := Finset.univ.filter (fun i : Fin (Fintype.card F + 1) ↦ i.1 < x)
    let P₂ := Finset.univ.filter (fun i : Fin (Fintype.card F + 1) ↦ ¬ i.1 < x)
    have hP12 : P₁ ∪ P₂ = Finset.univ := by
      ext i; simp only [mem_union, mem_filter, mem_univ, true_and, P₁, P₂]
      by_cases hx' : i.1 < x <;> simp [hx']
    have hdisj12 : Disjoint P₁ P₂ := disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hcardP₁ : #P₁ = x := by
      have hbij : #P₁ = #(range x) := by
        refine card_bij (fun i _ ↦ i.1)
          (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
          (fun _ _ _ _ hEq ↦ Fin.ext hEq)
          (fun r hr ↦ ⟨⟨r, (mem_range.mp hr).trans_le hx⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hr⟩, rfl⟩)
      rw [hbij, card_range]
    have hcardP₂ : #P₂ = Fintype.card F + 1 - x := by
      have hunion := card_union_of_disjoint hdisj12
      rw [hP12, card_univ, Fintype.card_fin, hcardP₁] at hunion
      omega
    rw [← hP12, sum_union hdisj12]
    have hs1 :
        ∑ i ∈ P₁, quadChooseTwo (if i.1 < x then ((k + 1 : ℕ) : ℝ) else (k : ℝ)) =
          (x : ℝ) * (((k + 1).choose 2 : ℕ) : ℝ) := by
      have hcongr : ∀ i ∈ P₁,
          quadChooseTwo (if i.1 < x then ((k + 1 : ℕ) : ℝ) else (k : ℝ)) =
            (((k + 1).choose 2 : ℕ) : ℝ) := fun i hi ↦ by
        rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (mem_filter.mp hi).2)),
          quadChooseTwo_natCast]
      rw [sum_congr rfl hcongr, sum_const, hcardP₁, nsmul_eq_mul]
    have hs2 :
        ∑ i ∈ P₂, quadChooseTwo (if i.1 < x then ((k + 1 : ℕ) : ℝ) else (k : ℝ)) =
          ((Fintype.card F + 1 - x : ℕ) : ℝ) * ((k.choose 2 : ℕ) : ℝ) := by
      have hcongr : ∀ i ∈ P₂,
          quadChooseTwo (if i.1 < x then ((k + 1 : ℕ) : ℝ) else (k : ℝ)) =
            ((k.choose 2 : ℕ) : ℝ) := fun i hi ↦ by
        rw [ite_eq_right_iff.mpr (fun hyes ↦ False.elim ((mem_filter.mp hi).2 hyes)),
          quadChooseTwo_natCast]
      rw [sum_congr rfl hcongr, sum_const, hcardP₂, nsmul_eq_mul]
    rw [hs1, hs2, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_sub hx]
    push_cast
    ring
  rw [hsum_x, hsum_y] at hkar
  exact mul_le_mul_of_nonneg_left hkar (by positivity)

/-- **General supersaturation lemma**: if `#P = k * (q + 1) + x + 1` with
`0 ≤ x ≤ q + 1`, then
`T(P) ≥ (1 / 3) * (k.choose 2 * (q + 1) + k * x) * #P`. -/
theorem collinearTripleCount_ge_of_card_eq {F : Type*} [Field F] [Fintype F]
    {P : Finset (F × F)} {k x : ℕ} (hx : x ≤ Fintype.card F + 1)
    (hcard : #P = k * (Fintype.card F + 1) + x + 1) :
    (1 / 3 : ℝ) * ((k.choose 2 : ℝ) * ((Fintype.card F : ℝ) + 1) + (k : ℝ) * (x : ℝ)) *
        (#P : ℝ) ≤
      (collinearTripleCount P : ℝ) := by
  classical
  have hdouble :
      (3 * collinearTripleCount P : ℝ) =
        ∑ v ∈ P,
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : FiniteFieldIncidence.AffineLine F ↦
            FiniteFieldIncidence.AffineLine.mem v ℓ),
            (((P ∩ FiniteFieldIncidence.lineFinset ℓ).card - 1).choose 2 : ℝ) := by
    exact_mod_cast three_mul_collinearTripleCount_eq_sum_points P
  have hsum :
      (#P : ℝ) *
          ((1 / 3 : ℝ) *
            ((k.choose 2 : ℝ) * ((Fintype.card F : ℝ) + 1) + (k : ℝ) * (x : ℝ))) ≤
        (collinearTripleCount P : ℝ) := by
    calc (#P : ℝ) *
          ((1 / 3 : ℝ) *
            ((k.choose 2 : ℝ) * ((Fintype.card F : ℝ) + 1) + (k : ℝ) * (x : ℝ)))
        = ∑ _v ∈ P,
            ((1 / 3 : ℝ) *
              ((k.choose 2 : ℝ) * ((Fintype.card F : ℝ) + 1) + (k : ℝ) * (x : ℝ))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ P,
            ((1 / 3 : ℝ) *
              ∑ ℓ ∈ Finset.univ.filter (fun ℓ : FiniteFieldIncidence.AffineLine F ↦
                FiniteFieldIncidence.AffineLine.mem v ℓ),
                (((P ∩ FiniteFieldIncidence.lineFinset ℓ).card - 1).choose 2 : ℝ)) :=
          sum_le_sum fun v hv ↦ weight_ge_of_card_eq hx hcard hv
      _ = (collinearTripleCount P : ℝ) := by
          rw [← mul_sum, ← hdouble]
          ring
  linarith

/-- **Supersaturation near `q`**: if `4 / q < γ ≤ 1` and
`T(P) ≤ γ * q ^ 2 / 6`, then `#P ≤ (1 + γ) * q`. -/
theorem card_le_of_collinearTripleCount_le {F : Type*} [Field F] [Fintype F]
    {P : Finset (F × F)} {γ : ℝ} (hγ_lo : 4 / (Fintype.card F : ℝ) < γ) (hγ_hi : γ ≤ 1)
    (hT : (collinearTripleCount P : ℝ) ≤ γ * (Fintype.card F : ℝ) ^ 2 / 6) :
    (#P : ℝ) ≤ (1 + γ) * (Fintype.card F : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hγq_gt : 4 < γ * (Fintype.card F : ℝ) := (div_lt_iff₀ hq_pos).mp hγ_lo
  have hP_pos : (0 : ℝ) < (#P : ℝ) := by nlinarith
  have hP_gt : ((Fintype.card F + 2 : ℕ) : ℝ) < (#P : ℝ) := by
    push_cast
    linarith
  have hP_nat : Fintype.card F + 2 < #P := Nat.cast_lt.mp hP_gt
  by_cases hP_le : #P ≤ 2 * Fintype.card F + 2
  · obtain ⟨x, hx_eq⟩ : ∃ x, #P = 1 * (Fintype.card F + 1) + x + 1 :=
      ⟨#P - (Fintype.card F + 2), by omega⟩
    have hx_le : x ≤ Fintype.card F + 1 := by omega
    have hsup := collinearTripleCount_ge_of_card_eq hx_le hx_eq
    have hx_real : γ * (Fintype.card F : ℝ) - 2 < (x : ℝ) := by
      have hcast : (#P : ℝ) = ((1 * (Fintype.card F + 1) + x + 1 : ℕ) : ℝ) :=
        congrArg Nat.cast hx_eq
      push_cast at hcast
      linarith
    have hx_half : γ * (Fintype.card F : ℝ) / 2 < (x : ℝ) := by linarith
    have hsup' : (1 / 3 : ℝ) * (x : ℝ) * (#P : ℝ) ≤ (collinearTripleCount P : ℝ) := by
      simpa using hsup
    have hT_gt : γ * (Fintype.card F : ℝ) ^ 2 / 6 < (collinearTripleCount P : ℝ) := by
      calc γ * (Fintype.card F : ℝ) ^ 2 / 6
          = (1 / 3 : ℝ) * (γ * (Fintype.card F : ℝ) / 2) * (Fintype.card F : ℝ) := by ring
        _ < (1 / 3 : ℝ) * (x : ℝ) * (#P : ℝ) := by
            have h1 : (1 / 3 : ℝ) * (γ * (Fintype.card F : ℝ) / 2) < (1 / 3 : ℝ) * (x : ℝ) := by
              linarith
            exact mul_lt_mul'' h1 (by linarith) (by positivity) (by positivity)
        _ ≤ (collinearTripleCount P : ℝ) := hsup'
    linarith
  · push Not at hP_le
    obtain ⟨x, hx_eq⟩ : ∃ x, #P = 2 * (Fintype.card F + 1) + x + 1 :=
      ⟨#P - (2 * Fintype.card F + 3), by omega⟩
    by_cases hx_le : x ≤ Fintype.card F + 1
    · have hsup := collinearTripleCount_ge_of_card_eq hx_le hx_eq
      have hchoose2 : ((2 : ℕ).choose 2 : ℝ) = 1 := by norm_num
      rw [hchoose2] at hsup
      have hT_gt : γ * (Fintype.card F : ℝ) ^ 2 / 6 < (collinearTripleCount P : ℝ) := by
        calc γ * (Fintype.card F : ℝ) ^ 2 / 6
            ≤ 1 * (Fintype.card F : ℝ) ^ 2 / 6 := by nlinarith
          _ < (1 / 3 : ℝ) * (1 * ((Fintype.card F : ℝ) + 1) + (2 : ℝ) * (x : ℝ)) * (#P : ℝ) := by
              have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg _
              nlinarith
          _ ≤ (collinearTripleCount P : ℝ) := hsup
      linarith
    · push Not at hx_le
      have hP_gt3 : 3 * Fintype.card F + 3 < #P := by omega
      generalize hk_def : (#P - 1) / (Fintype.card F + 1) = k
      generalize hr_def : (#P - 1) % (Fintype.card F + 1) = r
      have hk_ge : 3 ≤ k := by
        rw [← hk_def]
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hr_le : r ≤ Fintype.card F + 1 := by
        rw [← hr_def]
        exact (Nat.mod_lt _ (by omega)).le
      have hkr_eq : #P = k * (Fintype.card F + 1) + r + 1 := by
        have hdiv := Nat.div_add_mod (#P - 1) (Fintype.card F + 1)
        rw [hk_def, hr_def, mul_comm] at hdiv
        omega
      have hsup := collinearTripleCount_ge_of_card_eq hr_le hkr_eq
      have hchoose_ge : (3 : ℝ) ≤ (k.choose 2 : ℝ) := by
        have hc : 3 ≤ k.choose 2 := by
          calc 3 = (3 : ℕ).choose 2 := by decide
            _ ≤ k.choose 2 := Nat.choose_le_choose 2 hk_ge
        exact_mod_cast hc
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
      have h1 :
          (1 / 3 : ℝ) * (3 * ((Fintype.card F : ℝ) + 1)) * (#P : ℝ) ≤
            (1 / 3 : ℝ) * ((k.choose 2 : ℝ) * ((Fintype.card F : ℝ) + 1) + (k : ℝ) * (r : ℝ)) *
              (#P : ℝ) := by
        have hbase : 3 * ((Fintype.card F : ℝ) + 1) ≤
            (k.choose 2 : ℝ) * ((Fintype.card F : ℝ) + 1) + (k : ℝ) * (r : ℝ) := by
          nlinarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbase (by positivity)) hP_pos.le
      have h2 :
          γ * (Fintype.card F : ℝ) ^ 2 / 6 <
            (1 / 3 : ℝ) * (3 * ((Fintype.card F : ℝ) + 1)) * (#P : ℝ) := by
        nlinarith
      linarith

/-- **Cubic supersaturation bound**: for `q ≥ 8` and `#P ≥ 2 * q`,
`T(P) ≥ #P ^ 3 / (64 * q)`. -/
theorem collinearTripleCount_ge_cube_div {F : Type*} [Field F] [Fintype F]
    {P : Finset (F × F)} (hq : 8 ≤ Fintype.card F) (hP : 2 * Fintype.card F ≤ #P) :
    (#P : ℝ) ^ 3 / (64 * (Fintype.card F : ℝ)) ≤ (collinearTripleCount P : ℝ) := by
  generalize hk_def : (#P - 1) / (Fintype.card F + 1) = k
  generalize hx_def : (#P - 1) % (Fintype.card F + 1) = x
  have hx_le : x ≤ Fintype.card F + 1 := by
    rw [← hx_def]
    exact (Nat.mod_lt _ (by omega)).le
  have hkx_eq : #P = k * (Fintype.card F + 1) + x + 1 := by
    have hdiv := Nat.div_add_mod (#P - 1) (Fintype.card F + 1)
    rw [hk_def, hx_def, mul_comm] at hdiv
    omega
  have hsup := collinearTripleCount_ge_of_card_eq hx_le hkx_eq
  have hchoose2 : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    have hc : ((k.choose 2 : ℕ) : ℝ) = quadChooseTwo (k : ℝ) := (quadChooseTwo_natCast k).symm
    rw [hc]
    dsimp only [quadChooseTwo]
    ring
  have hkx_real : (#P : ℝ) = (k : ℝ) * ((Fintype.card F : ℝ) + 1) + (x : ℝ) + 1 := by
    have hc : (#P : ℝ) = ((k * (Fintype.card F + 1) + x + 1 : ℕ) : ℝ) := congrArg Nat.cast hkx_eq
    push_cast at hc
    exact hc
  have hq_real : (8 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hP_real : 2 * (Fintype.card F : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
  have hx_real_le : (x : ℝ) ≤ (Fintype.card F : ℝ) + 1 := by exact_mod_cast hx_le
  have hx_real_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg _
  have hk_real_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hstep1 :
      (1 / 6 : ℝ) * (k : ℝ) * (((k : ℝ) - 1) * ((Fintype.card F : ℝ) + 1) + (x : ℝ)) * (#P : ℝ) ≤
        (collinearTripleCount P : ℝ) := by
    have hbr :
        (1 / 6 : ℝ) * (k : ℝ) * (((k : ℝ) - 1) * ((Fintype.card F : ℝ) + 1) + (x : ℝ)) ≤
          (1 / 3 : ℝ) * ((k.choose 2 : ℝ) * ((Fintype.card F : ℝ) + 1) + (k : ℝ) * (x : ℝ)) := by
      have hid :
          (1 / 3 : ℝ) * ((k.choose 2 : ℝ) * ((Fintype.card F : ℝ) + 1) + (k : ℝ) * (x : ℝ)) -
            (1 / 6 : ℝ) * (k : ℝ) * (((k : ℝ) - 1) * ((Fintype.card F : ℝ) + 1) + (x : ℝ)) =
          (1 / 6 : ℝ) * ((2 * (k.choose 2 : ℝ) - (k : ℝ) * ((k : ℝ) - 1)) *
            ((Fintype.card F : ℝ) + 1) + (k : ℝ) * (x : ℝ)) := by
        ring
      rw [hchoose2, sub_self, zero_mul, zero_add] at hid
      have hkx_nn : 0 ≤ (1 / 6 : ℝ) * ((k : ℝ) * (x : ℝ)) := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_right hbr (Nat.cast_nonneg _)).trans hsup
  have hrel1 : ((k : ℝ) - 1) * ((Fintype.card F : ℝ) + 1) + (x : ℝ) =
      (#P : ℝ) - (Fintype.card F : ℝ) - 2 := by
    linarith [hkx_real]
  have hrel2 : (k : ℝ) * ((Fintype.card F : ℝ) + 1) = (#P : ℝ) - (x : ℝ) - 1 := by
    linarith [hkx_real]
  have hP_sub_ge : (#P : ℝ) - (Fintype.card F : ℝ) - 2 ≤ (k : ℝ) * ((Fintype.card F : ℝ) + 1) := by
    linarith [hrel2, hx_real_le]
  have hP_sub_pos : 0 ≤ (#P : ℝ) - (Fintype.card F : ℝ) - 2 := by linarith
  have hstep2 :
      (1 / 6 : ℝ) * ((#P : ℝ) - (Fintype.card F : ℝ) - 2) ^ 2 * (#P : ℝ) ≤
        ((Fintype.card F : ℝ) + 1) * (collinearTripleCount P : ℝ) := by
    calc (1 / 6 : ℝ) * ((#P : ℝ) - (Fintype.card F : ℝ) - 2) ^ 2 * (#P : ℝ)
        = (1 / 6 : ℝ) * ((#P : ℝ) - (Fintype.card F : ℝ) - 2) *
            ((#P : ℝ) - (Fintype.card F : ℝ) - 2) * (#P : ℝ) := by ring
      _ ≤ (1 / 6 : ℝ) * ((k : ℝ) * ((Fintype.card F : ℝ) + 1)) *
            ((#P : ℝ) - (Fintype.card F : ℝ) - 2) * (#P : ℝ) := by
          have h1 :
              (1 / 6 : ℝ) * ((#P : ℝ) - (Fintype.card F : ℝ) - 2) ≤
                (1 / 6 : ℝ) * ((k : ℝ) * ((Fintype.card F : ℝ) + 1)) := by
            linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 hP_sub_pos) (Nat.cast_nonneg _)
      _ = ((Fintype.card F : ℝ) + 1) *
            ((1 / 6 : ℝ) * (k : ℝ) * (((k : ℝ) - 1) * ((Fintype.card F : ℝ) + 1) + (x : ℝ)) *
              (#P : ℝ)) := by
          rw [hrel1]
          ring
      _ ≤ ((Fintype.card F : ℝ) + 1) * (collinearTripleCount P : ℝ) :=
          mul_le_mul_of_nonneg_left hstep1 (by linarith)
  have h8 : (3 : ℝ) * (#P : ℝ) / 8 ≤ (#P : ℝ) - (Fintype.card F : ℝ) - 2 := by linarith
  have hsq : ((3 : ℝ) * (#P : ℝ) / 8) ^ 2 ≤ ((#P : ℝ) - (Fintype.card F : ℝ) - 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h8 2
  have hq1_le : (Fintype.card F : ℝ) + 1 ≤ (9 : ℝ) / 8 * (Fintype.card F : ℝ) := by linarith
  have hT_nn : (0 : ℝ) ≤ (collinearTripleCount P : ℝ) := by
    simp
  have hcomb :
      (1 / 6 : ℝ) * ((3 : ℝ) * (#P : ℝ) / 8) ^ 2 * (#P : ℝ) ≤
        ((9 : ℝ) / 8 * (Fintype.card F : ℝ)) * (collinearTripleCount P : ℝ) := by
    calc (1 / 6 : ℝ) * ((3 : ℝ) * (#P : ℝ) / 8) ^ 2 * (#P : ℝ)
        ≤ (1 / 6 : ℝ) * ((#P : ℝ) - (Fintype.card F : ℝ) - 2) ^ 2 * (#P : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (by positivity)) (Nat.cast_nonneg _)
      _ ≤ ((Fintype.card F : ℝ) + 1) * (collinearTripleCount P : ℝ) := hstep2
      _ ≤ ((9 : ℝ) / 8 * (Fintype.card F : ℝ)) * (collinearTripleCount P : ℝ) :=
          mul_le_mul_of_nonneg_right hq1_le hT_nn
  have hpow3 :
      (1 / 6 : ℝ) * ((3 : ℝ) * (#P : ℝ) / 8) ^ 2 * (#P : ℝ) = (3 : ℝ) / 128 * (#P : ℝ) ^ 3 := by
    ring
  rw [hpow3] at hcomb
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Reformulation `\eqref{Acases}` of Corollary 2.4: for `q ≥ 8` and any `A ⊆ F × F`,
`#A ≤ max (2 * q) (4 * q ^ (1 / 3) * T(A) ^ (1 / 3))`. -/
theorem card_le_max_two_mul_or_four_rpow {F : Type*} [Field F] [Fintype F]
    (hq : 8 ≤ Fintype.card F) (A : Finset (F × F)) :
    (#A : ℝ) ≤
      max (2 * (Fintype.card F : ℝ))
        (4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) *
          (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3)) := by
  by_cases hA : #A ≤ 2 * Fintype.card F
  · apply le_max_of_le_left
    exact_mod_cast hA
  · push Not at hA
    apply le_max_of_le_right
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
      have hq8 : (8 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
      linarith
    have hsup := collinearTripleCount_ge_cube_div hq hA.le
    have hcube : (#A : ℝ) ^ (3 : ℕ) ≤ 64 * (Fintype.card F : ℝ) * (collinearTripleCount A : ℝ) := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 64 * (Fintype.card F : ℝ))).mp hsup
      linarith
    have hrpow :
        ((#A : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤
          (64 * (Fintype.card F : ℝ) * (collinearTripleCount A : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hcube (by positivity)
    have hlhs : ((#A : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = (#A : ℝ) := by
      rw [← Real.rpow_natCast (#A : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
    have hrhs :
        (64 * (Fintype.card F : ℝ) * (collinearTripleCount A : ℝ)) ^ ((1 : ℝ) / 3) =
          4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) *
            (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
        Real.mul_rpow (by positivity) hq_pos.le]
      have h64 : (64 : ℝ) ^ ((1 : ℝ) / 3) = 4 := by
        rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 3,
          ← Real.rpow_mul (by positivity), show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
          Real.rpow_one]
      rw [h64]
    linarith [hrpow, hlhs, hrhs]

/-- Average-degree lower bound `\eqref{dbound}`: for `q ≥ 8` and `T(A) ≥ q ^ 2`,
`d(ℋ[A]) ≥ (3 * T(A) ^ (2 / 3)) / (4 * q ^ (1 / 3))`. -/
theorem avgDegree_inducedCollinearHypergraph_ge {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : 8 ≤ Fintype.card F) {A : Finset (F × F)}
    (hT : (Fintype.card F : ℝ) ^ 2 ≤ (collinearTripleCount A : ℝ)) :
    (3 * (collinearTripleCount A : ℝ) ^ ((2 : ℝ) / 3)) /
        (4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3)) ≤
      (inducedCollinearHypergraph A).avgDegree := by
  have hq_ge8 : (8 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hT_pos : (0 : ℝ) < (collinearTripleCount A : ℝ) := by nlinarith
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by
    by_contra hA0
    push Not at hA0
    have hA_empty : A = ∅ :=
      card_eq_zero.mp (Nat.cast_eq_zero.mp (le_antisymm hA0 (Nat.cast_nonneg _)))
    subst hA_empty
    have hT0 : collinearTripleCount (∅ : Finset (F × F)) = 0 := by
      rw [collinearTripleCount_def, card_eq_zero, eq_empty_iff_forall_notMem]
      intro S hS
      have hsub := (mem_collinearTriples_iff.mp hS).1
      have h3 := (mem_collinearTriples_iff.mp hS).2.1
      have hle := card_le_card hsub
      rw [card_empty, h3] at hle
      omega
    rw [hT0, Nat.cast_zero] at hT_pos
    linarith
  have h2q_le :
      2 * (Fintype.card F : ℝ) ≤
        4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) *
          (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3) := by
    have hq23 :
        (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3) ≤
          (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3) := by
      have hr := Real.rpow_le_rpow (by positivity) hT (by positivity : (0 : ℝ) ≤ 1 / 3)
      have hl : ((Fintype.card F : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) =
          (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (Fintype.card F : ℝ) 2, ← Real.rpow_mul hq_pos.le,
          show ((2 : ℕ) : ℝ) * (1 / 3) = 2 / 3 by norm_num]
      linarith [hr, hl]
    calc 2 * (Fintype.card F : ℝ)
        ≤ 4 * (Fintype.card F : ℝ) := by linarith
      _ = 4 * ((Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [← Real.rpow_add hq_pos, show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, Real.rpow_one]
      _ ≤ 4 * ((Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) *
            (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3)) := by
          gcongr
      _ = 4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) *
            (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3) := by
          ring
  have hA_le :
      (#A : ℝ) ≤
        4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) *
          (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3) :=
    (card_le_max_two_mul_or_four_rpow hq A).trans (max_le h2q_le le_rfl)
  rw [avgDegree_inducedCollinearHypergraph]
  have hdiv :
      (3 * (collinearTripleCount A : ℝ)) /
          (4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) *
            (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3)) ≤
        (3 * (collinearTripleCount A : ℝ)) / (#A : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hA_pos hA_le
  refine le_trans ?_ hdiv
  have hT_split :
      (collinearTripleCount A : ℝ) =
        (collinearTripleCount A : ℝ) ^ ((2 : ℝ) / 3) *
          (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hT_pos, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have hT13_ne : (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos hT_pos _).ne'
  conv_rhs => enter [1, 2]; rw [hT_split]
  have hcancel :
      (3 * ((collinearTripleCount A : ℝ) ^ ((2 : ℝ) / 3) *
          (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3))) /
        (4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) *
          (collinearTripleCount A : ℝ) ^ ((1 : ℝ) / 3)) =
      (3 * (collinearTripleCount A : ℝ) ^ ((2 : ℝ) / 3)) /
        (4 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3)) := by
    rw [← mul_assoc]
    exact mul_div_mul_right _ _ hT13_ne
  exact le_of_eq hcancel.symm

end Supersaturation

end Papers.arxiv_2209_03064
