module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bollobas, Imre Leader, Marius Tiba, "A
   strengthening of Freiman's 3k-4 theorem", arXiv:2204.09816, https://arxiv.org/abs/2204.09816.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.IntProgression
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2204_09816.Prerequisites
public import Papers.arxiv_2204_09816.TechnicalStability
public import Papers.arxiv_2204_09816.WeakStability

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Stability Theorem and Three-Translates Conjecture (`arXiv:2204.09816v1`)

This module formalizes the main theorem (Theorem 2, ),
its positive-step and `B ∆ Q` symmetric-difference corollary, Conjecture 13,
and non-vacuity witnesses for Bollobás, Leader, and Tiba, *A Strengthening of Freiman's
`3k - 4` Theorem* (`arXiv:2204.09816v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2204_09816.linear_stability_four_translates`: Theorem 2
  (, `main.tex:128-136`).
- `Papers.arxiv_2204_09816.linear_stability_four_translates_pos_step`: positive-step and
  symmetric-difference strengthening of Theorem 2 showing `d > 0` and `#(B ∆ Q) ≤ c * ε * #A`.
- `Papers.arxiv_2204_09816.three_translates_stability_conjecture`: Conjecture 13
  (, `main.tex:835-846`), recalled from
  `Finset.ThreeTranslatesStabilityConjecture`.
- `Papers.arxiv_2204_09816.linear_stability_four_translates_nonvacuous`: non-progression
  witness for any `ε > 0` jointly inhabiting all hypotheses of Theorem 2.

## Proof note

The informal proof sketch of Theorem 2 (`main.tex:808-819`) describes applying Theorem 9
(`stab_technical`) twice after Theorem 8 (`weak_linear_stability_four_translates`). Because
Theorem 8 gives `δ(ε) = Θ(ε^(1/8))`, two iterations yield `ν₂ = ε + O(δ(ε) * ε)` rather than
`ε + O(ε^2)`. Applying Theorem 9 three times resolves this directly: the first iteration reduces
`β` to `O(ε)` while `α` stays small, the second reduces both `α` and `β` to `O(ε)`, and the third
produces `μ₃ ≤ c * ε` and `ν₃ ≤ ε + c * ε^2`.
-/

public section

open scoped Pointwise Finset symmDiff

namespace Papers.arxiv_2204_09816

/-! ### 1. Arithmetic progression resizing and algebraic stability estimates -/

private lemma adjust_arithProg_card {A P' : Finset ℤ} {d : ℤ} (hP' : P'.IsIntArithProgWith d)
    {μ c ε : ℝ} (hμ : 0 ≤ μ) (hc : 0 < c) (hε : 0 < ε)
    (hP'_card : #P' = Nat.floor ((1 + μ) * #A)) (hAP' : (#(A \ P') : ℝ) ≤ μ * #A) :
    let L := Nat.floor ((1 + ε + c * ε ^ 2) * #A)
    ∃ P : Finset ℤ, P.IsIntArithProgWith d ∧ #P = L ∧ (#(A \ P) : ℝ) ≤ 2 * μ * #A := by
  intro L
  have hd_ne : d ≠ 0 := hP'.ne_zero
  have hA_le_L : #A ≤ L := by
    refine Nat.le_floor ?_
    have hcoeff : (1 : ℝ) ≤ 1 + ε + c * ε ^ 2 := by nlinarith [sq_nonneg ε]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hcoeff
  by_cases hle : #P' ≤ L
  · obtain ⟨P, hP'P, hP_card, hP_prog⟩ := hP'.exists_superset_card_eq hle
    refine ⟨P, hP_prog, hP_card, ?_⟩
    have hsub : A \ P ⊆ A \ P' := Finset.sdiff_subset_sdiff Finset.Subset.rfl hP'P
    have hcard : (#(A \ P) : ℝ) ≤ (#(A \ P') : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have hμA : 0 ≤ μ * (#A : ℝ) := mul_nonneg hμ (Nat.cast_nonneg _)
    linarith
  · have hlt : L ≤ #P' := Nat.le_of_not_ge hle
    obtain ⟨_, a, hP'_eq⟩ := Finset.isIntArithProgWith_iff.mp hP'
    set P : Finset ℤ := Finset.intArithProg a d L
    have hP_prog : P.IsIntArithProgWith d := Finset.isIntArithProgWith_intArithProg hd_ne a L
    have hP_card : #P = L := Finset.card_intArithProg_of_ne_zero hd_ne a L
    have hPP' : P ⊆ P' := hP'_eq ▸ Finset.intArithProg_subset_intArithProg_of_le hlt a d
    have hcover : A \ P ⊆ (A \ P') ∪ (P' \ P) := fun x hx ↦ by
      obtain ⟨hxA, hxP⟩ := Finset.mem_sdiff.mp hx
      by_cases hxP' : x ∈ P'
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxP', hxP⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, hxP'⟩)
    have hnat : #(A \ P) ≤ #(A \ P') + #(P' \ P) :=
      (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have hsdiff_P' : #(P' \ P) + #P = #P' := Finset.card_sdiff_add_card_eq_card hPP'
    have hreal : (#(A \ P) : ℝ) ≤ (#(A \ P') : ℝ) + ((#P' : ℝ) - (#P : ℝ)) := by
      have hsub_eq : (#(P' \ P) : ℝ) = (#P' : ℝ) - (#P : ℝ) := by
        have : (#(P' \ P) : ℝ) + (#P : ℝ) = (#P' : ℝ) := by exact_mod_cast hsdiff_P'
        linarith
      have hle_r : (#(A \ P) : ℝ) ≤ (#(A \ P') : ℝ) + (#(P' \ P) : ℝ) := by exact_mod_cast hnat
      linarith
    have hP'_le : (#P' : ℝ) ≤ (1 + μ) * (#A : ℝ) := by
      rw [hP'_card]
      exact Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg #A))
    have hA_le_P : (#A : ℝ) ≤ (#P : ℝ) := by
      rw [hP_card]
      exact_mod_cast hA_le_L
    refine ⟨P, hP_prog, hP_card, ?_⟩
    calc (#(A \ P) : ℝ)
        ≤ (#(A \ P') : ℝ) + ((#P' : ℝ) - (#P : ℝ)) := hreal
      _ ≤ μ * (#A : ℝ) + ((1 + μ) * (#A : ℝ) - (#A : ℝ)) := by linarith
      _ = 2 * μ * (#A : ℝ) := by ring

private lemma inv_one_sub_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ 1 + 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith

private lemma nu_third_step_bound {μ₂ ν₂ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hμ₂0 : 0 ≤ μ₂) (hν₂0 : 0 ≤ ν₂) (hsum : 4 * μ₂ + ν₂ ≤ (2 : ℝ) ^ 20 * ε)
    (hε_small : ε ≤ (2 : ℝ) ^ (-21 : ℤ)) :
    (ε + ε ^ 2 * (1 - μ₂)⁻¹) * (1 - 4 * μ₂ - ν₂)⁻¹ ≤ ε + (2 : ℝ) ^ 23 * ε ^ 2 := by
  have h4μν_le : 4 * μ₂ + ν₂ ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ 20 * ε ≤ (2 : ℝ) ^ 20 * (2 : ℝ) ^ (-21 : ℤ) :=
      mul_le_mul_of_nonneg_left hε_small (by positivity)
    norm_num at h1
    linarith
  have hμ₂_le : μ₂ ≤ 1 / 2 := by linarith
  have h1μ : (1 - μ₂)⁻¹ ≤ 2 := by
    have hpos : 0 < 1 - μ₂ := by linarith
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  have hnum_le : ε + ε ^ 2 * (1 - μ₂)⁻¹ ≤ ε + 2 * ε ^ 2 := by
    have hmul : ε ^ 2 * (1 - μ₂)⁻¹ ≤ ε ^ 2 * 2 := mul_le_mul_of_nonneg_left h1μ (sq_nonneg ε)
    linarith
  have hden_le : (1 - 4 * μ₂ - ν₂)⁻¹ ≤ 1 + (2 : ℝ) ^ 21 * ε := by
    rw [show 1 - 4 * μ₂ - ν₂ = 1 - (4 * μ₂ + ν₂) by ring]
    have h0 : 0 ≤ 4 * μ₂ + ν₂ := by linarith
    exact (inv_one_sub_le_one_add_two_mul h0 h4μν_le).trans (by
      have h2 : 2 * (4 * μ₂ + ν₂) ≤ (2 : ℝ) ^ 21 * ε := by
        calc 2 * (4 * μ₂ + ν₂) ≤ 2 * ((2 : ℝ) ^ 20 * ε) := by linarith
          _ = (2 : ℝ) ^ 21 * ε := by ring
      linarith)
  have hnum_nn : 0 ≤ ε + ε ^ 2 * (1 - μ₂)⁻¹ := by
    have : 0 < 1 - μ₂ := by linarith
    positivity
  have hden_nn : 0 ≤ 1 + (2 : ℝ) ^ 21 * ε := by positivity
  have hprod : (ε + ε ^ 2 * (1 - μ₂)⁻¹) * (1 - 4 * μ₂ - ν₂)⁻¹ ≤
      (ε + 2 * ε ^ 2) * (1 + (2 : ℝ) ^ 21 * ε) :=
    mul_le_mul hnum_le hden_le (inv_nonneg.mpr (by linarith)) (mul_nonneg (by positivity) hden_nn |>
      fun _ ↦ by positivity)
  have hexp : (ε + 2 * ε ^ 2) * (1 + (2 : ℝ) ^ 21 * ε) =
      ε + (2 + (2 : ℝ) ^ 21 + (2 : ℝ) ^ 22 * ε) * ε ^ 2 := by ring
  have hcoeff : 2 + (2 : ℝ) ^ 21 + (2 : ℝ) ^ 22 * ε ≤ (2 : ℝ) ^ 23 := by linarith
  have hfinal : ε + (2 + (2 : ℝ) ^ 21 + (2 : ℝ) ^ 22 * ε) * ε ^ 2 ≤ ε + (2 : ℝ) ^ 23 * ε ^ 2 := by
    nlinarith [sq_nonneg ε]
  linarith [hprod, hexp, hfinal]

private lemma linear_stability_four_translates_aux :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ ε₀ > (0 : ℝ), ∀ ε < ε₀,
      ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → #A = #B →
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
        (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ (2 + ε) * #A - 1) →
      ∃ P Q : Finset ℤ, ∃ d > (0 : ℤ),
        P.IsIntArithProgWith d ∧ Q.IsIntArithProgWith d ∧
        #P = Nat.floor ((1 + ε + c * ε ^ 2) * #A) ∧
        #Q = Nat.floor ((1 + ε + c * ε ^ 2) * #A) ∧
        B ⊆ Q ∧ (#(symmDiff A P) : ℝ) ≤ c * ε * #A := by
  obtain ⟨α₀, hα₀, β₀, hβ₀, ε₀_tech, hε₀_tech, h_tech⟩ := stab_technical
  set δ : ℝ := min (α₀ / (2 : ℝ) ^ 17) (min (β₀ / 4) ((2 : ℝ) ^ (-20 : ℤ)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ_α : δ ≤ α₀ / (2 : ℝ) ^ 17 := min_le_left _ _
  have hδ_β : δ ≤ β₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_20 : δ ≤ (2 : ℝ) ^ (-20 : ℤ) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε_weak, hε_weak, h_weak⟩ := weak_linear_stability_four_translates δ hδ_pos
  set c : ℝ := (2 : ℝ) ^ 23
  set ε₀ : ℝ := min ε_weak (min ε₀_tech (min δ (min (α₀ / (2 : ℝ) ^ 19) ((2 : ℝ) ^ (-21 : ℤ)))))
  have hε₀_pos : 0 < ε₀ :=
    lt_min hε_weak (lt_min hε₀_tech (lt_min hδ_pos (lt_min (by positivity) (by positivity))))
  refine ⟨c, by norm_num [c], ε₀, hε₀_pos, fun ε hε A B hA hB hAB h4 ↦ ?_⟩
  rcases lt_trichotomy ε 0 with hε_neg | rfl | hε_pos
  · obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, h3⟩ := intro_three_translates_Z hB (le_of_eq hAB.symm)
    have h4_inst := h4 b₁ hb₁ b₂ hb₂ b₃ hb₃ b₃ hb₃
    have heq : ({b₁, b₂, b₃, b₃} : Finset ℤ) = {b₁, b₂, b₃} := by
      ext x; simp [Finset.mem_insert, Finset.mem_singleton]
    rw [heq] at h4_inst
    have hA_pos : 1 ≤ #A := hA.card_pos
    have h3_real : 2 * (#A : ℝ) - 1 ≤ (#(A + ({b₁, b₂, b₃} : Finset ℤ)) : ℝ) := by
      have hcast : ((#A + #B - 1 : ℕ) : ℝ) = 2 * (#A : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, hAB]; ring
      rw [← hcast]
      exact_mod_cast h3
    have hA_r : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA_pos
    nlinarith
  · have h3 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B,
        #(A + ({b₁, b₂, b₃} : Finset ℤ)) ≤ #A + #B - 1 := fun b₁ hb₁ b₂ hb₂ b₃ hb₃ ↦ by
      have heq : ({b₁, b₂, b₃, b₃} : Finset ℤ) = {b₁, b₂, b₃} := by
        ext x; simp [Finset.mem_insert, Finset.mem_singleton]
      have hreal := heq ▸ h4 b₁ hb₁ b₂ hb₂ b₃ hb₃ b₃ hb₃
      have hA_pos : 1 ≤ #A := hA.card_pos
      have hcast : ((#A + #B - 1 : ℕ) : ℝ) = (2 + 0) * (#A : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, hAB]; ring
      rw [← hcast] at hreal
      exact_mod_cast hreal
    obtain ⟨d, hd, hAd, hBd⟩ := equality_four_translates hA hB hAB h3
    refine ⟨A, B, d, hd, hAd, hBd, ?_, ?_, Finset.Subset.rfl, ?_⟩
    · simp [Nat.floor_natCast]
    · simp [hAB, Nat.floor_natCast]
    · simp
  · have hε_weak_lt : ε < ε_weak := lt_of_lt_of_le hε (min_le_left _ _)
    have hε_tech_lt : ε < ε₀_tech :=
      lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_left _ _))
    have hε_δ_lt : ε < δ :=
      lt_of_lt_of_le hε ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hε_α_lt : ε < α₀ / (2 : ℝ) ^ 19 :=
      lt_of_lt_of_le hε ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hε_21_lt : ε < (2 : ℝ) ^ (-21 : ℤ) :=
      lt_of_lt_of_le hε ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hε_half : ε ≤ 1 / 2 := hε_21_lt.le.trans (by norm_num)
    set L : ℕ := Nat.floor ((1 + ε + c * ε ^ 2) * (#A : ℝ))
    have h4_std : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
        (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A := fun b₁ hb₁ b₂ hb₂
        b₃ hb₃ b₄ hb₄ ↦ by
      linarith [h4 b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄]
    have h4_weak : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
        (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε_weak * #A := fun b₁ hb₁
        b₂ hb₂ b₃ hb₃ b₄ hb₄ ↦ by
      have hle := mul_le_mul_of_nonneg_right hε_weak_lt.le (Nat.cast_nonneg #A)
      linarith [h4_std b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄]
    obtain ⟨P₀, Q₀, d₀, hP₀, hQ₀, hP₀_card, hQ₀_card, hAP₀, hBQ₀⟩ :=
      h_weak A B hA hB hAB h4_weak
    have hδ_lt_α₀ : δ < α₀ := hδ_α.trans_lt (by linarith)
    have hδ_lt_β₀ : δ < β₀ := hδ_β.trans_lt (by linarith)
    obtain ⟨P₁, Q₁, hP₁, hQ₁, hP₁_card, hQ₁_card, hAP₁, hBQ₁⟩ :=
      h_tech δ δ ε hδ_pos hδ_lt_α₀ hδ_pos hδ_lt_β₀ hε_pos hε_tech_lt A B hA hB hAB P₀ Q₀ d₀
        hP₀ hQ₀ hP₀_card hQ₀_card hAP₀ hBQ₀ h4_std
    set μ₁ : ℝ := (2 : ℝ) ^ 15 * (ε + δ)
    set ν₁ : ℝ := (ε + ε ^ 2 * (1 - δ)⁻¹) * (1 - 4 * δ - δ)⁻¹
    have hδ_10 : δ ≤ 1 / 10 := hδ_20.trans (by norm_num)
    have hε_10 : ε ≤ 1 / 10 := hε_21_lt.le.trans (by norm_num)
    have hμ₁_pos : 0 < μ₁ := by positivity
    have hμ₁_lt_α₀ : μ₁ < α₀ := by
      have h1 : μ₁ < (2 : ℝ) ^ 16 * δ := by dsimp [μ₁]; linarith
      have h2 : (2 : ℝ) ^ 16 * δ ≤ α₀ / 2 := by
        calc (2 : ℝ) ^ 16 * δ ≤ (2 : ℝ) ^ 16 * (α₀ / (2 : ℝ) ^ 17) :=
              mul_le_mul_of_nonneg_left hδ_α (by positivity)
          _ = α₀ / 2 := by ring
      linarith
    have hμ₁_le_16 : μ₁ ≤ 1 / 16 := by
      norm_num at hδ_20
      dsimp [μ₁]; linarith
    have hν₁_pos : 0 < ν₁ := by
      have h1 : 0 < 1 - δ := by linarith
      have h2 : 0 < 1 - 4 * δ - δ := by linarith
      positivity
    have hν₁_le_4ε : ν₁ ≤ 4 * ε := by
      have h1δ : (1 - δ)⁻¹ ≤ 2 := by
        have hpos : 0 < 1 - δ := by linarith
        rw [inv_le_comm₀ hpos (by norm_num)]; linarith
      have h5δ : (1 - 4 * δ - δ)⁻¹ ≤ 2 := by
        have hpos : 0 < 1 - 4 * δ - δ := by linarith
        rw [inv_le_comm₀ hpos (by norm_num)]; linarith
      have hnum : ε + ε ^ 2 * (1 - δ)⁻¹ ≤ 2 * ε := by
        have : ε ^ 2 * (1 - δ)⁻¹ ≤ ε ^ 2 * 2 := mul_le_mul_of_nonneg_left h1δ (sq_nonneg ε)
        nlinarith
      dsimp [ν₁]
      exact (mul_le_mul hnum h5δ (inv_nonneg.mpr (by linarith)) (by positivity)).trans (by linarith)
    have hν₁_lt_β₀ : ν₁ < β₀ := by linarith
    have hν₁_le_16 : ν₁ ≤ 1 / 16 := by linarith
    obtain ⟨P₂, Q₂, hP₂, hQ₂, hP₂_card, hQ₂_card, hAP₂, hBQ₂⟩ :=
      h_tech μ₁ ν₁ ε hμ₁_pos hμ₁_lt_α₀ hν₁_pos hν₁_lt_β₀ hε_pos hε_tech_lt A B hA hB hAB P₁ Q₁ d₀
        hP₁ hQ₁ hP₁_card hQ₁_card hAP₁ hBQ₁ h4_std
    set μ₂ : ℝ := (2 : ℝ) ^ 15 * (ε + ν₁)
    set ν₂ : ℝ := (ε + ε ^ 2 * (1 - μ₁)⁻¹) * (1 - 4 * μ₁ - ν₁)⁻¹
    have hμ₂_pos : 0 < μ₂ := by positivity
    have hμ₂_le : μ₂ ≤ 5 * (2 : ℝ) ^ 15 * ε := by dsimp [μ₂]; linarith
    have hμ₂_lt_α₀ : μ₂ < α₀ := by
      have h1 : 5 * (2 : ℝ) ^ 15 * ε < (2 : ℝ) ^ 18 * (α₀ / (2 : ℝ) ^ 19) := by nlinarith
      linarith
    have hν₂_pos : 0 < ν₂ := by
      have h1 : 0 < 1 - μ₁ := by linarith
      have h2 : 0 < 1 - 4 * μ₁ - ν₁ := by linarith
      positivity
    have hν₂_le_4ε : ν₂ ≤ 4 * ε := by
      have h1μ : (1 - μ₁)⁻¹ ≤ 2 := by
        have hpos : 0 < 1 - μ₁ := by linarith
        rw [inv_le_comm₀ hpos (by norm_num)]; linarith
      have h5μν : (1 - 4 * μ₁ - ν₁)⁻¹ ≤ 2 := by
        have hpos : 0 < 1 - 4 * μ₁ - ν₁ := by linarith
        rw [inv_le_comm₀ hpos (by norm_num)]; linarith
      have hnum : ε + ε ^ 2 * (1 - μ₁)⁻¹ ≤ 2 * ε := by
        have : ε ^ 2 * (1 - μ₁)⁻¹ ≤ ε ^ 2 * 2 := mul_le_mul_of_nonneg_left h1μ (sq_nonneg ε)
        nlinarith
      dsimp [ν₂]
      exact (mul_le_mul hnum h5μν (inv_nonneg.mpr (by linarith)) (by positivity)).trans
        (by linarith)
    have hν₂_lt_β₀ : ν₂ < β₀ := by linarith
    obtain ⟨P₃, Q₃, hP₃, hQ₃, hP₃_card, hQ₃_card, hAP₃, hBQ₃⟩ :=
      h_tech μ₂ ν₂ ε hμ₂_pos hμ₂_lt_α₀ hν₂_pos hν₂_lt_β₀ hε_pos hε_tech_lt A B hA hB hAB P₂ Q₂ d₀
        hP₂ hQ₂ hP₂_card hQ₂_card hAP₂ hBQ₂ h4_std
    set μ₃ : ℝ := (2 : ℝ) ^ 15 * (ε + ν₂)
    set ν₃ : ℝ := (ε + ε ^ 2 * (1 - μ₂)⁻¹) * (1 - 4 * μ₂ - ν₂)⁻¹
    have hμ₃_pos : 0 < μ₃ := by positivity
    have hμ₃_le : μ₃ ≤ 5 * (2 : ℝ) ^ 15 * ε := by dsimp [μ₃]; linarith
    have hsum_bd : 4 * μ₂ + ν₂ ≤ (2 : ℝ) ^ 20 * ε := by linarith
    have hν₃_le : ν₃ ≤ ε + c * ε ^ 2 :=
      nu_third_step_bound hε_pos hε_half hμ₂_pos.le hν₂_pos.le hsum_bd hε_21_lt.le
    obtain ⟨P, hP_prog, hP_card, hAP_sdiff⟩ :=
      adjust_arithProg_card hP₃ hμ₃_pos.le (show (0 : ℝ) < c by norm_num [c]) hε_pos hP₃_card hAP₃
    have hQ₃_le_L : #Q₃ ≤ L := by
      rw [hQ₃_card]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg #A))
    obtain ⟨Q, hQ₃Q, hQ_card, hQ_prog⟩ := hQ₃.exists_superset_card_eq hQ₃_le_L
    have hsymm : (#(symmDiff A P) : ℝ) ≤ c * ε * (#A : ℝ) := by
      rw [Finset.cast_card_symmDiff_eq A P]
      have hA_nn : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg #A
      have hP_le : (#P : ℝ) ≤ (1 + ε + c * ε ^ 2) * (#A : ℝ) := by
        rw [hP_card]
        have hpos : (0 : ℝ) ≤ (1 + ε + c * ε ^ 2) * (#A : ℝ) :=
          mul_nonneg (add_nonneg (add_nonneg zero_le_one hε_pos.le)
            (mul_nonneg (by norm_num [c]) (sq_nonneg ε))) hA_nn
        exact Nat.floor_le hpos
      have h_ap_r : 2 * (#(A \ P) : ℝ) ≤ 4 * (5 * (2 : ℝ) ^ 15) * ε * (#A : ℝ) := by
        calc 2 * (#(A \ P) : ℝ)
            ≤ 2 * (2 * μ₃ * (#A : ℝ)) := by linarith
          _ = 4 * μ₃ * (#A : ℝ) := by ring
          _ ≤ 4 * (5 * (2 : ℝ) ^ 15 * ε) * (#A : ℝ) := by
              have h4μ : 4 * μ₃ ≤ 4 * (5 * (2 : ℝ) ^ 15 * ε) := by linarith
              exact mul_le_mul_of_nonneg_right h4μ hA_nn
          _ = 4 * (5 * (2 : ℝ) ^ 15) * ε * (#A : ℝ) := by ring
      have hcoeff : 1 + 4 * (5 * (2 : ℝ) ^ 15) + c * ε ≤ c := by
        dsimp [c]; linarith
      have hεA_nn : 0 ≤ ε * (#A : ℝ) := mul_nonneg hε_pos.le hA_nn
      calc (#P : ℝ) - (#A : ℝ) + 2 * (#(A \ P) : ℝ)
          ≤ (1 + ε + c * ε ^ 2) * (#A : ℝ) - (#A : ℝ) +
              4 * (5 * (2 : ℝ) ^ 15) * ε * (#A : ℝ) := by linarith
        _ = (1 + 4 * (5 * (2 : ℝ) ^ 15) + c * ε) * (ε * (#A : ℝ)) := by ring
        _ ≤ c * (ε * (#A : ℝ)) := mul_le_mul_of_nonneg_right hcoeff hεA_nn
        _ = c * ε * (#A : ℝ) := by ring
    rcases lt_or_gt_of_ne hP_prog.ne_zero with hd_neg | hd_pos
    · exact ⟨P, Q, -d₀, neg_pos.mpr hd_neg,
        (Finset.isIntArithProgWith_neg_step_iff d₀ P).mpr hP_prog,
        (Finset.isIntArithProgWith_neg_step_iff d₀ Q).mpr hQ_prog,
        hP_card, hQ_card, hBQ₃.trans hQ₃Q, hsymm⟩
    · exact ⟨P, Q, d₀, hd_pos, hP_prog, hQ_prog, hP_card, hQ_card, hBQ₃.trans hQ₃Q, hsymm⟩

/-! ### 2. Main theorem and conjecture -/

/-- Theorem 2 (, `main.tex:128-136`): quantitative linear
stability for four translates in `ℤ`. There exist constants `c, ε₀ > 0` such that for all
`ε < ε₀`, whenever finite nonempty `A, B ⊆ ℤ` satisfy `#A = #B` and
`#(A + {b₁, b₂, b₃, b₄}) ≤ (2 + ε) * #A - 1` for all `b₁, b₂, b₃, b₄ ∈ B`, there exist
integer arithmetic progressions `P` and `Q` of common difference `d` and cardinality
`⌊(1 + ε + c * ε^2) * #A⌋` such that `B ⊆ Q` and `#(A ∆ P) ≤ c * ε * #A`. -/
theorem linear_stability_four_translates :
    ∃ c > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε < ε₀,
      ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → #A = #B →
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
        (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ (2 + ε) * #A - 1) →
      ∃ P Q : Finset ℤ, ∃ d : ℤ,
        P.IsIntArithProgWith d ∧ Q.IsIntArithProgWith d ∧
        #P = Nat.floor ((1 + ε + c * ε ^ 2) * #A) ∧
        #Q = Nat.floor ((1 + ε + c * ε ^ 2) * #A) ∧
        B ⊆ Q ∧ (#(symmDiff A P) : ℝ) ≤ c * ε * #A := by
  obtain ⟨c, hc2, ε₀, hε₀, hmain⟩ := linear_stability_four_translates_aux
  refine ⟨c, by linarith, ε₀, hε₀, fun ε hε A B hA hB hAB h4 ↦ ?_⟩
  obtain ⟨P, Q, d, _, hP, hQ, hPc, hQc, hBQ, hsymm⟩ := hmain ε hε A B hA hB hAB h4
  exact ⟨P, Q, d, hP, hQ, hPc, hQc, hBQ, hsymm⟩

/-- Positive-step and `B ∆ Q` symmetric-difference strengthening of Theorem 2: the shared common
difference `d` can be chosen
strictly positive (`d > 0`), and `B ⊆ Q` together with `#Q = ⌊(1 + ε + c * ε^2) * #A⌋` also yields
`#(B ∆ Q) ≤ c * ε * #A`. -/
theorem linear_stability_four_translates_pos_step :
    ∃ c > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε < ε₀,
      ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → #A = #B →
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
        (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ (2 + ε) * #A - 1) →
      ∃ P Q : Finset ℤ, ∃ d > (0 : ℤ),
        P.IsIntArithProgWith d ∧ Q.IsIntArithProgWith d ∧
        #P = Nat.floor ((1 + ε + c * ε ^ 2) * #A) ∧
        #Q = Nat.floor ((1 + ε + c * ε ^ 2) * #A) ∧
        B ⊆ Q ∧ (#(symmDiff A P) : ℝ) ≤ c * ε * #A ∧
        (#(symmDiff B Q) : ℝ) ≤ c * ε * #A := by
  obtain ⟨c, hc2, ε₀, hε₀, hmain⟩ := linear_stability_four_translates_aux
  refine ⟨c, by linarith, min ε₀ (1 / 2), lt_min hε₀ (by norm_num),
    fun ε hε A B hA hB hAB h4 ↦ ?_⟩
  have hε_lt : ε < ε₀ := lt_of_lt_of_le hε (min_le_left _ _)
  have hε_half : ε ≤ 1 / 2 := (lt_of_lt_of_le hε (min_le_right _ _)).le
  obtain ⟨P, Q, d, hd, hP, hQ, hPc, hQc, hBQ, hAP⟩ := hmain ε hε_lt A B hA hB hAB h4
  have hA_nn : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg #A
  have hBQ_symm : (#(symmDiff B Q) : ℝ) ≤ c * ε * (#A : ℝ) := by
    rw [Finset.cast_card_symmDiff_eq B Q, Finset.sdiff_eq_empty_iff_subset.mpr hBQ,
      Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
    rcases lt_trichotomy ε 0 with hε_neg | rfl | hε_pos
    · obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, h3⟩ := intro_three_translates_Z hB (le_of_eq hAB.symm)
      have h4_inst := h4 b₁ hb₁ b₂ hb₂ b₃ hb₃ b₃ hb₃
      have heq : ({b₁, b₂, b₃, b₃} : Finset ℤ) = {b₁, b₂, b₃} := by
        ext x; simp [Finset.mem_insert, Finset.mem_singleton]
      rw [heq] at h4_inst
      have h3_real : 2 * (#A : ℝ) - 1 ≤ (#(A + ({b₁, b₂, b₃} : Finset ℤ)) : ℝ) := by
        have hA_pos : 1 ≤ #A := hA.card_pos
        have hcast : ((#A + #B - 1 : ℕ) : ℝ) = 2 * (#A : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, hAB]; ring
        rw [← hcast]; exact_mod_cast h3
      have hA_r : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA.card_pos
      nlinarith
    · simp only [add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        one_mul, Nat.floor_natCast] at hQc ⊢
      rw [hQc, hAB, sub_self, zero_mul]
    · have hQ_le : (#Q : ℝ) ≤ (1 + ε + c * ε ^ 2) * (#A : ℝ) := by
        rw [hQc]
        exact Nat.floor_le (mul_nonneg (by nlinarith [sq_nonneg ε]) hA_nn)
      have hcoeff : ε + c * ε ^ 2 ≤ c * ε := by
        have hsq : ε ^ 2 ≤ (1 / 2 : ℝ) * ε := by nlinarith
        have h1 : c * ε ^ 2 ≤ c * ((1 / 2 : ℝ) * ε) := mul_le_mul_of_nonneg_left hsq (by linarith)
        have h2 : (1 : ℝ) * ε ≤ (1 / 2 : ℝ) * c * ε := by
          have hhalf : (1 : ℝ) ≤ (1 / 2 : ℝ) * c := by linarith
          exact mul_le_mul_of_nonneg_right hhalf hε_pos.le
        linarith
      calc (#Q : ℝ) - (#B : ℝ)
          = (#Q : ℝ) - (#A : ℝ) := by rw [hAB]
        _ ≤ (1 + ε + c * ε ^ 2) * (#A : ℝ) - (#A : ℝ) := by linarith
        _ = (ε + c * ε ^ 2) * (#A : ℝ) := by ring
        _ ≤ (c * ε) * (#A : ℝ) := mul_le_mul_of_nonneg_right hcoeff hA_nn
        _ = c * ε * (#A : ℝ) := by ring
  exact ⟨P, Q, d, hd, hP, hQ, hPc, hQc, hBQ, hAP, hBQ_symm⟩

/-- Conjecture 13 (, `main.tex:835-846`): Bollobás–Leader–Tiba
three-translates stability conjecture, recalled from `Finset.ThreeTranslatesStabilityConjecture`. -/
public abbrev three_translates_stability_conjecture : Prop :=
  Finset.ThreeTranslatesStabilityConjecture

/-! ### 3. Joint non-vacuity witness -/

/-- Non-vacuity witness for Theorem 2: for every
`ε > 0`, there exist nonempty finite subsets `A, B ⊆ ℤ` with `#A = #B` such that `A` is not an
arithmetic progression, yet `#(A + {b₁, b₂, b₃, b₄}) ≤ (2 + ε) * #A - 1` for all
`b₁, b₂, b₃, b₄ ∈ B`. -/
theorem linear_stability_four_translates_nonvacuous {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : Finset ℤ, A.Nonempty ∧ B.Nonempty ∧ #A = #B ∧ ¬ A.IsIntArithProg ∧
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
        (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ (2 + ε) * #A - 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 3 (ε⁻¹))
  have hN3 : 3 ≤ N := by
    have h1 : (3 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast h1.le
  have hεN : 1 ≤ ε * (N : ℝ) := by
    have h1 : ε⁻¹ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    exact (inv_lt_iff_one_lt_mul₀' hε).mp h1 |>.le
  set A : Finset ℤ := (Finset.Ico (0 : ℤ) ((N : ℤ) + 1)).erase 1
  set B : Finset ℤ := Finset.Ico (0 : ℤ) (N : ℤ)
  have h1_mem : (1 : ℤ) ∈ Finset.Ico (0 : ℤ) ((N : ℤ) + 1) :=
    Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hA_card : #A = N := by
    rw [Finset.card_erase_of_mem h1_mem, Int.card_Ico]; omega
  have hB_card : #B = N := by rw [Int.card_Ico]; omega
  have hA_ne : A.Nonempty :=
    ⟨0, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩⟩
  have hB_ne : B.Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hnot_AP : ¬ A.IsIntArithProg := by
    intro hAP
    obtain ⟨d, hd_pos, _, a, ha⟩ := (Finset.isIntArithProg_iff_exists_pos A).mp hAP
    have h0A : (0 : ℤ) ∈ A :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    have h2A : (2 : ℤ) ∈ A :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    have h3A : (3 : ℤ) ∈ A :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    have h1A : (1 : ℤ) ∉ A := Finset.notMem_erase 1 _
    rw [hA_card] at ha
    have ha0 : a = 0 := by
      have ha_mem : a ∈ A := by
        rw [ha]; exact Finset.self_mem_intArithProg (by omega) a d
      have ha_nonneg : 0 ≤ a :=
        (Finset.mem_Ico.mp (Finset.mem_erase.mp ha_mem).2).1
      have h0_mem : (0 : ℤ) ∈ Finset.intArithProg a d N := ha ▸ h0A
      obtain ⟨i0, _, hi0⟩ := Finset.mem_intArithProg_iff.mp h0_mem
      have hi0_nonneg : 0 ≤ (i0 : ℤ) * d := mul_nonneg (Nat.cast_nonneg _) hd_pos.le
      omega
    subst ha0; rw [ha] at h1A h2A h3A
    obtain ⟨i2, _, hi2⟩ := Finset.mem_intArithProg_iff.mp h2A
    obtain ⟨i3, _, hi3⟩ := Finset.mem_intArithProg_iff.mp h3A
    have hi2_pos : 1 ≤ i2 := by
      by_contra hi0
      have hi0' : i2 = 0 := by omega
      subst hi0'
      simp at hi2
    have hd_le2 : d ≤ 2 := by
      have h1 : 1 * d ≤ (i2 : ℤ) * d :=
        mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (i2 : ℤ)) hd_pos.le
      omega
    rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
    · exact h1A (Finset.mem_intArithProg_iff.mpr ⟨1, by omega, by ring⟩)
    · omega
  refine ⟨A, B, hA_ne, hB_ne, hA_card.trans hB_card.symm, hnot_AP,
    fun b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄ ↦ ?_⟩
  have hsub : A + ({b₁, b₂, b₃, b₄} : Finset ℤ) ⊆ Finset.Ico (0 : ℤ) (2 * (N : ℤ)) := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    have haI := Finset.mem_Ico.mp (Finset.mem_erase.mp ha).2
    have hmemB : b ∈ B := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> assumption
    have hbI := Finset.mem_Ico.mp hmemB
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hcard_le : #(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) ≤ 2 * N := by
    have h1 := (Finset.card_le_card hsub).trans_eq (Int.card_Ico (0 : ℤ) (2 * (N : ℤ)))
    omega
  have hreal_le : (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * (#A : ℝ) := by
    rw [hA_card]; exact_mod_cast hcard_le
  rw [hA_card] at hreal_le ⊢
  linarith

end Papers.arxiv_2204_09816
