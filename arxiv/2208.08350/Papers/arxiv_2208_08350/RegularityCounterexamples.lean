module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Zahra Rahimi,
   "On the restricted size Ramsey number for a pair of cycles", arXiv:2208.08350,
   https://arxiv.org/abs/2208.08350, DOI: https://doi.org/10.1016/j.disc.2024.113891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Regularity.TwoColorSzemeredi

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Quantified Counterexample for Unrepaired Fact 4.1(i) ( )

This module constructs an explicit deterministic finite-field incidence block family proving that
Fact 4.1(i) (`main.tex` lines 422–428) fails for every size
threshold `n'` when the conclusion requires `G.IsStronglyUniform ε W₁ W₂` rather than
`G.IsStronglyUniform (2 * ε) W₁ W₂`.

## Main declarations

- `Papers.arxiv_2208_08350.fact_stronglyUniform_unrepaired_counterexample`: exhibits `ε = 1 / 256`
  and `d = 6291459 / 8388736` (`0 < ε < d / 100`) such that for every `n' : ℕ`, there exist a
  finite graph `G` and disjoint subsets `V₁, V₂` with `#V₁, #V₂ ≥ n'`, `G.IsUniform ε V₁ V₂`,
  `(G.edgeDensity V₁ V₂ : ℝ) = d`, and `¬G.IsStronglyUniform ε W₁ W₂` for every `W₁ ⊆ V₁` and
  `W₂ ⊆ V₂` satisfying `#W₁ ≥ (1 - 2 * ε) * #V₁` and `#W₂ ≥ (1 - 2 * ε) * #V₂`.

## Source correspondence

- `main.tex` (`arXiv:2208.08350v1`), Section 4,
  Fact `\ref{f5:i}` (lines 422–428); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_08350

open Finset SimpleGraph

/-! ### 1. Finite-Field Incidence Discrepancy Bound -/

section FieldIncidence

private abbrev incidencePred {K : Type*} [Field K] (I : Finset K) (a b : K × K) : Prop :=
  a.2 + b.2 - a.1 * b.1 ∈ I

private lemma card_incidence_right {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (I : Finset K) (a : K × K) :
    #((univ : Finset (K × K)).filter fun b ↦ incidencePred I a b) =
      Fintype.card K * #I := by
  have hbij : #((univ : Finset K) ×ˢ I) =
      #((univ : Finset (K × K)).filter fun b ↦ incidencePred I a b) := by
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2 - a.2 + a.1 * p.1))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun b hb ↦ ?_)
    · rw [mem_product] at hp
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change a.2 + (p.2 - a.2 + a.1 * p.1) - a.1 * p.1 ∈ I
      have heq : a.2 + (p.2 - a.2 + a.1 * p.1) - a.1 * p.1 = p.2 := by ring
      rw [heq]; exact hp.2
    · have h1 : p₁.1 = p₂.1 := (Prod.mk.inj h).1
      have h2 : p₁.2 - a.2 + a.1 * p₁.1 = p₂.2 - a.2 + a.1 * p₂.1 := (Prod.mk.inj h).2
      rw [h1] at h2
      exact Prod.ext h1 (by linear_combination h2)
    · rw [mem_filter] at hb
      refine ⟨(b.1, a.2 + b.2 - a.1 * b.1), mem_product.mpr ⟨mem_univ _, hb.2⟩, ?_⟩
      exact Prod.ext rfl (by ring)
  rw [← hbij, card_product, card_univ]

private lemma card_incidence_common_ne {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (I : Finset K) {a a' : K × K} (hne : a.1 ≠ a'.1) :
    #((univ : Finset (K × K)).filter fun b ↦ incidencePred I a b ∧ incidencePred I a' b) =
      #I * #I := by
  have hdiff : a.1 - a'.1 ≠ 0 := sub_ne_zero.mpr hne
  let mkB : K × K → K × K := fun uv ↦
    let b₁ := (a.1 - a'.1)⁻¹ * (a.2 - a'.2 - (uv.1 - uv.2))
    (b₁, uv.1 - a.2 + a.1 * b₁)
  have hbij : #(I ×ˢ I) =
      #((univ : Finset (K × K)).filter fun b ↦ incidencePred I a b ∧ incidencePred I a' b) := by
    refine Finset.card_bij (fun uv _ ↦ mkB uv) (fun uv huv ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun b hb ↦ ?_)
    · rw [mem_product] at huv
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · change a.2 + (mkB uv).2 - a.1 * (mkB uv).1 ∈ I
        have heq : a.2 + (uv.1 - a.2 + a.1 * ((a.1 - a'.1)⁻¹ * (a.2 - a'.2 - (uv.1 - uv.2)))) -
            a.1 * ((a.1 - a'.1)⁻¹ * (a.2 - a'.2 - (uv.1 - uv.2))) = uv.1 := by ring
        dsimp only [mkB]; rw [heq]; exact huv.1
      · change a'.2 + (mkB uv).2 - a'.1 * (mkB uv).1 ∈ I
        have heq : a'.2 + (uv.1 - a.2 + a.1 * ((a.1 - a'.1)⁻¹ * (a.2 - a'.2 - (uv.1 - uv.2)))) -
            a'.1 * ((a.1 - a'.1)⁻¹ * (a.2 - a'.2 - (uv.1 - uv.2))) =
            uv.1 + (a'.2 - a.2) + (a.1 - a'.1) *
              ((a.1 - a'.1)⁻¹ * (a.2 - a'.2 - (uv.1 - uv.2))) := by ring
        dsimp only [mkB]
        rw [heq, ← mul_assoc, mul_inv_cancel₀ hdiff, one_mul]
        have heq2 : uv.1 + (a'.2 - a.2) + (a.2 - a'.2 - (uv.1 - uv.2)) = uv.2 := by ring
        rw [heq2]; exact huv.2
    · have h1 : (mkB p₁).1 = (mkB p₂).1 := (Prod.mk.inj h).1
      have h2 : (mkB p₁).2 = (mkB p₂).2 := (Prod.mk.inj h).2
      have hu1 : a.2 + (mkB p₁).2 - a.1 * (mkB p₁).1 = p₁.1 := by dsimp only [mkB]; ring
      have hu2 : a.2 + (mkB p₂).2 - a.1 * (mkB p₂).1 = p₂.1 := by dsimp only [mkB]; ring
      have hv1 : a'.2 + (mkB p₁).2 - a'.1 * (mkB p₁).1 = p₁.2 := by
        have heq : a'.2 + (mkB p₁).2 - a'.1 * (mkB p₁).1 =
            p₁.1 + (a'.2 - a.2) + (a.1 - a'.1) *
              ((a.1 - a'.1)⁻¹ * (a.2 - a'.2 - (p₁.1 - p₁.2))) := by dsimp only [mkB]; ring
        rw [heq, ← mul_assoc, mul_inv_cancel₀ hdiff, one_mul]; ring
      have hv2 : a'.2 + (mkB p₂).2 - a'.1 * (mkB p₂).1 = p₂.2 := by
        have heq : a'.2 + (mkB p₂).2 - a'.1 * (mkB p₂).1 =
            p₂.1 + (a'.2 - a.2) + (a.1 - a'.1) *
              ((a.1 - a'.1)⁻¹ * (a.2 - a'.2 - (p₂.1 - p₂.2))) := by dsimp only [mkB]; ring
        rw [heq, ← mul_assoc, mul_inv_cancel₀ hdiff, one_mul]; ring
      exact Prod.ext (by rw [← hu1, ← hu2, h1, h2]) (by rw [← hv1, ← hv2, h1, h2])
    · rw [mem_filter] at hb
      refine ⟨(a.2 + b.2 - a.1 * b.1, a'.2 + b.2 - a'.1 * b.1),
        mem_product.mpr ⟨hb.2.1, hb.2.2⟩, ?_⟩
      have heq1 : (a.1 - a'.1)⁻¹ *
          (a.2 - a'.2 - ((a.2 + b.2 - a.1 * b.1) - (a'.2 + b.2 - a'.1 * b.1))) = b.1 := by
        have hlin : a.2 - a'.2 - ((a.2 + b.2 - a.1 * b.1) - (a'.2 + b.2 - a'.1 * b.1)) =
            (a.1 - a'.1) * b.1 := by ring
        rw [hlin, inv_mul_cancel_left₀ hdiff]
      dsimp only [mkB]
      refine Prod.ext heq1 ?_
      rw [heq1]; ring
  rw [← hbij, card_product]

private lemma card_incidence_common_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (I : Finset K) (a a' : K × K) :
    #((univ : Finset (K × K)).filter fun b ↦ incidencePred I a b ∧ incidencePred I a' b) ≤
      Fintype.card K * #I := by
  calc #((univ : Finset (K × K)).filter fun b ↦ incidencePred I a b ∧ incidencePred I a' b)
      ≤ #((univ : Finset (K × K)).filter fun b ↦ incidencePred I a b) :=
        card_le_card fun b hb ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2.1⟩
    _ = Fintype.card K * #I := card_incidence_right I a

private lemma incidence_sum_common_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (I : Finset K) (S : Finset (K × K)) :
    (∑ a ∈ S, ∑ a' ∈ S,
      (#((univ : Finset (K × K)).filter fun b ↦ incidencePred I a b ∧ incidencePred I a' b) : ℝ)) ≤
      (#S : ℝ) ^ 2 * (#I : ℝ) ^ 2 + (#S : ℝ) * (Fintype.card K : ℝ) ^ 2 * (#I : ℝ) := by
  let c (a a' : K × K) : ℝ :=
    #((univ : Finset (K × K)).filter fun b ↦ incidencePred I a b ∧ incidencePred I a' b)
  have hrow : ∀ a ∈ S,
      ∑ a' ∈ S, c a a' ≤ (#S : ℝ) * (#I : ℝ) ^ 2 + (Fintype.card K : ℝ) ^ 2 * (#I : ℝ) := by
    intro a ha
    let Seq := S.filter fun a' ↦ a'.1 = a.1
    let Sne := S.filter fun a' ↦ a'.1 ≠ a.1
    have hsp : ∑ a' ∈ S, c a a' = ∑ a' ∈ Seq, c a a' + ∑ a' ∈ Sne, c a a' := by
      have hdisj : Disjoint Seq Sne := Finset.disjoint_left.mpr fun x h1 h2 ↦
        (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hun : Seq ∪ Sne = S := by
        ext x; simp only [Seq, Sne, mem_union, mem_filter]; tauto
      rw [← sum_union hdisj, hun]
    have hSeq_card : #Seq ≤ Fintype.card K := by
      have hsub : Seq ⊆ ({a.1} : Finset K) ×ˢ univ := fun x hx ↦
        mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hx).2, mem_univ _⟩
      simpa [card_product] using card_le_card hsub
    have hSeq_sum : ∑ a' ∈ Seq, c a a' ≤ (Fintype.card K : ℝ) ^ 2 * (#I : ℝ) := by
      calc ∑ a' ∈ Seq, c a a'
          ≤ ∑ _a' ∈ Seq, (Fintype.card K : ℝ) * (#I : ℝ) :=
            sum_le_sum fun a' _ ↦ by
              dsimp only [c]; exact_mod_cast card_incidence_common_le I a a'
        _ = (#Seq : ℝ) * ((Fintype.card K : ℝ) * (#I : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) * (#I : ℝ)) := by
            have hKr : (#Seq : ℝ) ≤ Fintype.card K := by exact_mod_cast hSeq_card
            gcongr
        _ = (Fintype.card K : ℝ) ^ 2 * (#I : ℝ) := by ring
    have hSne_sum : ∑ a' ∈ Sne, c a a' ≤ (#S : ℝ) * (#I : ℝ) ^ 2 := by
      have hSne_eq : ∀ a' ∈ Sne, c a a' = (#I : ℝ) ^ 2 := fun a' ha' ↦ by
        have hne : a.1 ≠ a'.1 := (mem_filter.mp ha').2.symm
        have heq := card_incidence_common_ne I hne
        have heqr : c a a' = ((#I * #I : ℕ) : ℝ) := by
          dsimp only [c]; exact_mod_cast heq
        rw [Nat.cast_mul, ← sq] at heqr; exact heqr
      rw [sum_congr rfl hSne_eq, sum_const, nsmul_eq_mul]
      have hSne_le : (#Sne : ℝ) ≤ #S := by exact_mod_cast card_le_card (filter_subset _ _)
      gcongr
    linarith
  calc ∑ a ∈ S, ∑ a' ∈ S, c a a'
      ≤ ∑ _a ∈ S, ((#S : ℝ) * (#I : ℝ) ^ 2 + (Fintype.card K : ℝ) ^ 2 * (#I : ℝ)) :=
        sum_le_sum hrow
    _ = (#S : ℝ) * ((#S : ℝ) * (#I : ℝ) ^ 2 + (Fintype.card K : ℝ) ^ 2 * (#I : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
    _ = (#S : ℝ) ^ 2 * (#I : ℝ) ^ 2 + (#S : ℝ) * (Fintype.card K : ℝ) ^ 2 * (#I : ℝ) := by ring

private lemma incidence_discrepancy_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (I : Finset K) {r : ℕ} (hq : Fintype.card K = r ^ 2) (S T : Finset (K × K)) :
    |(#((S ×ˢ T).filter fun p ↦ incidencePred I p.1 p.2) : ℝ) -
        (#I : ℝ) / (Fintype.card K : ℝ) * (#S : ℝ) * (#T : ℝ)| ≤ (r : ℝ) ^ 7 := by
  let dS : K × K → ℕ := fun b ↦ #(S.filter fun a ↦ incidencePred I a b)
  have hsum_ST : ∑ b ∈ T, (dS b : ℝ) =
      (#((S ×ˢ T).filter fun p ↦ incidencePred I p.1 p.2) : ℝ) := by
    have hn : ∑ b ∈ T, dS b = #((S ×ˢ T).filter fun p ↦ incidencePred I p.1 p.2) := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [dS, Finset.card_filter]
    exact_mod_cast hn
  have hsum_all : ∑ b : K × K, (dS b : ℝ) = (#S : ℝ) * (Fintype.card K : ℝ) * (#I : ℝ) := by
    have hn : ∑ b : K × K, dS b = #S * (Fintype.card K * #I) := by
      simp_rw [dS, Finset.card_filter]
      rw [Finset.sum_comm]
      calc ∑ a ∈ S, ∑ b : K × K, (if incidencePred I a b then 1 else 0)
          = ∑ a ∈ S, #((univ : Finset (K × K)).filter fun b ↦ incidencePred I a b) :=
            Finset.sum_congr rfl fun a _ ↦ (Finset.card_filter _ _).symm
        _ = ∑ _a ∈ S, Fintype.card K * #I :=
            Finset.sum_congr rfl fun a _ ↦ card_incidence_right I a
        _ = #S * (Fintype.card K * #I) := by simp
    have hnr : (∑ b : K × K, (dS b : ℝ)) = ((#S * (Fintype.card K * #I) : ℕ) : ℝ) := by
      exact_mod_cast hn
    rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc] at hnr; exact hnr
  have hsum_sq : ∑ b : K × K, (dS b : ℝ) ^ 2 ≤
      (#S : ℝ) ^ 2 * (#I : ℝ) ^ 2 + (#S : ℝ) * (Fintype.card K : ℝ) ^ 2 * (#I : ℝ) := by
    have hn : ∑ b : K × K, dS b ^ 2 = ∑ a ∈ S, ∑ a' ∈ S,
        #((univ : Finset (K × K)).filter fun b ↦ incidencePred I a b ∧ incidencePred I a' b) := by
      have hpt : ∀ b : K × K, dS b ^ 2 = ∑ a ∈ S, ∑ a' ∈ S,
          (if incidencePred I a b ∧ incidencePred I a' b then 1 else 0) := fun b ↦ by
        dsimp only [dS]
        rw [sq, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        by_cases h1 : incidencePred I a b <;> by_cases h2 : incidencePred I a' b <;> simp [h1, h2]
      simp_rw [hpt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      exact (Finset.card_filter _ _).symm
    have hnr : ∑ b : K × K, (dS b : ℝ) ^ 2 = ∑ a ∈ S, ∑ a' ∈ S,
        (#((univ : Finset (K × K)).filter fun b ↦
          incidencePred I a b ∧ incidencePred I a' b) : ℝ) := by
      exact_mod_cast hn
    exact hnr ▸ incidence_sum_common_le I S
  let μ : ℝ := (#I : ℝ) / (Fintype.card K : ℝ) * (#S : ℝ)
  let f : K × K → ℝ := fun b ↦ (dS b : ℝ) - μ
  have hq_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hdiff : ∑ b ∈ T, f b = (#((S ×ˢ T).filter fun p ↦ incidencePred I p.1 p.2) : ℝ) -
      (#I : ℝ) / (Fintype.card K : ℝ) * (#S : ℝ) * (#T : ℝ) := by
    simp only [f, sum_sub_distrib, hsum_ST, sum_const, nsmul_eq_mul, μ]; ring
  have hcs : (∑ b ∈ T, f b) ^ 2 ≤ (#T : ℝ) * ∑ b ∈ T, f b ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsub_sum : ∑ b ∈ T, f b ^ 2 ≤ ∑ b : K × K, f b ^ 2 :=
    sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have huniv_card : (∑ _b : K × K, (1 : ℝ)) = (Fintype.card K : ℝ) ^ 2 := by
    rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, mul_one, ← sq]
  have hvar : ∑ b : K × K, f b ^ 2 ≤ (#S : ℝ) * (Fintype.card K : ℝ) ^ 2 * (#I : ℝ) := by
    have hexp : ∑ b : K × K, f b ^ 2 =
        (∑ b : K × K, (dS b : ℝ) ^ 2) - 2 * μ * (∑ b : K × K, (dS b : ℝ)) +
          μ ^ 2 * (Fintype.card K : ℝ) ^ 2 := by
      calc ∑ b : K × K, ((dS b : ℝ) - μ) ^ 2
          = ∑ b : K × K, ((dS b : ℝ) ^ 2 - 2 * μ * (dS b : ℝ) + μ ^ 2 * 1) :=
            Finset.sum_congr rfl fun b _ ↦ by ring
        _ = (∑ b : K × K, (dS b : ℝ) ^ 2) - 2 * μ * (∑ b : K × K, (dS b : ℝ)) +
              μ ^ 2 * (∑ _b : K × K, (1 : ℝ)) := by
            simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
        _ = _ := by rw [huniv_card]
    have hcancel : (#S : ℝ) ^ 2 * (#I : ℝ) ^ 2 + (#S : ℝ) * (Fintype.card K : ℝ) ^ 2 * (#I : ℝ) -
        2 * μ * ((#S : ℝ) * (Fintype.card K : ℝ) * (#I : ℝ)) +
          μ ^ 2 * (Fintype.card K : ℝ) ^ 2 = (#S : ℝ) * (Fintype.card K : ℝ) ^ 2 * (#I : ℝ) := by
      dsimp only [μ]; field_simp [hq_pos.ne']; ring
    rw [hexp, hsum_all]
    linarith
  have hT_le : (#T : ℝ) ≤ (Fintype.card K : ℝ) ^ 2 := by
    have : #T ≤ Fintype.card (K × K) := card_le_univ T
    rw [Fintype.card_prod, ← sq] at this; exact_mod_cast this
  have hS_le : (#S : ℝ) ≤ (Fintype.card K : ℝ) ^ 2 := by
    have : #S ≤ Fintype.card (K × K) := card_le_univ S
    rw [Fintype.card_prod, ← sq] at this; exact_mod_cast this
  have hI_le : (#I : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast card_le_univ I
  have hq_r : (Fintype.card K : ℝ) = (r : ℝ) ^ 2 := by exact_mod_cast hq
  have hsq_le : (∑ b ∈ T, f b) ^ 2 ≤ ((r : ℝ) ^ 7) ^ 2 := by
    have h1 : (∑ b ∈ T, f b) ^ 2 ≤ (#T : ℝ) * ((#S : ℝ) * (Fintype.card K : ℝ) ^ 2 * (#I : ℝ)) :=
      hcs.trans (mul_le_mul_of_nonneg_left (hsub_sum.trans hvar) (Nat.cast_nonneg _))
    have h2 : (#T : ℝ) * ((#S : ℝ) * (Fintype.card K : ℝ) ^ 2 * (#I : ℝ)) ≤
        (Fintype.card K : ℝ) ^ 2 * ((Fintype.card K : ℝ) ^ 2 * (Fintype.card K : ℝ) ^ 2 *
          (Fintype.card K : ℝ)) := by gcongr
    have h3 : (Fintype.card K : ℝ) ^ 2 * ((Fintype.card K : ℝ) ^ 2 * (Fintype.card K : ℝ) ^ 2 *
        (Fintype.card K : ℝ)) = ((r : ℝ) ^ 7) ^ 2 := by rw [hq_r]; ring
    exact h1.trans (h2.trans_eq h3)
  rw [← hdiff]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))

end FieldIncidence

/-! ### 2. Block Graph Construction and Density Decomposition -/

section CounterexampleBlocks

private abbrev IndX₁ := Fin 16 × Fin 16 × Fin 32
private abbrev IndX₂ := Fin 7 × IndX₁
private abbrev IndL := Unit ⊕ (IndX₁ ⊕ IndX₂)
private abbrev IndR := Unit ⊕ Fin 31
private abbrev CV (K : Type) := (IndL × (K × K)) ⊕ (IndR × (K × K))

private lemma card_indX₁ : Fintype.card IndX₁ = 8192 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma card_indX₂ : Fintype.card IndX₂ = 57344 := by
  rw [Fintype.card_prod, Fintype.card_fin, card_indX₁]

private lemma card_indL : Fintype.card IndL = 65537 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, card_indX₁, card_indX₂]

private lemma card_indR : Fintype.card IndR = 32 := by
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]

private def blockNum : IndL → IndR → ℕ
  | .inl _, .inl _ => 25165824
  | .inl _, .inr _ => 0
  | .inr (.inl _), .inl _ => 25034539
  | .inr (.inl _), .inr _ => 25170059
  | .inr (.inr _), .inl _ => 25184579
  | .inr (.inr _), .inr _ => 25165219

private lemma blockNum_le (i : IndL) (j : IndR) : blockNum i j ≤ 2 ^ 25 := by
  rcases i with _ | i | i <;> rcases j with _ | j <;> norm_num [blockNum]

private lemma sum_blockNum_row0 : ∑ j : IndR, blockNum (.inl ()) j = 25165824 := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  change blockNum (.inl ()) (.inl ()) + ∑ _j : Fin 31, 0 = 25165824
  rw [Finset.sum_const_zero, add_zero]
  rfl

private lemma sum_blockNum_row1 (i : IndX₁) :
    ∑ j : IndR, blockNum (.inr (.inl i)) j = 32 * 25165824 := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  have h1 : blockNum (.inr (.inl i)) (.inl default) = 25034539 := rfl
  have h2 : (fun j : Fin 31 ↦ blockNum (.inr (.inl i)) (.inr j)) = fun _ ↦ 25170059 := rfl
  rw [h1, h2, sum_const, Finset.card_fin, smul_eq_mul]

private lemma sum_blockNum_row2 (i : IndX₂) :
    ∑ j : IndR, blockNum (.inr (.inr i)) j = 32 * 25165824 := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  have h1 : blockNum (.inr (.inr i)) (.inl default) = 25184579 := rfl
  have h2 : (fun j : Fin 31 ↦ blockNum (.inr (.inr i)) (.inr j)) = fun _ ↦ 25165219 := rfl
  rw [h1, h2, sum_const, Finset.card_fin, smul_eq_mul]

private lemma sum_blockNum_X₁ :
    ∑ i : IndX₁, ∑ j : IndR, blockNum (.inr (.inl i)) j = 8192 * (32 * 25165824) := by
  rw [Finset.sum_const_nat (fun i _ ↦ sum_blockNum_row1 i), card_univ, card_indX₁]

private lemma sum_blockNum_X₂ :
    ∑ i : IndX₂, ∑ j : IndR, blockNum (.inr (.inr i)) j = 57344 * (32 * 25165824) := by
  rw [Finset.sum_const_nat (fun i _ ↦ sum_blockNum_row2 i), card_univ, card_indX₂]

private lemma sum_indL_piecewise (f : IndL → ℕ) (a b c : ℕ)
    (ha : f (.inl ()) = a) (hb : ∀ i : IndX₁, f (.inr (.inl i)) = b)
    (hc : ∀ i : IndX₂, f (.inr (.inr i)) = c) :
    ∑ i : IndL, f i = a + (8192 * b + 57344 * c) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, ha, Fintype.sum_sum_type]
  rw [Finset.sum_const_nat (fun i _ ↦ hb i), card_univ, card_indX₁]
  rw [Finset.sum_const_nat (fun i _ ↦ hc i), card_univ, card_indX₂]

private lemma sum_blockNum_univ :
    ∑ i : IndL, ∑ j : IndR, blockNum i j = 2097153 * 25165824 := by
  rw [sum_indL_piecewise (fun i ↦ ∑ j : IndR, blockNum i j)
    25165824 (32 * 25165824) (32 * 25165824)
    sum_blockNum_row0 sum_blockNum_row1 sum_blockNum_row2]

private def counterexampleGraph {K : Type} [Field K] (I : IndL → IndR → Finset K) :
    SimpleGraph (CV K) where
  Adj u v := match u, v with
    | .inl ⟨i, a⟩, .inr ⟨j, b⟩ => incidencePred (I i j) a b
    | .inr ⟨j, b⟩, .inl ⟨i, a⟩ => incidencePred (I i j) a b
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp_all⟩

private def leftPart (K : Type) [Fintype K] : Finset (CV K) :=
  univ.map ⟨Sum.inl, Sum.inl_injective⟩

private def rightPart (K : Type) [Fintype K] : Finset (CV K) :=
  univ.map ⟨Sum.inr, Sum.inr_injective⟩

private def isX₁Vert (K : Type) : CV K → Bool
  | .inl (.inr (.inl _), _) => true
  | _ => false

private def isY₁Vert (K : Type) : CV K → Bool
  | .inr (.inl _, _) => true
  | _ => false

private lemma leftPart_card (K : Type) [Fintype K] {r : ℕ} (hK : Fintype.card K = r ^ 2) :
    #(leftPart K) = 65537 * r ^ 4 := by
  rw [leftPart, card_map, card_univ, Fintype.card_prod, card_indL, Fintype.card_prod, hK]
  ring

private lemma rightPart_card (K : Type) [Fintype K] {r : ℕ} (hK : Fintype.card K = r ^ 2) :
    #(rightPart K) = 32 * r ^ 4 := by
  rw [rightPart, card_map, card_univ, Fintype.card_prod, card_indR, Fintype.card_prod, hK]
  ring

private lemma leftPart_disjoint_rightPart (K : Type) [Fintype K] :
    Disjoint (leftPart K) (rightPart K) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := mem_map.mp h1
    obtain ⟨_, _, h⟩ := mem_map.mp h2
    cases h

private noncomputable def sliceL {K : Type} [Fintype K] [DecidableEq (CV K)]
    (S : Finset (CV K)) (i : IndL) : Finset (K × K) :=
  univ.filter fun a ↦ Sum.inl (i, a) ∈ S

private noncomputable def sliceR {K : Type} [Fintype K] [DecidableEq (CV K)]
    (T : Finset (CV K)) (j : IndR) : Finset (K × K) :=
  univ.filter fun b ↦ Sum.inr (j, b) ∈ T

private lemma mem_sliceL_iff {K : Type} [Fintype K] [DecidableEq (CV K)]
    {S : Finset (CV K)} {i : IndL} {a : K × K} :
    a ∈ sliceL S i ↔ Sum.inl (i, a) ∈ S := by
  simp [sliceL]

private lemma mem_sliceR_iff {K : Type} [Fintype K] [DecidableEq (CV K)]
    {T : Finset (CV K)} {j : IndR} {b : K × K} :
    b ∈ sliceR T j ↔ Sum.inr (j, b) ∈ T := by
  simp [sliceR]

private lemma card_eq_sum_sliceL {K : Type} [Fintype K] [DecidableEq (CV K)]
    {S : Finset (CV K)} (hS : S ⊆ leftPart K) :
    #S = ∑ i : IndL, #(sliceL S i) := by
  let fL : IndL → K × K ↪ CV K :=
    fun i ↦ ⟨fun a ↦ Sum.inl (i, a), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2⟩
  have hS_eq : S = univ.biUnion fun i ↦ (sliceL S i).map (fL i) := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_map, mem_sliceL_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨⟨i, a⟩, _, rfl⟩ := mem_map.mp (hS hx)
      exact ⟨i, a, hx, rfl⟩
    · rintro ⟨i, a, ha, rfl⟩; exact ha
  conv_lhs => rw [hS_eq]
  rw [card_biUnion]
  · exact sum_congr rfl fun i _ ↦ card_map _
  · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    rintro x h1 h2; obtain ⟨_, _, rfl⟩ := mem_map.mp h1; obtain ⟨_, _, h⟩ := mem_map.mp h2
    exact hij (Prod.mk.inj (Sum.inl.inj h)).1.symm

private lemma card_eq_sum_sliceR {K : Type} [Fintype K] [DecidableEq (CV K)]
    {T : Finset (CV K)} (hT : T ⊆ rightPart K) :
    #T = ∑ j : IndR, #(sliceR T j) := by
  let fR : IndR → K × K ↪ CV K :=
    fun j ↦ ⟨fun b ↦ Sum.inr (j, b), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  have hT_eq : T = univ.biUnion fun j ↦ (sliceR T j).map (fR j) := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_map, mem_sliceR_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨⟨j, b⟩, _, rfl⟩ := mem_map.mp (hT hx)
      exact ⟨j, b, hx, rfl⟩
    · rintro ⟨j, b, hb, rfl⟩; exact hb
  conv_lhs => rw [hT_eq]
  rw [card_biUnion]
  · exact sum_congr rfl fun j _ ↦ card_map _
  · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    rintro x h1 h2; obtain ⟨_, _, rfl⟩ := mem_map.mp h1; obtain ⟨_, _, h⟩ := mem_map.mp h2
    exact hij (Prod.mk.inj (Sum.inr.inj h)).1.symm

private lemma card_interedges_counterexample {K : Type} [Field K] [Fintype K]
    [DecidableEq K] [DecidableEq (CV K)]
    (I : IndL → IndR → Finset K) [DecidableRel (counterexampleGraph I).Adj]
    {S T : Finset (CV K)} (hS : S ⊆ leftPart K) (hT : T ⊆ rightPart K) :
    #((counterexampleGraph I).interedges S T) = ∑ i : IndL, ∑ j : IndR,
      #((sliceL S i ×ˢ sliceR T j).filter fun p ↦ incidencePred (I i j) p.1 p.2) := by
  let fL : IndL → K × K ↪ CV K :=
    fun i ↦ ⟨fun a ↦ Sum.inl (i, a), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2⟩
  let fR : IndR → K × K ↪ CV K :=
    fun j ↦ ⟨fun b ↦ Sum.inr (j, b), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  have hS_eq : S = univ.biUnion fun i ↦ (sliceL S i).map (fL i) := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, mem_map, mem_sliceL_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨⟨i, a⟩, _, rfl⟩ := mem_map.mp (hS hx)
      exact ⟨i, a, hx, rfl⟩
    · rintro ⟨i, a, ha, rfl⟩; exact ha
  have hT_eq : T = univ.biUnion fun j ↦ (sliceR T j).map (fR j) := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, mem_map, mem_sliceR_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨⟨j, b⟩, _, rfl⟩ := mem_map.mp (hT hx)
      exact ⟨j, b, hx, rfl⟩
    · rintro ⟨j, b, hb, rfl⟩; exact hb
  have hbu := (counterexampleGraph I).interedges_biUnion univ univ
    (fun i ↦ (sliceL S i).map (fL i)) (fun j ↦ (sliceR T j).map (fR j))
  rw [← hS_eq, ← hT_eq] at hbu
  rw [hbu, card_biUnion]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    symm
    refine Finset.card_bij (fun p _ ↦ (Sum.inl (i, p.1), Sum.inr (j, p.2)))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun e he ↦ ?_)
    · rw [mem_filter, mem_product] at hp
      rw [SimpleGraph.mem_interedges_iff]
      exact ⟨mem_map_of_mem (fL i) hp.1.1, mem_map_of_mem (fR j) hp.1.2, hp.2⟩
    · exact Prod.ext (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj h).1)).2
        (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).2)).2
    · rw [SimpleGraph.mem_interedges_iff] at he
      obtain ⟨a, ha, ha_eq⟩ := mem_map.mp he.1
      obtain ⟨b, hb, hb_eq⟩ := mem_map.mp he.2.1
      have ha' : Sum.inl (i, a) = e.1 := ha_eq
      have hb' : Sum.inr (j, b) = e.2 := hb_eq
      have hadj : (counterexampleGraph I).Adj (Sum.inl (i, a)) (Sum.inr (j, b)) := by
        rw [ha', hb']; exact he.2.2
      exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hadj⟩, Prod.ext ha' hb'⟩
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hx hy
    rw [SimpleGraph.mem_interedges_iff] at hx hy
    obtain ⟨_, _, hx1⟩ := mem_map.mp hx.1; obtain ⟨_, _, hx2⟩ := mem_map.mp hx.2.1
    obtain ⟨_, _, hy1⟩ := mem_map.mp hy.1; obtain ⟨_, _, hy2⟩ := mem_map.mp hy.2.1
    have hi : i₁ = i₂ := (Prod.mk.inj (Sum.inl.inj (hx1.trans hy1.symm))).1
    have hj : j₁ = j₂ := (Prod.mk.inj (Sum.inr.inj (hx2.trans hy2.symm))).1
    exact hne (Prod.ext hi hj)

private noncomputable def sBOf {K : Type} [Fintype K] [DecidableEq (CV K)]
    (S : Finset (CV K)) : ℝ :=
  (#(sliceL S (.inl ())) : ℝ)

private noncomputable def s₁Of {K : Type} [Fintype K] [DecidableEq (CV K)]
    (S : Finset (CV K)) : ℝ :=
  ∑ i : IndX₁, (#(sliceL S (.inr (.inl i))) : ℝ)

private noncomputable def s₂Of {K : Type} [Fintype K] [DecidableEq (CV K)]
    (S : Finset (CV K)) : ℝ :=
  ∑ i : IndX₂, (#(sliceL S (.inr (.inr i))) : ℝ)

private noncomputable def t₁Of {K : Type} [Fintype K] [DecidableEq (CV K)]
    (T : Finset (CV K)) : ℝ :=
  (#(sliceR T (.inl ())) : ℝ)

private noncomputable def t₂Of {K : Type} [Fintype K] [DecidableEq (CV K)]
    (T : Finset (CV K)) : ℝ :=
  ∑ j : Fin 31, (#(sliceR T (.inr j)) : ℝ)

private noncomputable def modelWeight {K : Type} [Fintype K] [DecidableEq (CV K)]
    (S T : Finset (CV K)) : ℝ :=
  (25165824 / 2 ^ 25 : ℝ) * sBOf S * t₁Of T +
  (25034539 / 2 ^ 25 : ℝ) * s₁Of S * t₁Of T +
  (25170059 / 2 ^ 25 : ℝ) * s₁Of S * t₂Of T +
  (25184579 / 2 ^ 25 : ℝ) * s₂Of S * t₁Of T +
  (25165219 / 2 ^ 25 : ℝ) * s₂Of S * t₂Of T

private lemma card_eq_sB_add_s₁_add_s₂ {K : Type} [Fintype K] [DecidableEq (CV K)]
    {S : Finset (CV K)} (hS : S ⊆ leftPart K) :
    (#S : ℝ) = sBOf S + s₁Of S + s₂Of S := by
  have hc : (#S : ℝ) = ∑ i : IndL, (#(sliceL S i) : ℝ) := by
    exact_mod_cast card_eq_sum_sliceL hS
  rw [hc, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  have hdef : (default : Unit) = () := rfl
  rw [hdef]
  dsimp only [sBOf, s₁Of, s₂Of]
  ring

private lemma card_eq_t₁_add_t₂ {K : Type} [Fintype K] [DecidableEq (CV K)]
    {T : Finset (CV K)} (hT : T ⊆ rightPart K) :
    (#T : ℝ) = t₁Of T + t₂Of T := by
  have hc : (#T : ℝ) = ∑ j : IndR, (#(sliceR T j) : ℝ) := by
    exact_mod_cast card_eq_sum_sliceR hT
  rw [hc, Fintype.sum_sum_type, Fintype.sum_unique]
  have hdef : (default : Unit) = () := rfl
  rw [hdef]
  rfl

private lemma sB_s₁_s₂_nonneg {K : Type} [Fintype K] [DecidableEq (CV K)] (S T : Finset (CV K)) :
    0 ≤ sBOf S ∧ 0 ≤ s₁Of S ∧ 0 ≤ s₂Of S ∧ 0 ≤ t₁Of T ∧ 0 ≤ t₂Of T :=
  ⟨Nat.cast_nonneg _, sum_nonneg fun _ _ ↦ Nat.cast_nonneg _,
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _, Nat.cast_nonneg _,
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _⟩

private lemma sliceL_card_le {K : Type} [Fintype K] [DecidableEq (CV K)]
    {r : ℕ} (hK : Fintype.card K = r ^ 2) (S : Finset (CV K)) (i : IndL) :
    (#(sliceL S i) : ℝ) ≤ (r : ℝ) ^ 4 := by
  have hc : #(sliceL S i) ≤ Fintype.card (K × K) := card_le_univ _
  rw [Fintype.card_prod, hK] at hc
  have hcr : (#(sliceL S i) : ℝ) ≤ ((r ^ 2 * r ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at hcr; linarith

private lemma sliceR_card_le {K : Type} [Fintype K] [DecidableEq (CV K)]
    {r : ℕ} (hK : Fintype.card K = r ^ 2) (T : Finset (CV K)) (j : IndR) :
    (#(sliceR T j) : ℝ) ≤ (r : ℝ) ^ 4 := by
  have hc : #(sliceR T j) ≤ Fintype.card (K × K) := card_le_univ _
  rw [Fintype.card_prod, hK] at hc
  have hcr : (#(sliceR T j) : ℝ) ≤ ((r ^ 2 * r ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at hcr; linarith

end CounterexampleBlocks

/-! ### 3. Discrepancy, Uniformity, and Non-Strong-Uniformity -/

section CounterexampleProof

private lemma edgeDensity_leftPart_rightPart {K : Type} [Field K] [Fintype K]
    (I : IndL → IndR → Finset K) [DecidableRel (counterexampleGraph I).Adj]
    {k r : ℕ} (hk : 43 ≤ k) (hr_eq : r = 2 ^ k) (hK_card : Fintype.card K = 2 ^ (2 * k))
    (hK_sq : Fintype.card K = r ^ 2)
    (hI_card : ∀ i j, #(I i j) = blockNum i j * 2 ^ (2 * k - 25)) :
    ((counterexampleGraph I).edgeDensity (leftPart K) (rightPart K) : ℝ) = 6291459 / 8388736 := by
  let _ : DecidableEq K := Classical.decEq K
  let _ : DecidableEq (CV K) := Classical.decEq (CV K)
  have hpow25 : 2 ^ 25 * 2 ^ (2 * k - 25) = 2 ^ (2 * k) := by
    rw [← pow_add]; congr 1; omega
  have hL_slice : ∀ i : IndL, sliceL (leftPart K) i = univ := fun i ↦ by
    ext a; simp only [mem_sliceL_iff, leftPart, mem_map]
    exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨(i, a), mem_univ _, rfl⟩⟩
  have hR_slice : ∀ j : IndR, sliceR (rightPart K) j = univ := fun j ↦ by
    ext b; simp only [mem_sliceR_iff, rightPart, mem_map]
    exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨(j, b), mem_univ _, rfl⟩⟩
  have he_card : #((counterexampleGraph I).interedges (leftPart K) (rightPart K)) =
      r ^ 4 * Fintype.card K * (2097153 * 25165824 * 2 ^ (2 * k - 25)) := by
    rw [card_interedges_counterexample I Subset.rfl Subset.rfl]
    have hterm : ∀ i j, #((sliceL (leftPart K) i ×ˢ sliceR (rightPart K) j).filter
        fun p ↦ incidencePred (I i j) p.1 p.2) = r ^ 4 * (Fintype.card K * #(I i j)) := by
      intro i j
      rw [hL_slice i, hR_slice j, univ_product_univ]
      have hsum_f : #((univ : Finset ((K × K) × (K × K))).filter
          fun p ↦ incidencePred (I i j) p.1 p.2) =
          ∑ a : K × K, #((univ : Finset (K × K)).filter fun b ↦ incidencePred (I i j) a b) := by
        rw [Finset.card_filter, ← univ_product_univ, Finset.sum_product]
        exact Finset.sum_congr rfl fun a _ ↦ (Finset.card_filter _ _).symm
      rw [hsum_f]
      simp_rw [card_incidence_right]
      rw [sum_const, card_univ, Fintype.card_prod, hK_sq, smul_eq_mul]
      ring
    simp_rw [hterm, hI_card]
    calc ∑ i : IndL, ∑ j : IndR,
          r ^ 4 * (Fintype.card K * (blockNum i j * 2 ^ (2 * k - 25)))
        = ∑ i : IndL, ∑ j : IndR,
            (r ^ 4 * Fintype.card K * 2 ^ (2 * k - 25)) * blockNum i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (r ^ 4 * Fintype.card K * 2 ^ (2 * k - 25)) *
            ∑ i : IndL, ∑ j : IndR, blockNum i j := by
          simp_rw [← Finset.mul_sum]
      _ = r ^ 4 * Fintype.card K * (2097153 * 25165824 * 2 ^ (2 * k - 25)) := by
          rw [sum_blockNum_univ]; ring
  rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, he_card, leftPart_card K hK_sq, rightPart_card K hK_sq, hK_sq]
  push_cast
  have hr_ne : (r : ℝ) ≠ 0 := by rw [hr_eq]; positivity
  have hpow2 : (2 : ℝ) ^ (2 * k - 25) = (r : ℝ) ^ 2 / 2 ^ 25 := by
    have h2k : (2 : ℝ) ^ 25 * (2 : ℝ) ^ (2 * k - 25) = (2 : ℝ) ^ (2 * k) := by
      exact_mod_cast hpow25
    have hr2 : (2 : ℝ) ^ (2 * k) = (r : ℝ) ^ 2 := by exact_mod_cast hK_card.symm.trans hK_sq
    rw [hr2] at h2k
    field_simp; linarith
  rw [hpow2]
  field_simp [hr_ne]
  norm_num

private lemma interedges_discrepancy_counterexample {K : Type} [Field K] [Fintype K]
    [DecidableEq (CV K)]
    (I : IndL → IndR → Finset K) [DecidableRel (counterexampleGraph I).Adj]
    {k r : ℕ} (hk : 43 ≤ k) (hK_card : Fintype.card K = 2 ^ (2 * k))
    (hK_sq : Fintype.card K = r ^ 2)
    (hI_card : ∀ i j, #(I i j) = blockNum i j * 2 ^ (2 * k - 25))
    {S T : Finset (CV K)} (hS : S ⊆ leftPart K) (hT : T ⊆ rightPart K) :
    |(#((counterexampleGraph I).interedges S T) : ℝ) - modelWeight S T| ≤
      65537 * 32 * (r : ℝ) ^ 7 := by
  let _ : DecidableEq K := Classical.decEq K
  have hpow25 : 2 ^ 25 * 2 ^ (2 * k - 25) = 2 ^ (2 * k) := by
    rw [← pow_add]; congr 1; omega
  have hI_ratio : ∀ i j, (#(I i j) : ℝ) / (Fintype.card K : ℝ) = (blockNum i j : ℝ) / 2 ^ 25 := by
    intro i j
    rw [hI_card i j, hK_card, ← hpow25]
    push_cast
    have hpow_ne : (2 : ℝ) ^ (2 * k - 25) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hpow_ne]; ring
  have hcard_int : (#((counterexampleGraph I).interedges S T) : ℝ) = ∑ i : IndL, ∑ j : IndR,
      (#((sliceL S i ×ˢ sliceR T j).filter fun p ↦ incidencePred (I i j) p.1 p.2) : ℝ) := by
    exact_mod_cast card_interedges_counterexample I hS hT
  have hsum_p : ∑ i : IndL, ∑ j : IndR,
      (#(I i j) : ℝ) / (Fintype.card K : ℝ) * (#(sliceL S i) : ℝ) * (#(sliceR T j) : ℝ) =
      modelWeight S T := by
    simp_rw [hI_ratio]
    have hsplit_j : ∀ i : IndL, ∑ j : IndR,
        (blockNum i j : ℝ) / 2 ^ 25 * (#(sliceL S i) : ℝ) * (#(sliceR T j) : ℝ) =
        (#(sliceL S i) : ℝ) * ((blockNum i (.inl ()) : ℝ) / 2 ^ 25 * t₁Of T +
          ∑ j : Fin 31, (blockNum i (.inr j) : ℝ) / 2 ^ 25 * (#(sliceR T (.inr j)) : ℝ)) := by
      intro i
      rw [Fintype.sum_sum_type, Fintype.sum_unique, mul_add]
      congr 1
      · dsimp only [t₁Of]; ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsplit_j, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [blockNum, Nat.cast_zero, zero_div, zero_mul, sum_const_zero, add_zero,
      Nat.cast_ofNat]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    dsimp only [modelWeight, sBOf, s₁Of, s₂Of, t₂Of]
    ring
  rw [hcard_int, ← hsum_p, ← sum_sub_distrib]
  calc |∑ i : IndL, (∑ j : IndR,
          (#((sliceL S i ×ˢ sliceR T j).filter fun p ↦ incidencePred (I i j) p.1 p.2) : ℝ) -
          ∑ j : IndR, (#(I i j) : ℝ) / (Fintype.card K : ℝ) *
            (#(sliceL S i) : ℝ) * (#(sliceR T j) : ℝ))|
      ≤ ∑ i : IndL, |∑ j : IndR,
          ((#((sliceL S i ×ˢ sliceR T j).filter fun p ↦
              incidencePred (I i j) p.1 p.2) : ℝ) -
            (#(I i j) : ℝ) / (Fintype.card K : ℝ) *
              (#(sliceL S i) : ℝ) * (#(sliceR T j) : ℝ))| := by
        simp_rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : IndL, ∑ j : IndR,
          |(#((sliceL S i ×ˢ sliceR T j).filter fun p ↦ incidencePred (I i j) p.1 p.2) : ℝ) -
            (#(I i j) : ℝ) / (Fintype.card K : ℝ) *
              (#(sliceL S i) : ℝ) * (#(sliceR T j) : ℝ)| :=
        sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : IndL, ∑ _j : IndR, (r : ℝ) ^ 7 :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
          incidence_discrepancy_le (I i j) hK_sq (sliceL S i) (sliceR T j)
    _ = 65537 * 32 * (r : ℝ) ^ 7 := by
        simp only [sum_const, card_univ, card_indL, card_indR, nsmul_eq_mul]; ring

private lemma edgeDensity_approx_counterexample {K : Type} [Field K] [Fintype K]
    [DecidableEq (CV K)]
    (I : IndL → IndR → Finset K) [DecidableRel (counterexampleGraph I).Adj]
    {k r : ℕ} (hk : 43 ≤ k) (hr_eq : r = 2 ^ k) (hK_card : Fintype.card K = 2 ^ (2 * k))
    (hK_sq : Fintype.card K = r ^ 2)
    (hI_card : ∀ i j, #(I i j) = blockNum i j * 2 ^ (2 * k - 25))
    {S T : Finset (CV K)} (hS : S ⊆ leftPart K) (hT : T ⊆ rightPart K)
    (hSc : (#(leftPart K) : ℝ) * (1 / 256 : ℝ) ≤ #S)
    (hTc : (#(rightPart K) : ℝ) * (1 / 256 : ℝ) ≤ #T) :
    |((counterexampleGraph I).edgeDensity S T : ℝ) - modelWeight S T / ((#S : ℝ) * #T)| ≤
      (1 / 2 ^ 26 : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by rw [hr_eq]; positivity
  have hr_ge : (2 : ℝ) ^ 43 ≤ (r : ℝ) := by
    have : 2 ^ 43 ≤ r := by rw [hr_eq]; exact Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  have hV₁_card : #(leftPart K) = 65537 * r ^ 4 := leftPart_card K hK_sq
  have hV₂_card : #(rightPart K) = 32 * r ^ 4 := rightPart_card K hK_sq
  have hS_pos : (0 : ℝ) < #S := lt_of_lt_of_le (by rw [hV₁_card]; push_cast; positivity) hSc
  have hT_pos : (0 : ℝ) < #T := lt_of_lt_of_le (by rw [hV₂_card]; push_cast; positivity) hTc
  have hST_pos : (0 : ℝ) < (#S : ℝ) * #T := mul_pos hS_pos hT_pos
  have hdens_div : ((counterexampleGraph I).edgeDensity S T : ℝ) =
      (#((counterexampleGraph I).interedges S T) : ℝ) / ((#S : ℝ) * #T) := by
    rw [edgeDensity_def]; push_cast; rfl
  rw [hdens_div, ← sub_div, abs_div, abs_of_pos hST_pos]
  have hnum := interedges_discrepancy_counterexample I hk hK_card hK_sq hI_card hS hT
  have hST_lb : (1 / 65536 : ℝ) * (65537 * 32 * (r : ℝ) ^ 8) ≤ (#S : ℝ) * #T := by
    have hv1 : (#(leftPart K) : ℝ) = 65537 * (r : ℝ) ^ 4 := by exact_mod_cast hV₁_card
    have hv2 : (#(rightPart K) : ℝ) = 32 * (r : ℝ) ^ 4 := by exact_mod_cast hV₂_card
    calc (1 / 65536 : ℝ) * (65537 * 32 * (r : ℝ) ^ 8)
        = ((1 / 256 : ℝ) * (65537 * (r : ℝ) ^ 4)) * ((1 / 256 : ℝ) * (32 * (r : ℝ) ^ 4)) := by
          ring
      _ ≤ (#S : ℝ) * #T := mul_le_mul (by linarith) (by linarith) (by positivity) hS_pos.le
  have hdiv_le : 65537 * 32 * (r : ℝ) ^ 7 / ((#S : ℝ) * #T) ≤ (1 / 2 ^ 26 : ℝ) := by
    rw [div_le_iff₀ hST_pos]
    have h7_le : 65537 * 32 * (r : ℝ) ^ 7 ≤
        (1 / 2 ^ 26 : ℝ) * ((1 / 65536 : ℝ) * (65537 * 32 * (r : ℝ) ^ 8)) := by
      have hr_pow : (2 : ℝ) ^ 42 ≤ (r : ℝ) := le_trans (by norm_num) hr_ge
      calc 65537 * 32 * (r : ℝ) ^ 7
          = (65537 * 32 * (r : ℝ) ^ 7 / 2 ^ 42) * 2 ^ 42 := by ring
        _ ≤ (65537 * 32 * (r : ℝ) ^ 7 / 2 ^ 42) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hr_pow (by positivity)
        _ = (1 / 2 ^ 26 : ℝ) * ((1 / 65536 : ℝ) * (65537 * 32 * (r : ℝ) ^ 8)) := by
            norm_num; ring
    exact h7_le.trans (mul_le_mul_of_nonneg_left hST_lb (by norm_num))
  exact (div_le_div_of_nonneg_right hnum hST_pos.le).trans hdiv_le

private lemma isUniform_leftPart_rightPart {K : Type} [Field K] [Fintype K]
    (I : IndL → IndR → Finset K) [DecidableRel (counterexampleGraph I).Adj]
    {k r : ℕ} (hk : 43 ≤ k) (hr_eq : r = 2 ^ k) (hK_card : Fintype.card K = 2 ^ (2 * k))
    (hK_sq : Fintype.card K = r ^ 2)
    (hI_card : ∀ i j, #(I i j) = blockNum i j * 2 ^ (2 * k - 25)) :
    (counterexampleGraph I).IsUniform (1 / 256 : ℝ) (leftPart K) (rightPart K) := by
  let _ : DecidableEq (CV K) := Classical.decEq (CV K)
  intro S hS T hT hSc hTc
  have hr_pos : (0 : ℝ) < r := by rw [hr_eq]; positivity
  have hV₁_card : #(leftPart K) = 65537 * r ^ 4 := leftPart_card K hK_sq
  have hV₂_card : #(rightPart K) = 32 * r ^ 4 := rightPart_card K hK_sq
  have hS_pos : (0 : ℝ) < #S := lt_of_lt_of_le (by rw [hV₁_card]; push_cast; positivity) hSc
  have hT_pos : (0 : ℝ) < #T := lt_of_lt_of_le (by rw [hV₂_card]; push_cast; positivity) hTc
  have hST_pos : (0 : ℝ) < (#S : ℝ) * #T := mul_pos hS_pos hT_pos
  have hS_eq := card_eq_sB_add_s₁_add_s₂ hS
  have hT_eq := card_eq_t₁_add_t₂ hT
  obtain ⟨hsB_nn, hs₁_nn, hs₂_nn, ht₁_nn, ht₂_nn⟩ := sB_s₁_s₂_nonneg S T
  have hsB_ub : sBOf S ≤ (r : ℝ) ^ 4 := sliceL_card_le hK_sq S (.inl ())
  have hsB_frac : sBOf S ≤ 256 / 65537 * (#S : ℝ) := by
    have hv : (#(leftPart K) : ℝ) = 65537 * (r : ℝ) ^ 4 := by exact_mod_cast hV₁_card
    linarith
  have hmw_ub : modelWeight S T / ((#S : ℝ) * #T) - 6291459 / 8388736 ≤ (38300 / 2 ^ 25 : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hST_pos]
    have hlin : modelWeight S T ≤ (25184579 / 2 ^ 25 : ℝ) * (#S : ℝ) * #T := by
      dsimp only [modelWeight]
      rw [hS_eq, hT_eq]
      nlinarith [mul_nonneg hsB_nn ht₁_nn, mul_nonneg hsB_nn ht₂_nn,
        mul_nonneg hs₁_nn ht₁_nn, mul_nonneg hs₁_nn ht₂_nn,
        mul_nonneg hs₂_nn ht₁_nn, mul_nonneg hs₂_nn ht₂_nn]
    have hcoef : (25184579 / 2 ^ 25 : ℝ) ≤ 38300 / 2 ^ 25 + 6291459 / 8388736 := by norm_num
    have hmul : (25184579 / 2 ^ 25 : ℝ) * (#S : ℝ) * #T ≤
        (38300 / 2 ^ 25 + 6291459 / 8388736) * ((#S : ℝ) * #T) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef hST_pos.le
    exact hlin.trans hmul
  have hmw_lb : -(130920 / 2 ^ 25 : ℝ) ≤ modelWeight S T / ((#S : ℝ) * #T) - 6291459 / 8388736 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hST_pos]
    have ht1_part : (25034539 / 2 ^ 25 : ℝ) * (#S : ℝ) ≤
        (25165824 / 2 ^ 25 : ℝ) * sBOf S + (25034539 / 2 ^ 25 : ℝ) * s₁Of S +
        (25184579 / 2 ^ 25 : ℝ) * s₂Of S := by rw [hS_eq]; linarith
    have ht2_part : (25165219 / 2 ^ 25 : ℝ) * (#S : ℝ) - (3 / 4 : ℝ) * sBOf S ≤
        (25170059 / 2 ^ 25 : ℝ) * s₁Of S + (25165219 / 2 ^ 25 : ℝ) * s₂Of S := by
      rw [hS_eq]; linarith
    have ht2_part2 : ((25165219 / 2 ^ 25 : ℝ) - (3 / 4 : ℝ) * (256 / 65537 : ℝ)) * (#S : ℝ) ≤
        (25170059 / 2 ^ 25 : ℝ) * s₁Of S + (25165219 / 2 ^ 25 : ℝ) * s₂Of S := by linarith
    have hmin_coef : (25034539 / 2 ^ 25 : ℝ) ≤
        (25165219 / 2 ^ 25 : ℝ) - (3 / 4 : ℝ) * (256 / 65537 : ℝ) := by norm_num
    have ht2_part3 : (25034539 / 2 ^ 25 : ℝ) * (#S : ℝ) ≤
        (25170059 / 2 ^ 25 : ℝ) * s₁Of S + (25165219 / 2 ^ 25 : ℝ) * s₂Of S := by nlinarith
    have htot : (25034539 / 2 ^ 25 : ℝ) * ((#S : ℝ) * #T) ≤ modelWeight S T := by
      dsimp only [modelWeight]
      calc (25034539 / 2 ^ 25 : ℝ) * ((#S : ℝ) * #T)
          = (25034539 / 2 ^ 25 : ℝ) * (#S : ℝ) * t₁Of T +
            (25034539 / 2 ^ 25 : ℝ) * (#S : ℝ) * t₂Of T := by rw [hT_eq]; ring
        _ ≤ ((25165824 / 2 ^ 25 : ℝ) * sBOf S + (25034539 / 2 ^ 25 : ℝ) * s₁Of S +
              (25184579 / 2 ^ 25 : ℝ) * s₂Of S) * t₁Of T +
            ((25170059 / 2 ^ 25 : ℝ) * s₁Of S +
              (25165219 / 2 ^ 25 : ℝ) * s₂Of S) * t₂Of T :=
            add_le_add (mul_le_mul_of_nonneg_right ht1_part ht₁_nn)
              (mul_le_mul_of_nonneg_right ht2_part3 ht₂_nn)
        _ = _ := by ring
    have hcoef : -(130920 / 2 ^ 25 : ℝ) + 6291459 / 8388736 ≤ (25034539 / 2 ^ 25 : ℝ) := by
      norm_num
    exact (mul_le_mul_of_nonneg_right hcoef hST_pos.le).trans htot
  have happrox := abs_le.mp (edgeDensity_approx_counterexample I hk hr_eq hK_card hK_sq hI_card
    hS hT hSc hTc)
  have hd_eq := edgeDensity_leftPart_rightPart I hk hr_eq hK_card hK_sq hI_card
  rw [hd_eq, abs_sub_lt_iff]
  have h1 : ((counterexampleGraph I).edgeDensity S T : ℝ) - modelWeight S T / ((#S : ℝ) * #T) ≤
      1 / 2 ^ 26 := happrox.2
  have h2 : -(1 / 2 ^ 26 : ℝ) ≤
      ((counterexampleGraph I).edgeDensity S T : ℝ) - modelWeight S T / ((#S : ℝ) * #T) :=
    happrox.1
  constructor <;> linarith

private lemma modelWeight_checker_identity {s₁ t₁ w₁ w₂ : ℝ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    ((25165824 / 2 ^ 25 : ℝ) * 0 * t₁ +
     (25034539 / 2 ^ 25 : ℝ) * s₁ * t₁ +
     (25170059 / 2 ^ 25 : ℝ) * s₁ * (w₂ - t₁) +
     (25184579 / 2 ^ 25 : ℝ) * (w₁ - s₁) * t₁ +
     (25165219 / 2 ^ 25 : ℝ) * (w₁ - s₁) * (w₂ - t₁)) / (w₁ * w₂) - 3 / 4 =
    -(605 / 2 ^ 17 : ℝ) * (s₁ / w₁ - 1 / 8) * (t₁ / w₂ - 1 / 32) := by
  field_simp [hw₁, hw₂]
  ring

private lemma sliceL_inl_empty_of_isStronglyUniform {K : Type} [Field K] [Fintype K]
    [DecidableEq (CV K)]
    (I : IndL → IndR → Finset K) [DecidableRel (counterexampleGraph I).Adj]
    {k r : ℕ} (hr_eq : r = 2 ^ k) (hK_sq : Fintype.card K = r ^ 2)
    (hI_card : ∀ i j, #(I i j) = blockNum i j * 2 ^ (2 * k - 25))
    (huV : (counterexampleGraph I).IsUniform (1 / 256 : ℝ) (leftPart K) (rightPart K))
    (hdV : ((counterexampleGraph I).edgeDensity (leftPart K) (rightPart K) : ℝ) =
      6291459 / 8388736)
    {W₁ W₂ : Finset (CV K)} (hW₁_sub : W₁ ⊆ leftPart K) (hW₂_sub : W₂ ⊆ rightPart K)
    (hW₁_size : (1 - 2 * (1 / 256 : ℝ)) * #(leftPart K) ≤ #W₁)
    (hW₂_size : (1 - 2 * (1 / 256 : ℝ)) * #(rightPart K) ≤ #W₂)
    (hsu : (counterexampleGraph I).IsStronglyUniform (1 / 256 : ℝ) W₁ W₂) :
    sliceL W₁ (.inl ()) = ∅ := by
  have hr_pos : (0 : ℝ) < r := by rw [hr_eq]; positivity
  have hV₂_card : #(rightPart K) = 32 * r ^ 4 := rightPart_card K hK_sq
  have hW₁_eps : (#(leftPart K) : ℝ) * (1 / 256 : ℝ) ≤ #W₁ := by
    linarith [Nat.cast_nonneg (α := ℝ) #(leftPart K)]
  have hW₂_eps : (#(rightPart K) : ℝ) * (1 / 256 : ℝ) ≤ #W₂ := by
    linarith [Nat.cast_nonneg (α := ℝ) #(rightPart K)]
  have hW_dens_lb : (0.74 : ℝ) < ((counterexampleGraph I).edgeDensity W₁ W₂ : ℝ) := by
    have h := huV hW₁_sub hW₂_sub hW₁_eps hW₂_eps
    rw [hdV, abs_sub_lt_iff] at h
    norm_num at h; linarith
  by_contra hne
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
  have hv_mem : Sum.inl ((.inl (), a) : IndL × (K × K)) ∈ W₁ := mem_sliceL_iff.mp ha
  have hdeg_ge := hsu.card_neighborFinset_inter_left hv_mem
  let Y₁V : Finset (CV K) := (univ : Finset (K × K)).map
    ⟨fun b ↦ Sum.inr ((.inl (), b) : IndR × (K × K)),
      fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  have hnb_sub : (counterexampleGraph I).neighborFinset (Sum.inl (.inl (), a)) ∩ W₂ ⊆ Y₁V := by
    intro w hw
    rw [mem_inter, mem_neighborFinset] at hw
    obtain ⟨⟨j, b⟩, _, hw_eq⟩ := mem_map.mp (hW₂_sub hw.2)
    subst hw_eq
    have hadj : incidencePred (I (.inl ()) j) a b := hw.1
    rcases j with _ | j
    · exact mem_map_of_mem _ (mem_univ b)
    · have hI0 : #(I (.inl ()) (.inr j)) = 0 := by rw [hI_card]; simp [blockNum]
      rw [card_eq_zero.mp hI0] at hadj; simp [incidencePred] at hadj
  have hnb_le : (#((counterexampleGraph I).neighborFinset (Sum.inl (.inl (), a)) ∩ W₂) : ℝ) ≤
      (r : ℝ) ^ 4 := by
    have hc : #Y₁V = r ^ 4 := by rw [card_map, card_univ, Fintype.card_prod, hK_sq]; ring
    exact_mod_cast (card_le_card hnb_sub).trans_eq hc
  have hW₂_lb : (127 / 128 : ℝ) * (32 * (r : ℝ) ^ 4) ≤ #W₂ := by
    have hv : (#(rightPart K) : ℝ) = 32 * (r : ℝ) ^ 4 := by exact_mod_cast hV₂_card
    linarith
  have hr4_pos : (0 : ℝ) < (r : ℝ) ^ 4 := by positivity
  nlinarith

private lemma s₁Of_bounds_of_large {K : Type} [Fintype K] [DecidableEq (CV K)]
    {r : ℕ} (hK_sq : Fintype.card K = r ^ 2)
    {W₁ : Finset (CV K)} (hW₁_sub : W₁ ⊆ leftPart K)
    (hW₁_size : (1 - 2 * (1 / 256 : ℝ)) * #(leftPart K) ≤ #W₁)
    (hsB_zero : sBOf W₁ = 0) :
    (8192 - 65537 / 128 : ℝ) * (r : ℝ) ^ 4 ≤ s₁Of W₁ ∧ s₁Of W₁ ≤ 8192 * (r : ℝ) ^ 4 := by
  have hub : s₁Of W₁ ≤ 8192 * (r : ℝ) ^ 4 := by
    calc s₁Of W₁ ≤ ∑ _i : IndX₁, (r : ℝ) ^ 4 :=
          sum_le_sum fun i _ ↦ sliceL_card_le hK_sq W₁ (.inr (.inl i))
      _ = 8192 * (r : ℝ) ^ 4 := by
          rw [sum_const, card_univ, card_indX₁, nsmul_eq_mul]; norm_num
  have hs₂_ub : s₂Of W₁ ≤ 57344 * (r : ℝ) ^ 4 := by
    calc s₂Of W₁ ≤ ∑ _i : IndX₂, (r : ℝ) ^ 4 :=
          sum_le_sum fun i _ ↦ sliceL_card_le hK_sq W₁ (.inr (.inr i))
      _ = 57344 * (r : ℝ) ^ 4 := by
          rw [sum_const, card_univ, card_indX₂, nsmul_eq_mul]; norm_num
  have hW₁_eq := card_eq_sB_add_s₁_add_s₂ hW₁_sub
  have hW₁_lb : (65537 - 65537 / 128 : ℝ) * (r : ℝ) ^ 4 ≤ #W₁ := by
    have hv : (#(leftPart K) : ℝ) = 65537 * (r : ℝ) ^ 4 := by
      exact_mod_cast leftPart_card K hK_sq
    linarith
  exact ⟨by linarith, hub⟩

private lemma t₁Of_bounds_of_large {K : Type} [Fintype K] [DecidableEq (CV K)]
    {r : ℕ} (hK_sq : Fintype.card K = r ^ 2)
    {W₂ : Finset (CV K)} (hW₂_sub : W₂ ⊆ rightPart K)
    (hW₂_size : (1 - 2 * (1 / 256 : ℝ)) * #(rightPart K) ≤ #W₂) :
    (3 / 4 : ℝ) * (r : ℝ) ^ 4 ≤ t₁Of W₂ ∧ t₁Of W₂ ≤ (r : ℝ) ^ 4 := by
  have hub : t₁Of W₂ ≤ (r : ℝ) ^ 4 := sliceR_card_le hK_sq W₂ (.inl ())
  have ht₂_ub : t₂Of W₂ ≤ 31 * (r : ℝ) ^ 4 := by
    calc t₂Of W₂ ≤ ∑ _j : Fin 31, (r : ℝ) ^ 4 :=
          sum_le_sum fun j _ ↦ sliceR_card_le hK_sq W₂ (.inr j)
      _ = 31 * (r : ℝ) ^ 4 := by rw [sum_const, card_fin, nsmul_eq_mul]; norm_num
  have hW₂_eq := card_eq_t₁_add_t₂ hW₂_sub
  have hW₂_lb : (32 - 1 / 4 : ℝ) * (r : ℝ) ^ 4 ≤ #W₂ := by
    have hv : (#(rightPart K) : ℝ) = 32 * (r : ℝ) ^ 4 := by
      exact_mod_cast rightPart_card K hK_sq
    linarith
  exact ⟨by linarith, hub⟩

private lemma edgeDensity_W₁_W₂_lb_of_large {K : Type} [Field K] [Fintype K] [DecidableEq (CV K)]
    (I : IndL → IndR → Finset K) [DecidableRel (counterexampleGraph I).Adj]
    {k r : ℕ} (hk : 43 ≤ k) (hr_eq : r = 2 ^ k) (hK_card : Fintype.card K = 2 ^ (2 * k))
    (hK_sq : Fintype.card K = r ^ 2)
    (hI_card : ∀ i j, #(I i j) = blockNum i j * 2 ^ (2 * k - 25))
    {W₁ W₂ : Finset (CV K)} (hW₁_sub : W₁ ⊆ leftPart K) (hW₂_sub : W₂ ⊆ rightPart K)
    (hW₁_size : (1 - 2 * (1 / 256 : ℝ)) * #(leftPart K) ≤ #W₁)
    (hW₂_size : (1 - 2 * (1 / 256 : ℝ)) * #(rightPart K) ≤ #W₂)
    (hsB_zero : sBOf W₁ = 0)
    (hs₁_bounds : (8192 - 65537 / 128 : ℝ) * (r : ℝ) ^ 4 ≤ s₁Of W₁ ∧
      s₁Of W₁ ≤ 8192 * (r : ℝ) ^ 4)
    (ht₁_bounds : (3 / 4 : ℝ) * (r : ℝ) ^ 4 ≤ t₁Of W₂ ∧ t₁Of W₂ ≤ (r : ℝ) ^ 4) :
    (3 / 4 : ℝ) - 12 / 2 ^ 25 ≤ ((counterexampleGraph I).edgeDensity W₁ W₂ : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by rw [hr_eq]; positivity
  have hV₁_card : #(leftPart K) = 65537 * r ^ 4 := leftPart_card K hK_sq
  have hV₂_card : #(rightPart K) = 32 * r ^ 4 := rightPart_card K hK_sq
  have hW₁_eps : (#(leftPart K) : ℝ) * (1 / 256 : ℝ) ≤ #W₁ := by
    linarith [Nat.cast_nonneg (α := ℝ) #(leftPart K)]
  have hW₂_eps : (#(rightPart K) : ℝ) * (1 / 256 : ℝ) ≤ #W₂ := by
    linarith [Nat.cast_nonneg (α := ℝ) #(rightPart K)]
  have hW₁_pos : (0 : ℝ) < #W₁ := lt_of_lt_of_le (by rw [hV₁_card]; push_cast; positivity) hW₁_eps
  have hW₂_pos : (0 : ℝ) < #W₂ := lt_of_lt_of_le (by rw [hV₂_card]; push_cast; positivity) hW₂_eps
  have hW₁_ub : (#W₁ : ℝ) ≤ 65537 * (r : ℝ) ^ 4 := by
    exact_mod_cast (card_le_card hW₁_sub).trans_eq hV₁_card
  have hW₂_ub : (#W₂ : ℝ) ≤ 32 * (r : ℝ) ^ 4 := by
    exact_mod_cast (card_le_card hW₂_sub).trans_eq hV₂_card
  have hW₁_lb : (127 / 128 : ℝ) * (65537 * (r : ℝ) ^ 4) ≤ #W₁ := by
    have hv : (#(leftPart K) : ℝ) = 65537 * (r : ℝ) ^ 4 := by exact_mod_cast hV₁_card
    linarith
  have hW₂_lb : (127 / 128 : ℝ) * (32 * (r : ℝ) ^ 4) ≤ #W₂ := by
    have hv : (#(rightPart K) : ℝ) = 32 * (r : ℝ) ^ 4 := by exact_mod_cast hV₂_card
    linarith
  have ha₁_diff : |(s₁Of W₁ / (#W₁ : ℝ) - 1 / 8)| ≤ (1 / 120 : ℝ) := by
    rw [abs_le]
    have hnum_ub : 8 * s₁Of W₁ - (#W₁ : ℝ) ≤ 1024 * (r : ℝ) ^ 4 := by linarith
    have hnum_lb : -(4098 * (r : ℝ) ^ 4) ≤ 8 * s₁Of W₁ - (#W₁ : ℝ) := by linarith
    have hden_lb : (520000 : ℝ) * (r : ℝ) ^ 4 ≤ 8 * (#W₁ : ℝ) := by linarith
    have h1 : s₁Of W₁ / (#W₁ : ℝ) - 1 / 8 = (8 * s₁Of W₁ - (#W₁ : ℝ)) / (8 * (#W₁ : ℝ)) := by
      field_simp [hW₁_pos.ne']
    rw [h1, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> nlinarith [show (0 : ℝ) < (r : ℝ) ^ 4 by positivity]
  have hb₁_diff : |(t₁Of W₂ / (#W₂ : ℝ) - 1 / 32)| ≤ (1 / 127 : ℝ) := by
    rw [abs_le]
    have hnum_ub : 32 * t₁Of W₂ - (#W₂ : ℝ) ≤ (1 / 4 : ℝ) * (r : ℝ) ^ 4 := by linarith
    have hnum_lb : -(8 * (r : ℝ) ^ 4) ≤ 32 * t₁Of W₂ - (#W₂ : ℝ) := by linarith
    have hden_lb : (1016 : ℝ) * (r : ℝ) ^ 4 ≤ 32 * (#W₂ : ℝ) := by linarith
    have h1 : t₁Of W₂ / (#W₂ : ℝ) - 1 / 32 = (32 * t₁Of W₂ - (#W₂ : ℝ)) / (32 * (#W₂ : ℝ)) := by
      field_simp [hW₂_pos.ne']
    rw [h1, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> nlinarith [show (0 : ℝ) < (r : ℝ) ^ 4 by positivity]
  have hchecker : modelWeight W₁ W₂ / ((#W₁ : ℝ) * #W₂) - 3 / 4 =
      -(605 / 2 ^ 17 : ℝ) * (s₁Of W₁ / (#W₁ : ℝ) - 1 / 8) * (t₁Of W₂ / (#W₂ : ℝ) - 1 / 32) := by
    have hW₁_eq := card_eq_sB_add_s₁_add_s₂ hW₁_sub
    have hW₂_eq := card_eq_t₁_add_t₂ hW₂_sub
    have hs₂ : s₂Of W₁ = (#W₁ : ℝ) - s₁Of W₁ := by linarith
    have ht₂ : t₂Of W₂ = (#W₂ : ℝ) - t₁Of W₂ := by linarith
    dsimp only [modelWeight]
    rw [hsB_zero, hs₂, ht₂]
    exact modelWeight_checker_identity hW₁_pos.ne' hW₂_pos.ne'
  have hprod_abs : |-(605 / 2 ^ 17 : ℝ) * (s₁Of W₁ / (#W₁ : ℝ) - 1 / 8) *
      (t₁Of W₂ / (#W₂ : ℝ) - 1 / 32)| ≤ (11 / 2 ^ 25 : ℝ) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 605 / 2 ^ 17)]
    have h1 : (605 / 2 ^ 17 : ℝ) * |s₁Of W₁ / (#W₁ : ℝ) - 1 / 8| * |t₁Of W₂ / (#W₂ : ℝ) - 1 / 32| ≤
        (605 / 2 ^ 17 : ℝ) * (1 / 120 : ℝ) * (1 / 127 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha₁_diff (by norm_num)) hb₁_diff (abs_nonneg _)
        (by norm_num)
    exact h1.trans (by norm_num)
  have hW_approx := (abs_le.mp (edgeDensity_approx_counterexample I hk hr_eq hK_card hK_sq hI_card
    hW₁_sub hW₂_sub hW₁_eps hW₂_eps)).1
  have hprod_lb := (abs_le.mp hprod_abs).1
  rw [← hchecker] at hprod_lb
  linarith

private lemma subblock_X₁_Y₁_density_ub {K : Type} [Field K] [Fintype K] [DecidableEq (CV K)]
    (I : IndL → IndR → Finset K) [DecidableRel (counterexampleGraph I).Adj]
    {k r : ℕ} (hk : 43 ≤ k) (hr_eq : r = 2 ^ k) (hK_card : Fintype.card K = 2 ^ (2 * k))
    (hK_sq : Fintype.card K = r ^ 2)
    (hI_card : ∀ i j, #(I i j) = blockNum i j * 2 ^ (2 * k - 25))
    {W₁ W₂ : Finset (CV K)} (hW₁_sub : W₁ ⊆ leftPart K) (hW₂_sub : W₂ ⊆ rightPart K)
    (hs₁_lb : (8192 - 65537 / 128 : ℝ) * (r : ℝ) ^ 4 ≤ s₁Of W₁)
    (ht₁_lb : (3 / 4 : ℝ) * (r : ℝ) ^ 4 ≤ t₁Of W₂) :
    ∃ S' ⊆ W₁, ∃ T' ⊆ W₂,
      (#W₁ : ℝ) * (1 / 256 : ℝ) ≤ #S' ∧ (#W₂ : ℝ) * (1 / 256 : ℝ) ≤ #T' ∧
      ((counterexampleGraph I).edgeDensity S' T' : ℝ) ≤ (25034539 / 2 ^ 25 : ℝ) + 1 / 2 ^ 26 := by
  have hr_pos : (0 : ℝ) < r := by rw [hr_eq]; positivity
  have hV₁_card : #(leftPart K) = 65537 * r ^ 4 := leftPart_card K hK_sq
  have hV₂_card : #(rightPart K) = 32 * r ^ 4 := rightPart_card K hK_sq
  let S' : Finset (CV K) := W₁.filter fun v ↦ isX₁Vert K v = true
  let T' : Finset (CV K) := W₂.filter fun w ↦ isY₁Vert K w = true
  have hS'_sub : S' ⊆ W₁ := filter_subset _ _
  have hT'_sub : T' ⊆ W₂ := filter_subset _ _
  have hS'_sB : sBOf S' = 0 := by
    suffices sliceL S' (.inl ()) = ∅ by simp [sBOf, this]
    ext a; simp only [mem_sliceL_iff, S', mem_filter, notMem_empty, iff_false]
    rintro ⟨_, h⟩; exact Bool.false_ne_true h
  have hS'_s₂ : s₂Of S' = 0 := by
    refine sum_eq_zero fun i _ ↦ ?_
    have h0 : sliceL S' (.inr (.inr i)) = ∅ := by
      ext a; simp only [mem_sliceL_iff, S', mem_filter, notMem_empty, iff_false]
      rintro ⟨_, h⟩; exact Bool.false_ne_true h
    simp [h0]
  have hT'_t₂ : t₂Of T' = 0 := by
    refine sum_eq_zero fun j _ ↦ ?_
    have h0 : sliceR T' (.inr j) = ∅ := by
      ext b; simp only [mem_sliceR_iff, T', mem_filter, notMem_empty, iff_false]
      rintro ⟨_, h⟩; exact Bool.false_ne_true h
    simp [h0]
  have hS'_s₁_id : s₁Of S' = #S' := by
    have h := card_eq_sB_add_s₁_add_s₂ (hS'_sub.trans hW₁_sub)
    rw [hS'_sB, hS'_s₂, zero_add, add_zero] at h
    exact h.symm
  have hT'_t₁_id : t₁Of T' = #T' := by
    have h := card_eq_t₁_add_t₂ (hT'_sub.trans hW₂_sub)
    rw [hT'_t₂, add_zero] at h
    exact h.symm
  have hS'_s₁_eq : s₁Of S' = s₁Of W₁ := by
    dsimp only [s₁Of]
    refine sum_congr rfl fun i _ ↦ ?_
    have hslice : sliceL S' (.inr (.inl i)) = sliceL W₁ (.inr (.inl i)) := by
      ext a; simp only [mem_sliceL_iff, S', mem_filter, and_iff_left_iff_imp]; intro _; rfl
    rw [hslice]
  have hT'_t₁_eq : t₁Of T' = t₁Of W₂ := by
    dsimp only [t₁Of]
    have hslice : sliceR T' (.inl ()) = sliceR W₂ (.inl ()) := by
      ext b; simp only [mem_sliceR_iff, T', mem_filter, and_iff_left_iff_imp]; intro _; rfl
    rw [hslice]
  have hS'_card : (#S' : ℝ) = s₁Of W₁ := hS'_s₁_id.symm.trans hS'_s₁_eq
  have hT'_card : (#T' : ℝ) = t₁Of W₂ := hT'_t₁_id.symm.trans hT'_t₁_eq
  have hS'_eps_V : (#(leftPart K) : ℝ) * (1 / 256 : ℝ) ≤ #S' := by
    have hv : (#(leftPart K) : ℝ) = 65537 * (r : ℝ) ^ 4 := by exact_mod_cast hV₁_card
    have hcoef : (65537 / 256 : ℝ) ≤ 8192 - 65537 / 128 := by norm_num
    calc (#(leftPart K) : ℝ) * (1 / 256 : ℝ)
        = (65537 / 256 : ℝ) * (r : ℝ) ^ 4 := by rw [hv]; ring
      _ ≤ (8192 - 65537 / 128 : ℝ) * (r : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ s₁Of W₁ := hs₁_lb
      _ = #S' := hS'_card.symm
  have hT'_eps_V : (#(rightPart K) : ℝ) * (1 / 256 : ℝ) ≤ #T' := by
    have hv : (#(rightPart K) : ℝ) = 32 * (r : ℝ) ^ 4 := by exact_mod_cast hV₂_card
    have hcoef : (32 / 256 : ℝ) ≤ 3 / 4 := by norm_num
    calc (#(rightPart K) : ℝ) * (1 / 256 : ℝ)
        = (32 / 256 : ℝ) * (r : ℝ) ^ 4 := by rw [hv]; ring
      _ ≤ (3 / 4 : ℝ) * (r : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ t₁Of W₂ := ht₁_lb
      _ = #T' := hT'_card.symm
  have hS'_eps_W : (#W₁ : ℝ) * (1 / 256 : ℝ) ≤ #S' :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hW₁_sub) (by norm_num)).trans
      hS'_eps_V
  have hT'_eps_W : (#W₂ : ℝ) * (1 / 256 : ℝ) ≤ #T' :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hW₂_sub) (by norm_num)).trans
      hT'_eps_V
  have hS'T'_approx :=
    (abs_le.mp (edgeDensity_approx_counterexample I hk hr_eq hK_card hK_sq hI_card
      (hS'_sub.trans hW₁_sub) (hT'_sub.trans hW₂_sub) hS'_eps_V hT'_eps_V)).2
  have hS'_pos : (0 : ℝ) < #S' := lt_of_lt_of_le (by rw [hV₁_card]; push_cast; positivity) hS'_eps_V
  have hT'_pos : (0 : ℝ) < #T' := lt_of_lt_of_le (by rw [hV₂_card]; push_cast; positivity) hT'_eps_V
  have hmw : modelWeight S' T' / ((#S' : ℝ) * #T') = 25034539 / 2 ^ 25 := by
    dsimp only [modelWeight]
    rw [hS'_sB, hS'_s₂, hT'_t₂, hS'_s₁_id, hT'_t₁_id]
    field_simp [hS'_pos.ne', hT'_pos.ne']; ring
  rw [hmw] at hS'T'_approx
  exact ⟨S', hS'_sub, T', hT'_sub, hS'_eps_W, hT'_eps_W, by linarith⟩

private lemma not_isStronglyUniform_of_large_subsets {K : Type} [Field K] [Fintype K]
    [DecidableEq (CV K)]
    (I : IndL → IndR → Finset K) [DecidableRel (counterexampleGraph I).Adj]
    {k r : ℕ} (hk : 43 ≤ k) (hr_eq : r = 2 ^ k) (hK_card : Fintype.card K = 2 ^ (2 * k))
    (hK_sq : Fintype.card K = r ^ 2)
    (hI_card : ∀ i j, #(I i j) = blockNum i j * 2 ^ (2 * k - 25))
    (huV : (counterexampleGraph I).IsUniform (1 / 256 : ℝ) (leftPart K) (rightPart K))
    (hdV : ((counterexampleGraph I).edgeDensity (leftPart K) (rightPart K) : ℝ) =
      6291459 / 8388736)
    {W₁ W₂ : Finset (CV K)} (hW₁_sub : W₁ ⊆ leftPart K) (hW₂_sub : W₂ ⊆ rightPart K)
    (hW₁_size : (1 - 2 * (1 / 256 : ℝ)) * #(leftPart K) ≤ #W₁)
    (hW₂_size : (1 - 2 * (1 / 256 : ℝ)) * #(rightPart K) ≤ #W₂) :
    ¬(counterexampleGraph I).IsStronglyUniform (1 / 256 : ℝ) W₁ W₂ := by
  intro hsu
  have hB_empty := sliceL_inl_empty_of_isStronglyUniform I hr_eq hK_sq hI_card huV hdV
    hW₁_sub hW₂_sub hW₁_size hW₂_size hsu
  have hsB_zero : sBOf W₁ = 0 := by simp [sBOf, hB_empty]
  have hs₁_bounds := s₁Of_bounds_of_large hK_sq hW₁_sub hW₁_size hsB_zero
  have ht₁_bounds := t₁Of_bounds_of_large hK_sq hW₂_sub hW₂_size
  have hW_lb := edgeDensity_W₁_W₂_lb_of_large I hk hr_eq hK_card hK_sq hI_card
    hW₁_sub hW₂_sub hW₁_size hW₂_size hsB_zero hs₁_bounds ht₁_bounds
  obtain ⟨S', hS'_sub, T', hT'_sub, hS'_eps_W, hT'_eps_W, hS'T'_ub⟩ :=
    subblock_X₁_Y₁_density_ub I hk hr_eq hK_card hK_sq hI_card hW₁_sub hW₂_sub
      hs₁_bounds.1 ht₁_bounds.1
  have habs := hsu.isUniform hS'_sub hT'_sub hS'_eps_W hT'_eps_W
  rw [abs_sub_lt_iff] at habs
  norm_num at hW_lb hS'T'_ub habs ⊢
  linarith

private lemma counterexample_for_field (K : Type) [Field K] [Fintype K]
    {k r : ℕ} (hk : 43 ≤ k) (hr_eq : r = 2 ^ k) (hK_card : Fintype.card K = 2 ^ (2 * k))
    (hK_sq : Fintype.card K = r ^ 2) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (V₁ V₂ : Finset V),
      4 ^ k ≤ #V₁ ∧ 4 ^ k ≤ #V₂ ∧ Disjoint V₁ V₂ ∧
      G.IsUniform (1 / 256 : ℝ) V₁ V₂ ∧
      (G.edgeDensity V₁ V₂ : ℝ) = (6291459 / 8388736 : ℝ) ∧
      ∀ W₁ ⊆ V₁, ∀ W₂ ⊆ V₂,
        (1 - 2 * (1 / 256 : ℝ)) * #V₁ ≤ #W₁ →
        (1 - 2 * (1 / 256 : ℝ)) * #V₂ ≤ #W₂ →
        ¬G.IsStronglyUniform (1 / 256 : ℝ) W₁ W₂ := by
  have hpow25 : 2 ^ 25 * 2 ^ (2 * k - 25) = 2 ^ (2 * k) := by
    rw [← pow_add]; congr 1; omega
  have hI_ex : ∀ i : IndL, ∀ j : IndR,
      ∃ Iij : Finset K, #Iij = blockNum i j * 2 ^ (2 * k - 25) := fun i j ↦ by
    have hdiv : blockNum i j * 2 ^ (2 * k - 25) ≤ #(univ : Finset K) := by
      rw [card_univ, hK_card, ← hpow25]
      exact Nat.mul_le_mul_right _ (blockNum_le i j)
    obtain ⟨Iij, _, hcard⟩ := exists_subset_card_eq hdiv
    exact ⟨Iij, hcard⟩
  choose I hI_card using hI_ex
  let instD : DecidableEq (CV K) := Classical.decEq (CV K)
  let instAdj : DecidableRel (counterexampleGraph I).Adj := Classical.decRel _
  have h4_eq_r2 : 4 ^ k = r ^ 2 := by
    rw [hr_eq, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul, mul_comm 2 k]
  have hV₁_ge : 4 ^ k ≤ #(leftPart K) := by
    rw [leftPart_card K hK_sq, h4_eq_r2]
    have hr1 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by rw [hr_eq]; positivity)
    calc r ^ 2 = 1 * r ^ 2 := (one_mul _).symm
      _ ≤ 65537 * (r ^ 2 * r ^ 2) := Nat.mul_le_mul (by norm_num) (Nat.le_mul_of_pos_right _ hr1)
      _ = 65537 * r ^ 4 := by ring
  have hV₂_ge : 4 ^ k ≤ #(rightPart K) := by
    rw [rightPart_card K hK_sq, h4_eq_r2]
    have hr1 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by rw [hr_eq]; positivity)
    calc r ^ 2 = 1 * r ^ 2 := (one_mul _).symm
      _ ≤ 32 * (r ^ 2 * r ^ 2) := Nat.mul_le_mul (by norm_num) (Nat.le_mul_of_pos_right _ hr1)
      _ = 32 * r ^ 4 := by ring
  have huV := isUniform_leftPart_rightPart I hk hr_eq hK_card hK_sq hI_card
  have hdV := edgeDensity_leftPart_rightPart I hk hr_eq hK_card hK_sq hI_card
  exact ⟨CV K, inferInstance, instD, counterexampleGraph I, instAdj,
    leftPart K, rightPart K, hV₁_ge, hV₂_ge, leftPart_disjoint_rightPart K, huV, hdV,
    fun W₁ hW₁ W₂ hW₂ hW₁s hW₂s ↦
      not_isStronglyUniform_of_large_subsets I hk hr_eq hK_card hK_sq hI_card
        huV hdV hW₁ hW₂ hW₁s hW₂s⟩

private lemma four_pow_ge (n : ℕ) : n ≤ 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    calc n + 1 ≤ 4 ^ n + 1 := Nat.add_le_add_right ih 1
      _ ≤ 4 ^ n + 3 * 4 ^ n := Nat.add_le_add_left (by omega) _
      _ = 4 ^ (n + 1) := by ring

private lemma counterexample_for_k (k : ℕ) (hk : 43 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (V₁ V₂ : Finset V),
      4 ^ k ≤ #V₁ ∧ 4 ^ k ≤ #V₂ ∧ Disjoint V₁ V₂ ∧
      G.IsUniform (1 / 256 : ℝ) V₁ V₂ ∧
      (G.edgeDensity V₁ V₂ : ℝ) = (6291459 / 8388736 : ℝ) ∧
      ∀ W₁ ⊆ V₁, ∀ W₂ ⊆ V₂,
        (1 - 2 * (1 / 256 : ℝ)) * #V₁ ≤ #W₁ →
        (1 - 2 * (1 / 256 : ℝ)) * #V₂ ≤ #W₂ →
        ¬G.IsStronglyUniform (1 / 256 : ℝ) W₁ W₂ := by
  let K := GaloisField 2 (2 * k)
  let instF : Fintype K := Fintype.ofFinite K
  have hK_card : Fintype.card K = 2 ^ (2 * k) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (2 * k) (by omega)
  have hK_sq : Fintype.card K = (2 ^ k) ^ 2 := by
    rw [hK_card, ← pow_mul, mul_comm]
  exact @counterexample_for_field K _ instF k (2 ^ k) hk rfl hK_card hK_sq

/-- Full quantified refutation of unrepaired **Fact 4.1(i)** ( ,
`main.tex` lines 422–428): at `ε = 1 / 256` and
`d = 6291459 / 8388736` (`0 < ε < d / 100`), for every `n' : ℕ` there exists a finite simple
graph `G` with disjoint `V₁, V₂` satisfying `#V₁, #V₂ ≥ n'`, `G.IsUniform ε V₁ V₂`, and
`(G.edgeDensity V₁ V₂ : ℝ) = d` such that **no** pair `(W₁, W₂)` with `W₁ ⊆ V₁`, `W₂ ⊆ V₂`,
`#W₁ ≥ (1 - 2 * ε) * #V₁`, and `#W₂ ≥ (1 - 2 * ε) * #V₂` is strongly `ε`-uniform. -/
theorem fact_stronglyUniform_unrepaired_counterexample :
    ∃ (ε d : ℝ), 0 < ε ∧ ε < d / 100 ∧ ∀ n' : ℕ,
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (G : SimpleGraph V) (_ : DecidableRel G.Adj) (V₁ V₂ : Finset V),
        n' ≤ #V₁ ∧ n' ≤ #V₂ ∧ Disjoint V₁ V₂ ∧
        G.IsUniform ε V₁ V₂ ∧ (G.edgeDensity V₁ V₂ : ℝ) = d ∧
        ∀ W₁ ⊆ V₁, ∀ W₂ ⊆ V₂,
          (1 - 2 * ε) * #V₁ ≤ #W₁ → (1 - 2 * ε) * #V₂ ≤ #W₂ →
          ¬G.IsStronglyUniform ε W₁ W₂ := by
  refine ⟨1 / 256, 6291459 / 8388736, by norm_num, by norm_num, fun n' ↦ ?_⟩
  obtain ⟨V, hF, hD, G, hR, V₁, V₂, h1, h2, hdj, hu, hd, hbad⟩ :=
    counterexample_for_k (max 43 n') (le_max_left _ _)
  have hn_pow : n' ≤ 4 ^ (max 43 n') :=
    (four_pow_ge n').trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  exact ⟨V, hF, hD, G, hR, V₁, V₂, hn_pow.trans h1, hn_pow.trans h2, hdj, hu, hd, hbad⟩

end CounterexampleProof

end Papers.arxiv_2208_08350
