/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Park, "Extension of Simple Algorithms
   to the Matroid Secretary Problem", arXiv:2211.02755, https://arxiv.org/abs/2211.02755.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02755.ModifiedHatGraph

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_02755.ForbiddenSetsTheorem
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Probabilistic Impossibility for Virtual Algorithm on Modified Hat Graph (Section 4.4)

This module formalizes the probabilistic analysis and impossibility theorem of Section 4.4 of
Simon Park, *Extension of Simple Algorithms to the Matroid Secretary Problem*
(`arXiv:2211.02755`), proving that the Virtual Algorithm fails to achieve any constant utility
(or probability) competitive ratio on the Modified Hat Graph.

It also provides reusable independent-blocks probability lemmas for `arrivalMeasure` and records
the Case-1 repair + odd-`n` counterexample for `\label{lemma:VirtualModifiedHatGraphNotConstant3}`
(exact exponent `n - ⌊n / 2⌋ = ⌈n / 2⌉` vs. literal `⌊n / 2⌋` for odd `n`).

## Main results

* `Papers.arxiv_2211_02755.arrivalMeasure_iInter_blocks_eq`,
  `Papers.arxiv_2211_02755.arrivalMeasure_iUnion_blocks_eq`,
  `Papers.arxiv_2211_02755.arrivalMeasure_inter_disjoint_blocks_eq`:
  factorization of `arrivalMeasure` across disjoint embedded coordinate blocks.
* `Papers.arxiv_2211_02755.lemma_virtualModifiedHatGraphNotConstant2`:
  `\label{lemma:VirtualModifiedHatGraphNotConstant2}`.
* `Papers.arxiv_2211_02755.counterexample_virtualModifiedHatGraphNotConstant3_odd`,
  `Papers.arxiv_2211_02755.lemma_virtualModifiedHatGraphNotConstant3`:
  Case-1 repair and odd-`n` counterexample for `\label{lemma:VirtualModifiedHatGraphNotConstant3}`.
* `Papers.arxiv_2211_02755.lemma_virtualModifiedHatGraph_tendsto_one`:
  `p_n → 1` and `q_{n, τ} → 1` as `n → ∞`.
* `Papers.arxiv_2211_02755.thm_virtualModifiedHatGraph_uniform_vanishing`,
  `Papers.arxiv_2211_02755.thm_virtualModifiedHatGraph_tendsto_zero`,
  `Papers.arxiv_2211_02755.thm_virtualModifiedHatGraph_no_const_comp_ratio`:
  Section 4.4 Theorem proving that the Virtual Algorithm achieves no constant competitive ratio
  on the Modified Hat Graph.
-/

public section

open Set Matroid MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2211_02755

/-! ### Reusable Independent-Blocks Probability Lemmas & Section 4.4 Lemmas 2–4 -/

section ModHatProbability

/-- Product formula for `arrivalMeasure` on an intersection of events on disjoint blocks
indexed by `emb : ((_ : ι) × κ) ↪ E`. -/
theorem arrivalMeasure_iInter_blocks_eq {E ι κ : Type*} [Fintype E] [Fintype ι] [Fintype κ]
    (emb : ((_ : ι) × κ) ↪ E) (B : ι → Set (κ → ℝ)) (hB : ∀ i, MeasurableSet (B i)) :
    arrivalMeasure E {t : E → ℝ | ∀ i : ι, (fun c : κ => t (emb ⟨i, c⟩)) ∈ B i} =
      ∏ i : ι, arrivalMeasure κ (B i) := by
  have hmp1 := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : E => TauCeti.Probability.uniformMeasure 0 1) emb
  have hmp2 := TauCeti.measurePreserving_piCurry (ι := ι) (κ := fun _ => κ)
    (fun (_ : ι) (_ : κ) => TauCeti.Probability.uniformMeasure 0 1)
  have hmp := hmp2.comp hmp1
  have hmeas : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi fun i => hB i
  have hpre :
      (MeasurableEquiv.piCurry (fun _ _ => ℝ) ∘ fun (t : E → ℝ) (p : (_ : ι) × κ) => t (emb p)) ⁻¹'
        Set.univ.pi B =
      {t : E → ℝ | ∀ i : ι, (fun c : κ => t (emb ⟨i, c⟩)) ∈ B i} := by
    ext t
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_pi, mem_univ, true_implies,
      MeasurableEquiv.coe_piCurry, mem_ofPred_eq]
    rfl
  rw [← hpre, arrivalMeasure_eq_pi, hmp.measure_preimage hmeas.nullMeasurableSet, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [arrivalMeasure_eq_pi]

/-- Complementary product formula for `arrivalMeasure` on a union of events on disjoint blocks
indexed by `emb : ((_ : ι) × κ) ↪ E`. -/
theorem arrivalMeasure_iUnion_blocks_eq {E ι κ : Type*} [Fintype E] [Fintype ι] [Fintype κ]
    (emb : ((_ : ι) × κ) ↪ E) (B : ι → Set (κ → ℝ)) (hB : ∀ i, MeasurableSet (B i)) :
    arrivalMeasure E {t : E → ℝ | ∃ i : ι, (fun c : κ => t (emb ⟨i, c⟩)) ∈ B i} =
      1 - ∏ i : ι, (1 - arrivalMeasure κ (B i)) := by
  have hcompl_set : {t : E → ℝ | ∃ i : ι, (fun c : κ => t (emb ⟨i, c⟩)) ∈ B i} =
      ({t : E → ℝ | ∀ i : ι, (fun c : κ => t (emb ⟨i, c⟩)) ∈ (B i)ᶜ})ᶜ := by
    ext t; simp
  have hmeas :
      MeasurableSet {t : E → ℝ | ∀ i : ι, (fun c : κ => t (emb ⟨i, c⟩)) ∈ (B i)ᶜ} := by
    have : {t : E → ℝ | ∀ i : ι, (fun c : κ => t (emb ⟨i, c⟩)) ∈ (B i)ᶜ} =
        ⋂ i : ι, (fun t : E → ℝ => fun c : κ => t (emb ⟨i, c⟩)) ⁻¹' (B i)ᶜ := by ext t; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_iff.mpr fun c => measurable_pi_apply (emb ⟨i, c⟩)) (hB i).compl
  rw [hcompl_set, measure_compl hmeas (measure_ne_top _ _), measure_univ,
    arrivalMeasure_iInter_blocks_eq emb (fun i => (B i)ᶜ) (fun i => (hB i).compl)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [measure_compl (hB i) (measure_ne_top _ _), measure_univ]

/-- Product formula for `arrivalMeasure` on the intersection of two events on disjoint embedded
coordinate subsets `emb₁ : α₁ ↪ E` and `emb₂ : α₂ ↪ E`. -/
theorem arrivalMeasure_inter_disjoint_blocks_eq {E α₁ α₂ : Type*}
    [Fintype E] [Fintype α₁] [Fintype α₂]
    (emb₁ : α₁ ↪ E) (emb₂ : α₂ ↪ E) (hdisj : ∀ a b, emb₁ a ≠ emb₂ b)
    (A₁ : Set (α₁ → ℝ)) (A₂ : Set (α₂ → ℝ)) (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :
    arrivalMeasure E {t : E → ℝ | (fun a => t (emb₁ a)) ∈ A₁ ∧ (fun b => t (emb₂ b)) ∈ A₂} =
      arrivalMeasure α₁ A₁ * arrivalMeasure α₂ A₂ := by
  let emb : α₁ ⊕ α₂ ↪ E :=
    ⟨Sum.elim emb₁ emb₂, by
      intro x y h
      cases x <;> cases y
      · exact congr_arg Sum.inl (emb₁.injective h)
      · exact absurd h (hdisj _ _)
      · exact absurd h.symm (hdisj _ _)
      · exact congr_arg Sum.inr (emb₂.injective h)⟩
  have hmp1 := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : E => TauCeti.Probability.uniformMeasure 0 1) emb
  have hmp2 := measurePreserving_sumPiEquivProdPi
    (fun _ : α₁ ⊕ α₂ => TauCeti.Probability.uniformMeasure 0 1)
  have hmp := hmp2.comp hmp1
  have hpre :
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : α₁ ⊕ α₂ => ℝ) ∘
        fun (t : E → ℝ) (s : α₁ ⊕ α₂) => t (emb s)) ⁻¹' (A₁ ×ˢ A₂) =
      {t : E → ℝ | (fun a => t (emb₁ a)) ∈ A₁ ∧ (fun b => t (emb₂ b)) ∈ A₂} := by
    ext t
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_prod,
      MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply, mem_ofPred_eq]
    rfl
  rw [← hpre, arrivalMeasure_eq_pi, hmp.measure_preimage (hA₁.prod hA₂).nullMeasurableSet,
    Measure.prod_prod, arrivalMeasure_eq_pi, arrivalMeasure_eq_pi]

private theorem one_sub_ofReal_pow_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 : ℝ≥0∞) - (1 - ENNReal.ofReal x) ^ m = ENNReal.ofReal (1 - (1 - x) ^ m) := by
  have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal x = ENNReal.ofReal (1 - x) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hx0]
  rw [h1, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) m)]

/-- `\label{lemma:VirtualModifiedHatGraphNotConstant2}`: the probability that there exists
`j < ⌊n / 2⌋` (0-based, matching `1 ≤ j ≤ ⌊n / 2⌋`) with `2_j, 3_j, 4_j ∈ S` is exactly
`p_n = 1 - (1 - p^3)^(n / 2)`. -/
theorem lemma_virtualModifiedHatGraphNotConstant2 (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (arrivalMeasure (ModHatEdge n)
      {t | ∃ j : Fin n, j.1 < n / 2 ∧
        ModHatEdge.e2 j ∈ sampleSet t p ∧
        ModHatEdge.e3 j ∈ sampleSet t p ∧
        ModHatEdge.e4 j ∈ sampleSet t p}).toReal =
      1 - (1 - p ^ 3) ^ (n / 2) := by
  let emb : ((_ : Fin (n / 2)) × Fin 3) ↪ ModHatEdge n :=
    ⟨fun ⟨j, c⟩ => match c with
      | ⟨0, _⟩ => .e2 ⟨j.1, by omega⟩
      | ⟨1, _⟩ => .e3 ⟨j.1, by omega⟩
      | ⟨2, _⟩ => .e4 ⟨j.1, by omega⟩,
     by
      rintro ⟨j1, c1⟩ ⟨j2, c2⟩ h
      fin_cases c1 <;> fin_cases c2 <;> dsimp only at h <;>
        first
        | (injection h with hfin; have hnat := congr_arg Fin.val hfin; dsimp at hnat
           exact Sigma.ext (Fin.ext hnat) (heq_of_eq rfl))
        | cases h⟩
  let B : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Ioo 0 p
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hB_val : arrivalMeasure (Fin 3) B = ENNReal.ofReal (p ^ 3) := by
    rw [arrivalMeasure_eq_pi, Measure.pi_pi]
    simp [uniformMeasure_zero_one_Ioo le_rfl hp1, ENNReal.ofReal_pow hp0]
  have hae : {t : ModHatEdge n → ℝ | ∃ j : Fin n, j.1 < n / 2 ∧
        ModHatEdge.e2 j ∈ sampleSet t p ∧
        ModHatEdge.e3 j ∈ sampleSet t p ∧
        ModHatEdge.e4 j ∈ sampleSet t p} =ᵐ[arrivalMeasure (ModHatEdge n)]
      {t : ModHatEdge n → ℝ | ∃ j : Fin (n / 2), (fun c : Fin 3 => t (emb ⟨j, c⟩)) ∈ B} := by
    filter_upwards [ae_injective_and_mem_Ioo (α := ModHatEdge n)] with t ht
    simp only [mem_sampleSet, B, Set.mem_pi, mem_univ, true_implies]
    constructor
    · rintro ⟨j, hj, h2, h3, h4⟩
      refine ⟨⟨j.1, hj⟩, fun c => ?_⟩
      fin_cases c
      · exact ⟨(ht.2 _).1, h2⟩
      · exact ⟨(ht.2 _).1, h3⟩
      · exact ⟨(ht.2 _).1, h4⟩
    · rintro ⟨j, hB⟩
      exact ⟨⟨j.1, by omega⟩, j.2, (hB 0).2, (hB 1).2, (hB 2).2⟩
  have hp3_le : p ^ 3 ≤ 1 := pow_le_one₀ hp0 hp1
  rw [measure_congr hae, arrivalMeasure_iUnion_blocks_eq emb (fun _ => B) (fun _ => hB_meas),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hB_val,
    one_sub_ofReal_pow_eq (by positivity) hp3_le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_one₀ (by linarith)
      (by nlinarith [pow_nonneg hp0 3])))]

/-- Single-claw event probability `p * (τ - p)^3 / 6` for `2_i ∈ (0, p)` and
`p < 1_i < 3_i < 4_i < τ`. -/
private theorem single_claw_right_measure {p τ : ℝ} (hp0 : 0 ≤ p) (hpτ : p ≤ τ) (hτ1 : τ ≤ 1) :
    arrivalMeasure (Fin 4)
      {x : Fin 4 → ℝ | x 0 ∈ Ioo 0 p ∧ x 1 ∈ Ioo p τ ∧ x 2 ∈ Ioo p τ ∧ x 3 ∈ Ioo p τ ∧
        x 1 < x 2 ∧ x 2 < x 3} =
      ENNReal.ofReal (p * (τ - p) ^ 3 / 6) := by
  let A1 : Set (Fin 1 → ℝ) := Set.univ.pi fun _ => Ioo 0 p
  let A2 : Set (Fin 3 → ℝ) := {y : Fin 3 → ℝ | (∀ c, y c ∈ Ioo p τ) ∧ StrictMono y}
  have hA1_meas : MeasurableSet A1 := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hA2_meas : MeasurableSet A2 := by
    have h1 : MeasurableSet {y : Fin 3 → ℝ | ∀ c, y c ∈ Ioo p τ} := by
      have : {y : Fin 3 → ℝ | ∀ c, y c ∈ Ioo p τ} =
          ⋂ c, (fun y : Fin 3 → ℝ => y c) ⁻¹' Ioo p τ := by ext y; simp
      rw [this]; exact MeasurableSet.iInter fun c => measurable_pi_apply c measurableSet_Ioo
    have h2 : MeasurableSet {y : Fin 3 → ℝ | StrictMono y} := by
      have : {y : Fin 3 → ℝ | StrictMono y} =
          ⋂ a : Fin 3, ⋂ b : Fin 3, ⋂ (_ : a < b), {y : Fin 3 → ℝ | y a < y b} := by
        ext y; simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h a b hab => h hab, fun h a b hab => h a b hab⟩
      rw [this]
      exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
        MeasurableSet.iInter fun _ =>
          measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
    exact h1.inter h2
  let e1 : Fin 1 ↪ Fin 4 := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  let e2 : Fin 3 ↪ Fin 4 := ⟨fun c => ⟨c.1 + 1, by omega⟩, fun a b h => Fin.ext (by
    have := Fin.mk.inj h; omega)⟩
  have hdisj : ∀ a b, e1 a ≠ e2 b := fun _ b h => by
    have hval : (0 : ℕ) = b.1 + 1 := congr_arg Fin.val h
    omega
  have hset : {x : Fin 4 → ℝ | x 0 ∈ Ioo 0 p ∧ x 1 ∈ Ioo p τ ∧ x 2 ∈ Ioo p τ ∧ x 3 ∈ Ioo p τ ∧
        x 1 < x 2 ∧ x 2 < x 3} =
      {x : Fin 4 → ℝ | (fun a => x (e1 a)) ∈ A1 ∧ (fun b => x (e2 b)) ∈ A2} := by
    ext x
    simp only [mem_ofPred_eq, A1, A2, Set.mem_pi, mem_univ, true_implies, e1, e2]
    constructor
    · rintro ⟨h0, h1, h2, h3, h12, h23⟩
      refine ⟨fun _ => h0, fun c => by fin_cases c <;> assumption, fun a b hab => ?_⟩
      fin_cases a <;> fin_cases b
      · exact absurd hab (by decide)
      · exact h12
      · exact lt_trans h12 h23
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact h23
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
    · rintro ⟨h0, hI, hsm⟩
      exact ⟨h0 0, hI 0, hI 1, hI 2, hsm (by decide : (0 : Fin 3) < 1),
        hsm (by decide : (1 : Fin 3) < 2)⟩
  rw [hset, arrivalMeasure_inter_disjoint_blocks_eq e1 e2 hdisj A1 A2 hA1_meas hA2_meas]
  have h1 : arrivalMeasure (Fin 1) A1 = ENNReal.ofReal p := by
    rw [arrivalMeasure_eq_pi, Measure.pi_pi]
    simp [uniformMeasure_zero_one_Ioo le_rfl (le_trans hpτ hτ1)]
  have h2 : arrivalMeasure (Fin 3) A2 = ENNReal.ofReal ((τ - p) ^ 3 / 6) := by
    have hs := simplex_measure_eq (ι := Fin 3) (finCongr (Fintype.card_fin 3)) hp0 hpτ hτ1
    have hA2_eq : {x : Fin 3 → ℝ | (∀ c, x c ∈ Ioo p τ) ∧
        StrictMono (x ∘ finCongr (Fintype.card_fin 3))} = A2 := by
      ext x
      simp only [mem_ofPred_eq, A2, and_congr_right_iff]
      intro _
      constructor
      · intro h a b hab
        have := h (show (finCongr (Fintype.card_fin 3)).symm a <
          (finCongr (Fintype.card_fin 3)).symm b from hab)
        simpa [Function.comp] using this
      · intro h a b hab
        exact h (show finCongr (Fintype.card_fin 3) a <
          finCongr (Fintype.card_fin 3) b from hab)
    rw [hA2_eq] at hs
    rw [hs]; norm_num
  rw [h1, h2, ← ENNReal.ofReal_mul hp0]
  congr 1; ring

/-- Sharp repaired `\label{lemma:VirtualModifiedHatGraphNotConstant3}`: conditioned on
`t(e_∞) = τ ∈ (p, 1)`, the probability over the remaining edges `{e // e ≠ e_∞}` that there exists
`i` with `⌊n / 2⌋ ≤ i` (0-based, matching `i > ⌊n / 2⌋`) such that `2_i ∈ S` and
`p < t(1_i) < t(3_i) < t(4_i) < τ` is exactly `1 - (1 - p(τ - p)^3 / 6)^(n - n / 2)`
(and hence at least `1 - (1 - p(τ - p)^3 / 6)^(n / 2)`). -/
theorem lemma_virtualModifiedHatGraphNotConstant3 (n : ℕ) {p τ : ℝ}
    (hp0 : 0 ≤ p) (hpτ : p ≤ τ) (hτ1 : τ ≤ 1) :
    (arrivalMeasure {e : ModHatEdge n // e ≠ .eInfty}
      {x | ∃ i : Fin n, n / 2 ≤ i.1 ∧
        x ⟨.e2 i, by simp⟩ < p ∧
        p < x ⟨.e1 i, by simp⟩ ∧ x ⟨.e1 i, by simp⟩ < x ⟨.e3 i, by simp⟩ ∧
        x ⟨.e3 i, by simp⟩ < x ⟨.e4 i, by simp⟩ ∧ x ⟨.e4 i, by simp⟩ < τ}).toReal =
      1 - (1 - p * (τ - p) ^ 3 / 6) ^ (n - n / 2) := by
  let β := {e : ModHatEdge n // e ≠ .eInfty}
  let emb : ((_ : Fin (n - n / 2)) × Fin 4) ↪ β :=
    ⟨fun ⟨i, c⟩ => match c with
      | ⟨0, _⟩ => ⟨.e2 ⟨n / 2 + i.1, by omega⟩, by simp⟩
      | ⟨1, _⟩ => ⟨.e1 ⟨n / 2 + i.1, by omega⟩, by simp⟩
      | ⟨2, _⟩ => ⟨.e3 ⟨n / 2 + i.1, by omega⟩, by simp⟩
      | ⟨3, _⟩ => ⟨.e4 ⟨n / 2 + i.1, by omega⟩, by simp⟩,
     by
      rintro ⟨i1, c1⟩ ⟨i2, c2⟩ h
      have hv := congr_arg Subtype.val h
      fin_cases c1 <;> fin_cases c2 <;> dsimp only at hv <;>
        first
        | (injection hv with hfin; have hnat := congr_arg Fin.val hfin; dsimp at hnat
           have hi : i1 = i2 := Fin.ext (by omega)
           exact Sigma.ext hi (heq_of_eq rfl))
        | cases hv⟩
  let B : Set (Fin 4 → ℝ) :=
    {x | x 0 ∈ Ioo 0 p ∧ x 1 ∈ Ioo p τ ∧ x 2 ∈ Ioo p τ ∧ x 3 ∈ Ioo p τ ∧
      x 1 < x 2 ∧ x 2 < x 3}
  have hB_meas : MeasurableSet B := by
    have h0 : MeasurableSet {x : Fin 4 → ℝ | x 0 ∈ Ioo 0 p} :=
      measurable_pi_apply (0 : Fin 4) measurableSet_Ioo
    have h1 : MeasurableSet {x : Fin 4 → ℝ | x 1 ∈ Ioo p τ} :=
      measurable_pi_apply (1 : Fin 4) measurableSet_Ioo
    have h2 : MeasurableSet {x : Fin 4 → ℝ | x 2 ∈ Ioo p τ} :=
      measurable_pi_apply (2 : Fin 4) measurableSet_Ioo
    have h3 : MeasurableSet {x : Fin 4 → ℝ | x 3 ∈ Ioo p τ} :=
      measurable_pi_apply (3 : Fin 4) measurableSet_Ioo
    have h12 : MeasurableSet {x : Fin 4 → ℝ | x 1 < x 2} :=
      measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 2)
    have h23 : MeasurableSet {x : Fin 4 → ℝ | x 2 < x 3} :=
      measurableSet_lt (measurable_pi_apply 2) (measurable_pi_apply 3)
    have heq : B = (({x | x 0 ∈ Ioo 0 p} ∩ {x | x 1 ∈ Ioo p τ}) ∩
        ({x | x 2 ∈ Ioo p τ} ∩ {x | x 3 ∈ Ioo p τ})) ∩
        ({x | x 1 < x 2} ∩ {x | x 2 < x 3}) := by ext x; simp [B, and_assoc]
    rw [heq]; exact ((h0.inter h1).inter (h2.inter h3)).inter (h12.inter h23)
  have hae : {x : β → ℝ | ∃ i : Fin n, n / 2 ≤ i.1 ∧
        x ⟨.e2 i, by simp⟩ < p ∧
        p < x ⟨.e1 i, by simp⟩ ∧ x ⟨.e1 i, by simp⟩ < x ⟨.e3 i, by simp⟩ ∧
        x ⟨.e3 i, by simp⟩ < x ⟨.e4 i, by simp⟩ ∧ x ⟨.e4 i, by simp⟩ < τ} =ᵐ[arrivalMeasure β]
      {x : β → ℝ | ∃ i : Fin (n - n / 2), (fun c : Fin 4 => x (emb ⟨i, c⟩)) ∈ B} := by
    filter_upwards [ae_injective_and_mem_Ioo (α := β)] with x hx
    simp only [mem_ofPred_eq, B]
    constructor
    · rintro ⟨i, hi, h2, h1, h13, h34, h4⟩
      refine ⟨⟨i.1 - n / 2, by omega⟩, ?_⟩
      have hidx : (⟨n / 2 + (i.1 - n / 2), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      have h0' : emb ⟨⟨i.1 - n / 2, by omega⟩, 0⟩ = ⟨.e2 i, by simp⟩ :=
        Subtype.ext (congr_arg ModHatEdge.e2 hidx)
      have h1' : emb ⟨⟨i.1 - n / 2, by omega⟩, 1⟩ = ⟨.e1 i, by simp⟩ :=
        Subtype.ext (congr_arg ModHatEdge.e1 hidx)
      have h2' : emb ⟨⟨i.1 - n / 2, by omega⟩, 2⟩ = ⟨.e3 i, by simp⟩ :=
        Subtype.ext (congr_arg ModHatEdge.e3 hidx)
      have h3' : emb ⟨⟨i.1 - n / 2, by omega⟩, 3⟩ = ⟨.e4 i, by simp⟩ :=
        Subtype.ext (congr_arg ModHatEdge.e4 hidx)
      rw [h0', h1', h2', h3']
      exact ⟨⟨(hx.2 _).1, h2⟩, ⟨h1, lt_trans h13 (lt_trans h34 h4)⟩,
        ⟨lt_trans h1 h13, lt_trans h34 h4⟩, ⟨lt_trans h1 (lt_trans h13 h34), h4⟩, h13, h34⟩
    · rintro ⟨i, h0, h1, _, h3, h12, h23⟩
      exact ⟨⟨n / 2 + i.1, by omega⟩, Nat.le_add_right _ _, h0.2, h1.1, h12, h23, h3.2⟩
  have hq0 : 0 ≤ p * (τ - p) ^ 3 / 6 := by
    have : 0 ≤ τ - p := sub_nonneg.mpr hpτ; positivity
  have hq1 : p * (τ - p) ^ 3 / 6 ≤ 1 := by
    have h1 : τ - p ≤ 1 := by linarith
    have h2 : (τ - p) ^ 3 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hpτ) h1
    have h3 : p ≤ 1 := le_trans hpτ hτ1
    nlinarith [pow_nonneg (sub_nonneg.mpr hpτ) 3]
  rw [measure_congr hae, arrivalMeasure_iUnion_blocks_eq emb (fun _ => B) (fun _ => hB_meas),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    single_claw_right_measure hp0 hpτ hτ1,
    one_sub_ofReal_pow_eq hq0 hq1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))]

/-- Counterexample for odd `n` (`n = 1`) to the literal exponent `⌊n / 2⌋` in
`\label{lemma:VirtualModifiedHatGraphNotConstant3}`: for `n = 1` and `0 < p < τ ≤ 1`,
`1 - (1 - p(τ - p)^3 / 6)^(1 / 2) = 0`, whereas the exact probability is `p(τ - p)^3 / 6 > 0`. -/
theorem counterexample_virtualModifiedHatGraphNotConstant3_odd {p τ : ℝ}
    (hp0 : 0 < p) (hpτ : p < τ) (hτ1 : τ ≤ 1) :
    let exactProb :=
      (arrivalMeasure {e : ModHatEdge 1 // e ≠ .eInfty}
        {x | ∃ i : Fin 1, 1 / 2 ≤ i.1 ∧
          x ⟨.e2 i, by simp⟩ < p ∧
          p < x ⟨.e1 i, by simp⟩ ∧ x ⟨.e1 i, by simp⟩ < x ⟨.e3 i, by simp⟩ ∧
          x ⟨.e3 i, by simp⟩ < x ⟨.e4 i, by simp⟩ ∧ x ⟨.e4 i, by simp⟩ < τ}).toReal
    exactProb = p * (τ - p) ^ 3 / 6 ∧
      1 - (1 - p * (τ - p) ^ 3 / 6) ^ (1 / 2) < exactProb := by
  have hex := lemma_virtualModifiedHatGraphNotConstant3 1 (le_of_lt hp0) (le_of_lt hpτ) hτ1
  have hpos : 0 < p * (τ - p) ^ 3 / 6 := by
    have : 0 < τ - p := sub_pos.mpr hpτ; positivity
  norm_num at hex ⊢
  exact ⟨hex, by linarith⟩

/-- Section 4.4 Lemma (L670–672): for `0 < p ≤ 1` and `τ ∈ (p, 1]`, both `p_n` and `q_{n, τ}`
converge to `1` as `n → ∞`. -/
theorem lemma_virtualModifiedHatGraph_tendsto_one {p τ : ℝ}
    (hp0 : 0 < p) (hpτ : p < τ) (hτ1 : τ ≤ 1) :
    Tendsto (fun n : ℕ => 1 - (1 - p ^ 3) ^ (n / 2)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => 1 - (1 - p * (τ - p) ^ 3 / 6) ^ (n - n / 2)) atTop (𝓝 1) := by
  have hp1 : p ≤ 1 := le_of_lt (lt_of_lt_of_le hpτ hτ1)
  have hp3_le : p ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hp0) hp1
  have h1 : Tendsto (fun m : ℕ => (1 - p ^ 3) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by nlinarith [pow_pos hp0 3])
  have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩
  have hsub : Tendsto (fun n : ℕ => n - n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩
  have hq_pos : 0 < p * (τ - p) ^ 3 / 6 := by
    have : 0 < τ - p := sub_pos.mpr hpτ; positivity
  have hq_le : p * (τ - p) ^ 3 / 6 ≤ 1 := by
    have htp : τ - p ≤ 1 := by linarith
    have : (τ - p) ^ 3 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (le_of_lt hpτ)) htp
    nlinarith [pow_nonneg (sub_nonneg.mpr (le_of_lt hpτ)) 3]
  have h2 : Tendsto (fun m : ℕ => (1 - p * (τ - p) ^ 3 / 6) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  constructor
  · simpa using (tendsto_const_nhds.sub (h1.comp hdiv))
  · simpa using (tendsto_const_nhds.sub (h2.comp hsub))

end ModHatProbability

/-! ### Section 4.4 Main Theorem: Virtual Algorithm Fails on Modified Hat Graph -/

section ModHatMainTheorem

/-- Bound 1 (paper's `p_n q_{n, t}` argument): for every `n`, `p ∈ [0, 1]`, and `δ > 0`,
`Pr[e_∞ ∈ A] ≤ δ + (1 - p^3)^(n / 2) + (1 - p δ^3 / 6)^(n - n / 2)`. -/
private theorem modHat_accept_le_of_large_p (n : ℕ) {v : ModHatEdge n → ℝ}
    (hv : IsModHatWeight n v) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (arrivalMeasure (ModHatEdge n)
      {t | ModHatEdge.eInfty ∈
        (virtualAlgo (modHatMatroid n) v p hp0 hp1).accepted t}).toReal ≤
      δ + (1 - p ^ 3) ^ (n / 2) + (1 - p * δ ^ 3 / 6) ^ (n - n / 2) := by
  set alg := virtualAlgo (modHatMatroid n) v p hp0 hp1
  let β := {e : ModHatEdge n // e ≠ .eInfty}
  let splitEquiv : (ModHatEdge n → ℝ) ≃ ℝ × (β → ℝ) :=
    Equiv.piSplitAt (ModHatEdge.eInfty : ModHatEdge n) (fun _ => ℝ)
  have hsplit_symm : ∀ (τ : ℝ) (x : β → ℝ) (e : ModHatEdge n),
      splitEquiv.symm (τ, x) e = if h : e = .eInfty then τ else x ⟨e, h⟩ := by
    intro τ x e
    change (if h : e = .eInfty then h.symm.rec τ else x ⟨e, h⟩) =
      if h : e = .eInfty then τ else x ⟨e, h⟩
    by_cases h : e = .eInfty
    · subst h; rfl
    · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
  have hsplit_symm_meas : Measurable splitEquiv.symm := by
    refine measurable_pi_iff.mpr fun e => ?_
    have heq : (fun q : ℝ × (β → ℝ) => splitEquiv.symm q e) =
        fun q => if h : e = .eInfty then q.1 else q.2 ⟨e, h⟩ := by
      ext ⟨τ, x⟩; exact hsplit_symm τ x e
    rw [heq]
    by_cases h : e = .eInfty
    · have h1 : (fun q : ℝ × (β → ℝ) => if h' : e = .eInfty then q.1 else q.2 ⟨e, h'⟩) =
          fun q => q.1 := by ext q; exact dite_eq_left_iff.mpr (fun h' => absurd h h')
      rw [h1]; exact measurable_fst
    · have h2 : (fun q : ℝ × (β → ℝ) => if h' : e = .eInfty then q.1 else q.2 ⟨e, h'⟩) =
          fun q => q.2 ⟨e, h⟩ := by ext q; exact dite_eq_right_of_eq_false (eq_false h)
      rw [h2]; exact (measurable_pi_apply (⟨e, h⟩ : β)).comp measurable_snd
  have hmp_split : MeasurePreserving splitEquiv (arrivalMeasure (ModHatEdge n))
      ((TauCeti.Probability.uniformMeasure 0 1).prod (arrivalMeasure β)) := by
    rw [arrivalMeasure_eq_pi, arrivalMeasure_eq_pi]
    exact TauCeti.measurePreserving_piSplitAt
      (fun _ : ModHatEdge n => TauCeti.Probability.uniformMeasure 0 1) .eInfty
  let S_acc : Set (ModHatEdge n → ℝ) := {t | ModHatEdge.eInfty ∈ alg.accepted t}
  have hS_meas : MeasurableSet S_acc := alg.measurable_accepted .eInfty
  have hmeas_pre : MeasurableSet (splitEquiv.symm ⁻¹' S_acc) := hsplit_symm_meas hS_meas
  have hton : arrivalMeasure (ModHatEdge n) S_acc =
      ∫⁻ τ, arrivalMeasure β {x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc}
        ∂TauCeti.Probability.uniformMeasure 0 1 := by
    have hpre : splitEquiv ⁻¹' (splitEquiv.symm ⁻¹' S_acc) = S_acc := by ext t; simp
    have heq : arrivalMeasure (ModHatEdge n) S_acc =
        ((TauCeti.Probability.uniformMeasure 0 1).prod (arrivalMeasure β))
          (splitEquiv.symm ⁻¹' S_acc) := by
      conv_lhs => rw [← hpre]
      exact hmp_split.measure_preimage hmeas_pre.nullMeasurableSet
    rw [heq, Measure.prod_apply hmeas_pre]; rfl
  have hp3_le : p ^ 3 ≤ 1 := pow_le_one₀ hp0 hp1
  have hδ3_le : δ ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
  -- Slice bound for `τ ∈ (p + δ, 1)`:
  have hslice_hi : ∀ τ ∈ Ioo (p + δ) 1,
      arrivalMeasure β {x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc} ≤
        ENNReal.ofReal ((1 - p ^ 3) ^ (n / 2)) +
          ENNReal.ofReal ((1 - p * δ ^ 3 / 6) ^ (n - n / 2)) := by
    intro τ hτ
    have hpτ : p ≤ τ := by linarith [hτ.1]
    have hτ1 : τ ≤ 1 := le_of_lt hτ.2
    let E_L : Set (β → ℝ) := {x | ∃ j : Fin n, j.1 < n / 2 ∧
      x ⟨.e2 j, by simp⟩ < p ∧ x ⟨.e3 j, by simp⟩ < p ∧ x ⟨.e4 j, by simp⟩ < p}
    let E_R : Set (β → ℝ) := {x | ∃ i : Fin n, n / 2 ≤ i.1 ∧
      x ⟨.e2 i, by simp⟩ < p ∧ p < x ⟨.e1 i, by simp⟩ ∧
      x ⟨.e1 i, by simp⟩ < x ⟨.e3 i, by simp⟩ ∧
      x ⟨.e3 i, by simp⟩ < x ⟨.e4 i, by simp⟩ ∧ x ⟨.e4 i, by simp⟩ < τ}
    have hdisj_acc : {x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc} ∩
        {x : β → ℝ | Function.Injective x ∧ ∀ b : β, x b ≠ τ} ⊆ (E_Lᶜ ∪ E_Rᶜ) := by
      intro x ⟨hacc, hxinj, hxne⟩
      by_contra hnot
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
      rcases hnot with ⟨⟨j, hj, h2j, h3j, h4j⟩, ⟨i, hi, h2i, h1i, h13, h34, h4i⟩⟩
      let full := splitEquiv.symm (τ, x)
      have hfull_e : full .eInfty = τ := by simp [full, hsplit_symm]
      have hfull_b : ∀ b : β, full b.1 = x b := fun b => by simp [full, hsplit_symm, b.2]
      have hfull_inj : Function.Injective full := by
        intro e₁ e₂ heq
        by_cases h1 : e₁ = .eInfty <;> by_cases h2 : e₂ = .eInfty
        · exact h1.trans h2.symm
        · subst h1
          have := hfull_b ⟨e₂, h2⟩
          rw [hfull_e] at heq
          exact absurd (this.symm.trans heq.symm) (hxne ⟨e₂, h2⟩)
        · subst h2
          have := hfull_b ⟨e₁, h1⟩
          rw [hfull_e] at heq
          exact absurd (this.symm.trans heq) (hxne ⟨e₁, h1⟩)
        · exact congr_arg Subtype.val (hxinj ((hfull_b ⟨e₁, h1⟩).symm.trans
            (heq.trans (hfull_b ⟨e₂, h2⟩))))
      have hji : j < i := Fin.lt_def.mpr (by omega)
      have hf2i : full (.e2 i) = x ⟨.e2 i, by simp⟩ := hfull_b ⟨.e2 i, by simp⟩
      have hf1i : full (.e1 i) = x ⟨.e1 i, by simp⟩ := hfull_b ⟨.e1 i, by simp⟩
      have hf3i : full (.e3 i) = x ⟨.e3 i, by simp⟩ := hfull_b ⟨.e3 i, by simp⟩
      have hf4i : full (.e4 i) = x ⟨.e4 i, by simp⟩ := hfull_b ⟨.e4 i, by simp⟩
      have hf2j : full (.e2 j) = x ⟨.e2 j, by simp⟩ := hfull_b ⟨.e2 j, by simp⟩
      have hf3j : full (.e3 j) = x ⟨.e3 j, by simp⟩ := hfull_b ⟨.e3 j, by simp⟩
      have hf4j : full (.e4 j) = x ⟨.e4 j, by simp⟩ := hfull_b ⟨.e4 j, by simp⟩
      have hrej := (lemma_virtualModifiedHatGraphNotConstant1 hv hp0 hp1 hfull_inj hji
        (mem_sampleSet.mpr (by rwa [hf2i]))
        (le_of_lt (by rwa [hf1i]))
        (by rwa [hf1i, hf3i])
        (by rwa [hf3i, hf4i])
        (by rwa [hf4i, hfull_e])
        (mem_sampleSet.mpr (by rwa [hf2j]))
        (mem_sampleSet.mpr (by rwa [hf3j]))
        (mem_sampleSet.mpr (by rwa [hf4j]))).2.2
      exact hrej hacc
    have hae_miss : ∀ᵐ x ∂arrivalMeasure β, Function.Injective x ∧ ∀ b : β, x b ≠ τ := by
      have hmiss_each : ∀ b : β, ∀ᵐ x ∂arrivalMeasure β, x b ≠ τ := by
        intro b
        rw [ae_iff]
        have hzero : arrivalMeasure β {x : β → ℝ | x b = τ} = 0 := by
          have hpre : (fun x : β → ℝ => x b) ⁻¹' {τ} = {x : β → ℝ | x b = τ} := rfl
          have hmp := measurePreserving_eval
            (fun _ : β => TauCeti.Probability.uniformMeasure 0 1) b
          rw [← hpre, arrivalMeasure_eq_pi,
            hmp.measure_preimage (measurableSet_singleton τ).nullMeasurableSet,
            uniformMeasure_zero_one_singleton]
        simpa [not_not] using hzero
      have hmiss_all : ∀ᵐ x ∂arrivalMeasure β, ∀ b : β, x b ≠ τ :=
        ae_all_iff.mpr hmiss_each
      filter_upwards [ae_injective_and_mem_Ioo (α := β), hmiss_all] with x hx1 hx2
      exact ⟨hx1.1, hx2⟩
    have hae_sub : {x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc} =ᵐ[arrivalMeasure β]
        ({x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc} ∩
          {x : β → ℝ | Function.Injective x ∧ ∀ b : β, x b ≠ τ}) := by
      filter_upwards [hae_miss] with x hx
      exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
    have hELc : arrivalMeasure β E_Lᶜ = ENNReal.ofReal ((1 - p ^ 3) ^ (n / 2)) := by
      let embL : ((_ : Fin (n / 2)) × Fin 3) ↪ β :=
        ⟨fun ⟨j, c⟩ => match c with
          | ⟨0, _⟩ => ⟨.e2 ⟨j.1, by omega⟩, by simp⟩
          | ⟨1, _⟩ => ⟨.e3 ⟨j.1, by omega⟩, by simp⟩
          | ⟨2, _⟩ => ⟨.e4 ⟨j.1, by omega⟩, by simp⟩,
         by
          rintro ⟨j1, c1⟩ ⟨j2, c2⟩ h
          have hv := congr_arg Subtype.val h
          fin_cases c1 <;> fin_cases c2 <;> dsimp only at hv <;>
            first
            | (injection hv with hfin; have hnat := congr_arg Fin.val hfin; dsimp at hnat
               exact Sigma.ext (Fin.ext hnat) (heq_of_eq rfl))
            | cases hv⟩
      let BL : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Ioo 0 p
      have hBL_meas : MeasurableSet BL := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
      have hBL_val : arrivalMeasure (Fin 3) BL = ENNReal.ofReal (p ^ 3) := by
        rw [arrivalMeasure_eq_pi, Measure.pi_pi]
        simp [uniformMeasure_zero_one_Ioo le_rfl hp1, ENNReal.ofReal_pow hp0]
      have haeL : E_Lᶜ =ᵐ[arrivalMeasure β]
          {x : β → ℝ | ∀ j : Fin (n / 2), (fun c : Fin 3 => x (embL ⟨j, c⟩)) ∈ BLᶜ} := by
        filter_upwards [ae_injective_and_mem_Ioo (α := β)] with x hx
        simp only [mem_compl_iff, E_L, mem_ofPred_eq, BL, Set.mem_pi, mem_univ, true_implies]
        constructor
        · intro hno j hB
          exact hno ⟨⟨j.1, by omega⟩, j.2, (hB 0).2, (hB 1).2, (hB 2).2⟩
        · rintro hno ⟨j, hj, h2, h3, h4⟩
          apply hno ⟨j.1, hj⟩
          intro c; fin_cases c
          · exact ⟨(hx.2 _).1, h2⟩
          · exact ⟨(hx.2 _).1, h3⟩
          · exact ⟨(hx.2 _).1, h4⟩
      rw [measure_congr haeL, arrivalMeasure_iInter_blocks_eq embL (fun _ => BLᶜ)
        (fun _ => hBL_meas.compl), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        measure_compl hBL_meas (measure_ne_top _ _), measure_univ, hBL_val,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
        ← ENNReal.ofReal_pow (by linarith)]
    have hERc :
        arrivalMeasure β E_Rᶜ ≤ ENNReal.ofReal ((1 - p * δ ^ 3 / 6) ^ (n - n / 2)) := by
      have hER_meas : MeasurableSet E_R := by
        have : E_R = ⋃ i : Fin n, ⋃ (_ : n / 2 ≤ i.1),
            ({x : β → ℝ | x ⟨.e2 i, by simp⟩ < p} ∩ {x | p < x ⟨.e1 i, by simp⟩}) ∩
            (({x | x ⟨.e1 i, by simp⟩ < x ⟨.e3 i, by simp⟩} ∩
              {x | x ⟨.e3 i, by simp⟩ < x ⟨.e4 i, by simp⟩}) ∩
              {x | x ⟨.e4 i, by simp⟩ < τ}) := by
          ext x
          simp only [E_R, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
          constructor
          · rintro ⟨i, hi, h2, h1, h13, h34, h4⟩
            exact ⟨i, hi, ⟨h2, h1⟩, ⟨h13, h34⟩, h4⟩
          · rintro ⟨i, hi, ⟨h2, h1⟩, ⟨h13, h34⟩, h4⟩
            exact ⟨i, hi, h2, h1, h13, h34, h4⟩
        rw [this]
        exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
          ((measurableSet_lt (measurable_pi_apply (⟨.e2 i, by simp⟩ : β)) measurable_const).inter
            (measurableSet_lt measurable_const (measurable_pi_apply (⟨.e1 i, by simp⟩ : β)))).inter
          (((measurableSet_lt (measurable_pi_apply (⟨.e1 i, by simp⟩ : β))
              (measurable_pi_apply (⟨.e3 i, by simp⟩ : β))).inter
            (measurableSet_lt (measurable_pi_apply (⟨.e3 i, by simp⟩ : β))
              (measurable_pi_apply (⟨.e4 i, by simp⟩ : β)))).inter
            (measurableSet_lt (measurable_pi_apply (⟨.e4 i, by simp⟩ : β)) measurable_const))
      have hER_toReal := lemma_virtualModifiedHatGraphNotConstant3 n hp0 hpτ hτ1
      have hER_eq : arrivalMeasure β E_R =
          ENNReal.ofReal (1 - (1 - p * (τ - p) ^ 3 / 6) ^ (n - n / 2)) := by
        rw [← hER_toReal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have htp_pow_le : (τ - p) ^ 3 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hpτ) (by linarith)
      have htp_pow_nn : 0 ≤ (τ - p) ^ 3 := pow_nonneg (sub_nonneg.mpr hpτ) 3
      have h1_sub_nn : 0 ≤ 1 - (1 - p * (τ - p) ^ 3 / 6) ^ (n - n / 2) :=
        sub_nonneg.mpr (pow_le_one₀ (by nlinarith) (by nlinarith))
      rw [measure_compl hER_meas (measure_ne_top _ _), measure_univ, hER_eq, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 h1_sub_nn]
      simp only [sub_sub_cancel]
      apply ENNReal.ofReal_le_ofReal
      have hδ_le : δ ≤ τ - p := by linarith [hτ.1]
      have hδ_pow : δ ^ 3 ≤ (τ - p) ^ 3 := pow_le_pow_left₀ (le_of_lt hδ0) hδ_le 3
      exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) _
    calc arrivalMeasure β {x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc}
      _ = arrivalMeasure β ({x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc} ∩
            {x : β → ℝ | Function.Injective x ∧ ∀ b : β, x b ≠ τ}) := measure_congr hae_sub
      _ ≤ arrivalMeasure β (E_Lᶜ ∪ E_Rᶜ) := measure_mono hdisj_acc
      _ ≤ arrivalMeasure β E_Lᶜ + arrivalMeasure β E_Rᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal ((1 - p ^ 3) ^ (n / 2)) +
            ENNReal.ofReal ((1 - p * δ ^ 3 / 6) ^ (n - n / 2)) :=
          add_le_add (le_of_eq hELc) hERc
  have hslice_lo : ∀ τ ∈ Ioo (0 : ℝ) p,
      arrivalMeasure β {x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc} = 0 := by
    intro τ hτ
    have hempty : {x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, S_acc, mem_empty_iff_false, iff_false]
      exact alg.notMem_accepted_of_lt _ .eInfty (by simp [alg, hsplit_symm, hτ.2])
    rw [hempty, measure_empty]
  have hbound_int : arrivalMeasure (ModHatEdge n) S_acc ≤
      ENNReal.ofReal (δ + (1 - p ^ 3) ^ (n / 2) + (1 - p * δ ^ 3 / 6) ^ (n - n / 2)) := by
    rw [hton]
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let g : ℝ → ℝ≥0∞ := fun τ => arrivalMeasure β {x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc}
    have hsplit_ae : ∫⁻ τ, g τ ∂μ =
        (∫⁻ τ in Ioo (0 : ℝ) p, g τ ∂μ) +
        (∫⁻ τ in Ioo p (min 1 (p + δ)), g τ ∂μ) +
        (∫⁻ τ in Ioo (min 1 (p + δ)) 1, g τ ∂μ) := by
      have hU : Ioo (0 : ℝ) 1 =ᵐ[μ]
          ((Ioo (0 : ℝ) p ∪ Ioo p (min 1 (p + δ))) ∪ Ioo (min 1 (p + δ)) 1) := by
        have hdiff : ((Ioo (0 : ℝ) 1) \
            ((Ioo (0 : ℝ) p ∪ Ioo p (min 1 (p + δ))) ∪ Ioo (min 1 (p + δ)) 1)) ⊆
            {p, min 1 (p + δ)} := by
          intro τ ⟨hτ, hnot⟩
          simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hnot
          simp only [mem_insert_iff, mem_singleton_iff]
          by_cases h1 : τ = p
          · exact Or.inl h1
          · right
            rcases lt_or_gt_of_ne h1 with hlt | hgt
            · exact absurd hlt (not_lt.mpr (hnot.1.1 hτ.1))
            · have hle : min 1 (p + δ) ≤ τ := hnot.1.2 hgt
              have hge : τ ≤ min 1 (p + δ) := by
                by_contra hlt2
                exact not_lt.mpr (hnot.2 (not_le.mp hlt2)) hτ.2
              exact le_antisymm hge hle
        have hnull : μ ((Ioo (0 : ℝ) 1) \
            ((Ioo (0 : ℝ) p ∪ Ioo p (min 1 (p + δ))) ∪ Ioo (min 1 (p + δ)) 1)) = 0 := by
          refine measure_mono_null hdiff ?_
          have hpt : ∀ c : ℝ, μ {c} = 0 := uniformMeasure_zero_one_singleton
          rw [Set.insert_eq]
          exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by simp [hpt]))
        have hsub : ((Ioo (0 : ℝ) p ∪ Ioo p (min 1 (p + δ))) ∪ Ioo (min 1 (p + δ)) 1) ⊆
            Ioo (0 : ℝ) 1 := by
          rintro τ ((h | h) | h)
          · exact ⟨h.1, lt_of_lt_of_le h.2 hp1⟩
          · exact ⟨lt_of_le_of_lt hp0 h.1, lt_of_lt_of_le h.2 (min_le_left _ _)⟩
          · exact ⟨lt_of_le_of_lt (le_min zero_le_one (by linarith)) h.1, h.2⟩
        exact ae_eq_set.mpr ⟨hnull, by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
      have hIoo_univ : μ (Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [measure_compl measurableSet_Ioo (measure_ne_top _ _), measure_univ,
          uniformMeasure_zero_one_Ioo le_rfl le_rfl]; simp
      have h1 : ∫⁻ τ, g τ ∂μ = ∫⁻ τ in Ioo (0 : ℝ) 1, g τ ∂μ := by
        rw [← setLIntegral_univ, setLIntegral_congr (ae_eq_univ.mpr hIoo_univ).symm]
      rw [h1, setLIntegral_congr hU]
      have hd1 : Disjoint (Ioo (0 : ℝ) p) (Ioo p (min 1 (p + δ))) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (le_of_lt h1.2) h2.1
      have hd2 : Disjoint (Ioo (0 : ℝ) p ∪ Ioo p (min 1 (p + δ))) (Ioo (min 1 (p + δ)) 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 => by
          rcases h1 with h1 | h1
          · have hp_le_min : p ≤ min 1 (p + δ) := le_min hp1 (by linarith)
            linarith [h1.2, h2.1]
          · linarith [h1.2, h2.1]
      rw [lintegral_union measurableSet_Ioo hd2, lintegral_union measurableSet_Ioo hd1]
    rw [hsplit_ae]
    have hI1 : ∫⁻ τ in Ioo (0 : ℝ) p, g τ ∂μ = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioo hslice_lo]
      simp
    have hI2 : ∫⁻ τ in Ioo p (min 1 (p + δ)), g τ ∂μ ≤ ENNReal.ofReal δ := by
      calc ∫⁻ τ in Ioo p (min 1 (p + δ)), g τ ∂μ
        _ ≤ ∫⁻ _ in Ioo p (min 1 (p + δ)), (1 : ℝ≥0∞) ∂μ :=
            setLIntegral_mono' measurableSet_Ioo fun τ _ =>
              (measure_mono (subset_univ _)).trans (by rw [measure_univ])
        _ = μ (Ioo p (min 1 (p + δ))) := by simp
        _ = ENNReal.ofReal (min 1 (p + δ) - p) :=
            uniformMeasure_zero_one_Ioo hp0 (min_le_left _ _)
        _ ≤ ENNReal.ofReal δ :=
            ENNReal.ofReal_le_ofReal (by linarith [min_le_right (1 : ℝ) (p + δ)])
    have hI3 : ∫⁻ τ in Ioo (min 1 (p + δ)) 1, g τ ∂μ ≤
        ENNReal.ofReal ((1 - p ^ 3) ^ (n / 2)) +
          ENNReal.ofReal ((1 - p * δ ^ 3 / 6) ^ (n - n / 2)) := by
      let C := ENNReal.ofReal ((1 - p ^ 3) ^ (n / 2)) +
        ENNReal.ofReal ((1 - p * δ ^ 3 / 6) ^ (n - n / 2))
      calc ∫⁻ τ in Ioo (min 1 (p + δ)) 1, g τ ∂μ
        _ ≤ ∫⁻ _ in Ioo (min 1 (p + δ)) 1, C ∂μ := by
            refine setLIntegral_mono' measurableSet_Ioo fun τ hτ => ?_
            have hlt : p + δ < τ := by
              by_cases h1 : 1 ≤ p + δ
              · rw [min_eq_left h1] at hτ; linarith [hτ.1, hτ.2]
              · rw [min_eq_right (le_of_lt (not_le.mp h1))] at hτ; exact hτ.1
            exact hslice_hi τ ⟨hlt, hτ.2⟩
        _ = C * μ (Ioo (min 1 (p + δ)) 1) := by simp
        _ ≤ C * 1 := by
            gcongr
            exact (measure_mono (subset_univ _)).trans (by rw [measure_univ])
        _ = C := mul_one C
    have hnn1 : 0 ≤ (1 - p ^ 3) ^ (n / 2) := pow_nonneg (by linarith) _
    have hnn2 : 0 ≤ (1 - p * δ ^ 3 / 6) ^ (n - n / 2) :=
      pow_nonneg (by nlinarith [pow_nonneg (le_of_lt hδ0) 3]) _
    rw [hI1, zero_add]
    calc (∫⁻ τ in Ioo p (min 1 (p + δ)), g τ ∂μ) + (∫⁻ τ in Ioo (min 1 (p + δ)) 1, g τ ∂μ)
      _ ≤ ENNReal.ofReal δ + (ENNReal.ofReal ((1 - p ^ 3) ^ (n / 2)) +
            ENNReal.ofReal ((1 - p * δ ^ 3 / 6) ^ (n - n / 2))) := add_le_add hI2 hI3
      _ = ENNReal.ofReal (δ + (1 - p ^ 3) ^ (n / 2) + (1 - p * δ ^ 3 / 6) ^ (n - n / 2)) := by
            rw [← ENNReal.ofReal_add hnn1 hnn2,
              ← ENNReal.ofReal_add (le_of_lt hδ0) (add_nonneg hnn1 hnn2), add_assoc]
  exact ENNReal.toReal_le_of_le_ofReal (by
    have hnn1 : 0 ≤ (1 - p ^ 3) ^ (n / 2) := pow_nonneg (by linarith) _
    have hnn2 : 0 ≤ (1 - p * δ ^ 3 / 6) ^ (n - n / 2) :=
      pow_nonneg (by nlinarith [pow_nonneg (le_of_lt hδ0) 3]) _
    linarith) hbound_int

/-- Bound 2 (handles small `p` and `p = 0`): for any `k ≤ n`, `p ∈ [0, 1]`, and `δ ∈ (0, 1]`,
`Pr[e_∞ ∈ A] ≤ δ + 4 * k * p + (1 - δ^3)^k`. -/
private theorem modHat_accept_le_of_small_p {n k : ℕ} (hkn : k ≤ n) {v : ModHatEdge n → ℝ}
    (hv : IsModHatWeight n v) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (arrivalMeasure (ModHatEdge n)
      {t | ModHatEdge.eInfty ∈
        (virtualAlgo (modHatMatroid n) v p hp0 hp1).accepted t}).toReal ≤
      δ + 4 * (k : ℝ) * p + (1 - δ ^ 3) ^ k := by
  set alg := virtualAlgo (modHatMatroid n) v p hp0 hp1
  let β := {e : ModHatEdge n // e ≠ .eInfty}
  let splitEquiv : (ModHatEdge n → ℝ) ≃ ℝ × (β → ℝ) :=
    Equiv.piSplitAt (ModHatEdge.eInfty : ModHatEdge n) (fun _ => ℝ)
  have hsplit_symm : ∀ (τ : ℝ) (x : β → ℝ) (e : ModHatEdge n),
      splitEquiv.symm (τ, x) e = if h : e = .eInfty then τ else x ⟨e, h⟩ := by
    intro τ x e
    change (if h : e = .eInfty then h.symm.rec τ else x ⟨e, h⟩) =
      if h : e = .eInfty then τ else x ⟨e, h⟩
    by_cases h : e = .eInfty
    · subst h; rfl
    · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
  have hsplit_symm_meas : Measurable splitEquiv.symm := by
    refine measurable_pi_iff.mpr fun e => ?_
    have heq : (fun q : ℝ × (β → ℝ) => splitEquiv.symm q e) =
        fun q => if h : e = .eInfty then q.1 else q.2 ⟨e, h⟩ := by
      ext ⟨τ, x⟩; exact hsplit_symm τ x e
    rw [heq]
    by_cases h : e = .eInfty
    · have h1 : (fun q : ℝ × (β → ℝ) => if h' : e = .eInfty then q.1 else q.2 ⟨e, h'⟩) =
          fun q => q.1 := by ext q; exact dite_eq_left_iff.mpr (fun h' => absurd h h')
      rw [h1]; exact measurable_fst
    · have h2 : (fun q : ℝ × (β → ℝ) => if h' : e = .eInfty then q.1 else q.2 ⟨e, h'⟩) =
          fun q => q.2 ⟨e, h⟩ := by ext q; exact dite_eq_right_of_eq_false (eq_false h)
      rw [h2]; exact (measurable_pi_apply (⟨e, h⟩ : β)).comp measurable_snd
  have hmp_split : MeasurePreserving splitEquiv (arrivalMeasure (ModHatEdge n))
      ((TauCeti.Probability.uniformMeasure 0 1).prod (arrivalMeasure β)) := by
    rw [arrivalMeasure_eq_pi, arrivalMeasure_eq_pi]
    exact TauCeti.measurePreserving_piSplitAt
      (fun _ : ModHatEdge n => TauCeti.Probability.uniformMeasure 0 1) .eInfty
  let S_acc : Set (ModHatEdge n → ℝ) := {t | ModHatEdge.eInfty ∈ alg.accepted t}
  have hS_meas : MeasurableSet S_acc := alg.measurable_accepted .eInfty
  have hmeas_pre : MeasurableSet (splitEquiv.symm ⁻¹' S_acc) := hsplit_symm_meas hS_meas
  have hton : arrivalMeasure (ModHatEdge n) S_acc =
      ∫⁻ τ, arrivalMeasure β {x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc}
        ∂TauCeti.Probability.uniformMeasure 0 1 := by
    have hpre : splitEquiv ⁻¹' (splitEquiv.symm ⁻¹' S_acc) = S_acc := by ext t; simp
    have heq : arrivalMeasure (ModHatEdge n) S_acc =
        ((TauCeti.Probability.uniformMeasure 0 1).prod (arrivalMeasure β))
          (splitEquiv.symm ⁻¹' S_acc) := by
      conv_lhs => rw [← hpre]
      exact hmp_split.measure_preimage hmeas_pre.nullMeasurableSet
    rw [heq, Measure.prod_apply hmeas_pre]; rfl
  have hδ3_le : δ ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
  have hslice_hi : ∀ τ ∈ Ioo δ 1,
      arrivalMeasure β {x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc} ≤
        ENNReal.ofReal (4 * (k : ℝ) * p) + ENNReal.ofReal ((1 - δ ^ 3) ^ k) := by
    intro τ hτ
    let f : Fin k × Fin 4 → β := fun ⟨r, c⟩ => match c with
      | ⟨0, _⟩ => ⟨.e1 ⟨r.1, by omega⟩, by simp⟩
      | ⟨1, _⟩ => ⟨.e2 ⟨r.1, by omega⟩, by simp⟩
      | ⟨2, _⟩ => ⟨.e3 ⟨r.1, by omega⟩, by simp⟩
      | ⟨3, _⟩ => ⟨.e4 ⟨r.1, by omega⟩, by simp⟩
    let firstK : Finset β := Finset.univ.image f
    have hfirstK_card : firstK.card ≤ 4 * k := by
      calc firstK.card ≤ (Finset.univ : Finset (Fin k × Fin 4)).card := Finset.card_image_le
        _ = 4 * k := by simp [Fintype.card_prod, Fintype.card_fin]; ring
    let E_samp : Set (β → ℝ) := ⋃ b ∈ firstK, {x : β → ℝ | x b < p}
    let E_noClaw : Set (β → ℝ) := {x : β → ℝ | ∀ r : Fin k,
      ¬ (x ⟨.e2 ⟨r.1, by omega⟩, by simp⟩ < τ ∧
         x ⟨.e3 ⟨r.1, by omega⟩, by simp⟩ < τ ∧
         x ⟨.e4 ⟨r.1, by omega⟩, by simp⟩ < τ)}
    have hsub_acc : {x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc} ⊆ E_samp ∪ E_noClaw := by
      intro x hacc
      by_contra hnot
      simp only [mem_union, not_or, E_samp, mem_iUnion, not_exists, E_noClaw, mem_ofPred_eq,
        not_forall, not_not] at hnot
      obtain ⟨hno_samp, r0, h2r0, h3r0, h4r0⟩ := hnot
      let full := splitEquiv.symm (τ, x)
      have hfull_e : full .eInfty = τ := by simp [full, hsplit_symm]
      have hfull_b : ∀ b : β, full b.1 = x b := fun b => by simp [full, hsplit_symm, b.2]
      have hkick := ((mem_virtualAlgo_iff _ _ p hp0 hp1 full .eInfty).mp hacc).2.2.2
      classical
      let S3 : Finset (Fin n) := Finset.univ.filter fun r =>
        ModHatEdge.e2 r ∈ arrivedBefore full (full .eInfty) ∧
        ModHatEdge.e3 r ∈ arrivedBefore full (full .eInfty) ∧
        ModHatEdge.e4 r ∈ arrivedBefore full (full .eInfty)
      let r0' : Fin n := ⟨r0.1, by omega⟩
      have hr0_mem : r0' ∈ S3 := by
        have hf2 : full (.e2 r0') = x ⟨.e2 r0', by simp⟩ := hfull_b ⟨.e2 r0', by simp⟩
        have hf3 : full (.e3 r0') = x ⟨.e3 r0', by simp⟩ := hfull_b ⟨.e3 r0', by simp⟩
        have hf4 : full (.e4 r0') = x ⟨.e4 r0', by simp⟩ := hfull_b ⟨.e4 r0', by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩ <;>
          rw [mem_arrivedBefore, hfull_e]
        · rwa [hf2]
        · rwa [hf3]
        · rwa [hf4]
      have hS3_ne : S3.Nonempty := ⟨r0', hr0_mem⟩
      let jstar := S3.min' hS3_ne
      have hj_mem := (Finset.mem_filter.mp (Finset.min'_mem S3 hS3_ne)).2
      have hj_lt_k : jstar.1 < k :=
        lt_of_le_of_lt (Finset.min'_le S3 r0' hr0_mem) r0.2
      have h2j_in_V : ModHatEdge.e2 jstar ∈
          mwbOn (modHatMatroid n) v (arrivedBefore full (full .eInfty)) := by
        rw [mem_mwbOn_modHatMatroid_e2 hv]
        refine ⟨hj_mem.1, Or.inr (Or.inr ⟨fun h => lt_irrefl _ (mem_arrivedBefore.mp h),
          fun r hr ⟨h2r, h3r, h4r⟩ => ?_⟩)⟩
        have hle := Finset.min'_le S3 r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2r, h3r, h4r⟩)
        exact not_le.mpr hr hle
      have h2j_not_Y : ModHatEdge.e2 jstar ∉
          mwbOn (modHatMatroid n) v (insert .eInfty (arrivedBefore full (full .eInfty))) := by
        rw [mem_mwbOn_modHatMatroid_e2 hv]
        rintro ⟨_, h3 | h4 | ⟨he, _⟩⟩
        · exact h3 (Or.inr hj_mem.2.1)
        · exact h4 (Or.inr hj_mem.2.2)
        · exact he (mem_insert _ _)
      have h2j_S : ModHatEdge.e2 jstar ∈ sampleSet full p := hkick ⟨h2j_in_V, h2j_not_Y⟩
      have h2j_firstK : (⟨.e2 jstar, by simp⟩ : β) ∈ firstK :=
        Finset.mem_image.mpr ⟨(⟨jstar.1, hj_lt_k⟩, 1), Finset.mem_univ _,
          Subtype.ext (congr_arg ModHatEdge.e2 (Fin.ext rfl))⟩
      have hltp : x ⟨.e2 jstar, by simp⟩ < p := by
        have := mem_sampleSet.mp h2j_S
        have hf2j : full (.e2 jstar) = x ⟨.e2 jstar, by simp⟩ := hfull_b ⟨.e2 jstar, by simp⟩
        rwa [hf2j] at this
      exact hno_samp ⟨.e2 jstar, by simp⟩ h2j_firstK hltp
    have hEsamp_le : arrivalMeasure β E_samp ≤ ENNReal.ofReal (4 * (k : ℝ) * p) := by
      have hle := measure_biUnion_finset_le (μ := arrivalMeasure β) firstK
        (fun b => {x : β → ℝ | x b < p})
      refine hle.trans ?_
      have heach : ∀ b ∈ firstK, arrivalMeasure β {x : β → ℝ | x b < p} = ENNReal.ofReal p := by
        intro b _
        have hae_b : {x : β → ℝ | x b < p} =ᵐ[arrivalMeasure β]
            (fun x : β → ℝ => x b) ⁻¹' Ioo 0 p := by
          filter_upwards [ae_injective_and_mem_Ioo (α := β)] with x hx
          exact ⟨fun h => ⟨(hx.2 b).1, h⟩, fun h => h.2⟩
        have hmp := measurePreserving_eval
          (fun _ : β => TauCeti.Probability.uniformMeasure 0 1) b
        rw [measure_congr hae_b, arrivalMeasure_eq_pi,
          hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet,
          uniformMeasure_zero_one_Ioo le_rfl hp1, sub_zero]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hcard_r : (firstK.card : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hfirstK_card
      nlinarith
    have hEno_le : arrivalMeasure β E_noClaw ≤ ENNReal.ofReal ((1 - δ ^ 3) ^ k) := by
      let emb : ((_ : Fin k) × Fin 3) ↪ β :=
        ⟨fun ⟨r, c⟩ => match c with
          | ⟨0, _⟩ => ⟨.e2 ⟨r.1, by omega⟩, by simp⟩
          | ⟨1, _⟩ => ⟨.e3 ⟨r.1, by omega⟩, by simp⟩
          | ⟨2, _⟩ => ⟨.e4 ⟨r.1, by omega⟩, by simp⟩,
         by
          rintro ⟨r1, c1⟩ ⟨r2, c2⟩ h
          have hv := congr_arg Subtype.val h
          fin_cases c1 <;> fin_cases c2 <;> dsimp only at hv <;>
            first
            | (injection hv with hfin; have hnat := congr_arg Fin.val hfin; dsimp at hnat
               exact Sigma.ext (Fin.ext hnat) (heq_of_eq rfl))
            | cases hv⟩
      let B : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Ioo 0 τ
      have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
      have hB_val : arrivalMeasure (Fin 3) B = ENNReal.ofReal (τ ^ 3) := by
        rw [arrivalMeasure_eq_pi, Measure.pi_pi]
        simp [uniformMeasure_zero_one_Ioo le_rfl (le_of_lt hτ.2),
          ENNReal.ofReal_pow (le_of_lt (lt_trans hδ0 hτ.1))]
      have hae_no : E_noClaw =ᵐ[arrivalMeasure β]
          {x : β → ℝ | ∀ r : Fin k, (fun c : Fin 3 => x (emb ⟨r, c⟩)) ∈ Bᶜ} := by
        filter_upwards [ae_injective_and_mem_Ioo (α := β)] with x hx
        simp only [E_noClaw, mem_ofPred_eq, mem_compl_iff, B, Set.mem_pi, mem_univ, true_implies]
        constructor
        · intro hno r hB; exact hno r ⟨(hB 0).2, (hB 1).2, (hB 2).2⟩
        · intro hno r ⟨h2, h3, h4⟩
          apply hno r; intro c; fin_cases c
          · exact ⟨(hx.2 _).1, h2⟩
          · exact ⟨(hx.2 _).1, h3⟩
          · exact ⟨(hx.2 _).1, h4⟩
      have hτ0 : 0 ≤ τ := le_of_lt (lt_trans hδ0 hτ.1)
      have hτ1 : τ ≤ 1 := le_of_lt hτ.2
      have hτ3_le : τ ^ 3 ≤ 1 := pow_le_one₀ hτ0 hτ1
      rw [measure_congr hae_no, arrivalMeasure_iInter_blocks_eq emb (fun _ => Bᶜ)
        (fun _ => hB_meas.compl), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        measure_compl hB_meas (measure_ne_top _ _), measure_univ, hB_val,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
        ← ENNReal.ofReal_pow (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      exact pow_le_pow_left₀ (by linarith)
        (by nlinarith [pow_le_pow_left₀ (le_of_lt hδ0) (le_of_lt hτ.1) 3]) k
    exact (measure_mono hsub_acc).trans
      ((measure_union_le _ _).trans (add_le_add hEsamp_le hEno_le))
  have hbound_int : arrivalMeasure (ModHatEdge n) S_acc ≤
      ENNReal.ofReal (δ + 4 * (k : ℝ) * p + (1 - δ ^ 3) ^ k) := by
    rw [hton]
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let g : ℝ → ℝ≥0∞ := fun τ => arrivalMeasure β {x : β → ℝ | splitEquiv.symm (τ, x) ∈ S_acc}
    have hsplit_ae : ∫⁻ τ, g τ ∂μ =
        (∫⁻ τ in Ioo (0 : ℝ) δ, g τ ∂μ) + (∫⁻ τ in Ioo δ 1, g τ ∂μ) := by
      have hU : Ioo (0 : ℝ) 1 =ᵐ[μ] (Ioo (0 : ℝ) δ ∪ Ioo δ 1) := by
        have hdiff : Ioo (0 : ℝ) 1 \ (Ioo (0 : ℝ) δ ∪ Ioo δ 1) ⊆ {δ} := by
          intro τ ⟨hτ, hnot⟩
          simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hnot
          have hle : δ ≤ τ := hnot.1 hτ.1
          have hge : τ ≤ δ := by by_contra h; exact not_lt.mpr (hnot.2 (not_le.mp h)) hτ.2
          exact le_antisymm hge hle
        have hpt : μ {δ} = 0 := uniformMeasure_zero_one_singleton δ
        have hsub : Ioo (0 : ℝ) δ ∪ Ioo δ 1 ⊆ Ioo (0 : ℝ) 1 := by
          rintro τ (h | h)
          · exact ⟨h.1, lt_of_lt_of_le h.2 hδ1⟩
          · exact ⟨lt_trans hδ0 h.1, h.2⟩
        exact ae_eq_set.mpr ⟨measure_mono_null hdiff hpt,
          by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
      have hIoo_univ : μ (Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [measure_compl measurableSet_Ioo (measure_ne_top _ _), measure_univ,
          uniformMeasure_zero_one_Ioo le_rfl le_rfl]; simp
      have h1 : ∫⁻ τ, g τ ∂μ = ∫⁻ τ in Ioo (0 : ℝ) 1, g τ ∂μ := by
        rw [← setLIntegral_univ, setLIntegral_congr (ae_eq_univ.mpr hIoo_univ).symm]
      have hd : Disjoint (Ioo (0 : ℝ) δ) (Ioo δ 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (le_of_lt h1.2) h2.1
      rw [h1, setLIntegral_congr hU, lintegral_union measurableSet_Ioo hd]
    rw [hsplit_ae]
    have hI1 : ∫⁻ τ in Ioo (0 : ℝ) δ, g τ ∂μ ≤ ENNReal.ofReal δ := by
      calc ∫⁻ τ in Ioo (0 : ℝ) δ, g τ ∂μ
        _ ≤ ∫⁻ _ in Ioo (0 : ℝ) δ, (1 : ℝ≥0∞) ∂μ :=
            setLIntegral_mono' measurableSet_Ioo fun _ _ =>
              (measure_mono (subset_univ _)).trans (by rw [measure_univ])
        _ = μ (Ioo (0 : ℝ) δ) := by simp
        _ = ENNReal.ofReal δ := by simpa using uniformMeasure_zero_one_Ioo le_rfl hδ1
    let C := ENNReal.ofReal (4 * (k : ℝ) * p) + ENNReal.ofReal ((1 - δ ^ 3) ^ k)
    have hI2 : ∫⁻ τ in Ioo δ 1, g τ ∂μ ≤ C := by
      calc ∫⁻ τ in Ioo δ 1, g τ ∂μ
        _ ≤ ∫⁻ _ in Ioo δ 1, C ∂μ :=
            setLIntegral_mono' measurableSet_Ioo fun τ hτ => hslice_hi τ hτ
        _ = C * μ (Ioo δ 1) := by simp
        _ ≤ C * 1 := by
            gcongr
            exact (measure_mono (subset_univ _)).trans (by rw [measure_univ])
        _ = C := mul_one C
    have hnn1 : 0 ≤ 4 * (k : ℝ) * p := by positivity
    have hnn2 : 0 ≤ (1 - δ ^ 3) ^ k := pow_nonneg (by linarith) _
    calc (∫⁻ τ in Ioo (0 : ℝ) δ, g τ ∂μ) + (∫⁻ τ in Ioo δ 1, g τ ∂μ)
      _ ≤ ENNReal.ofReal δ + C := add_le_add hI1 hI2
      _ = ENNReal.ofReal (δ + 4 * (k : ℝ) * p + (1 - δ ^ 3) ^ k) := by
            simp only [C]
            rw [← ENNReal.ofReal_add hnn1 hnn2,
              ← ENNReal.ofReal_add (le_of_lt hδ0) (add_nonneg hnn1 hnn2), add_assoc]
  exact ENNReal.toReal_le_of_le_ofReal (by
    have hnn2 : 0 ≤ (1 - δ ^ 3) ^ k := pow_nonneg (by linarith) _
    have : 0 ≤ 4 * (k : ℝ) * p := by positivity
    linarith) hbound_int

/-- Uniform vanishing of `Pr[e_∞ ∈ A]` over all `p ∈ [0, 1]` and all Modified Hat Graph weights
as `n → ∞`. -/
theorem thm_virtualModifiedHatGraph_uniform_vanishing {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (v : ModHatEdge n → ℝ), IsModHatWeight n v →
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
        (arrivalMeasure (ModHatEdge n)
          {t | ModHatEdge.eInfty ∈
            (virtualAlgo (modHatMatroid n) v p hp0 hp1).accepted t}).toReal < ε := by
  let δ := min (1 : ℝ) (ε / 4)
  have hδ0 : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_le : δ ≤ ε / 4 := min_le_right _ _
  have hδ3_le : δ ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
  have hpow_lim : Tendsto (fun k : ℕ => (1 - δ ^ 3) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by nlinarith [pow_pos hδ0 3])
  obtain ⟨k, hk_pos, hk_lt⟩ : ∃ k : ℕ, 0 < k ∧ (1 - δ ^ 3) ^ k < ε / 4 := by
    have hev := (Metric.tendsto_atTop.mp hpow_lim) (ε / 4) (by linarith)
    obtain ⟨K, hK⟩ := hev
    refine ⟨K + 1, Nat.succ_pos K, ?_⟩
    have h := hK (K + 1) (Nat.le_succ K)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) _)] at h
    exact h
  let p0 := min (1 : ℝ) (ε / (16 * (k : ℝ)))
  have hp0_pos : 0 < p0 := lt_min zero_lt_one (by positivity)
  have hp0_le1 : p0 ≤ 1 := min_le_left _ _
  have hp03_le : p0 ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hp0_pos) hp0_le1
  have hlim1 : Tendsto (fun m : ℕ => (1 - p0 ^ 3) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by nlinarith [pow_pos hp0_pos 3])
  have hq0_pos : 0 < p0 * δ ^ 3 / 6 := by positivity
  have hq0_le1 : p0 * δ ^ 3 / 6 ≤ 1 := by
    nlinarith [pow_nonneg (le_of_lt hδ0) 3]
  have hlim2 : Tendsto (fun m : ℕ => (1 - p0 * δ ^ 3 / 6) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨M1, hM1⟩ := (Metric.tendsto_atTop.mp hlim1) (ε / 4) (by linarith)
  obtain ⟨M2, hM2⟩ := (Metric.tendsto_atTop.mp hlim2) (ε / 4) (by linarith)
  refine ⟨max k (max (2 * M1) (2 * M2)), fun n hn v hv p hp0 hp1 => ?_⟩
  by_cases hp_small : p ≤ p0
  · have hkn : k ≤ n := le_trans (le_max_left _ _) hn
    have hb := modHat_accept_le_of_small_p hkn hv hp0 hp1 hδ0 hδ1
    have h4kp : 4 * (k : ℝ) * p ≤ ε / 4 := by
      have hp_le : p ≤ ε / (16 * (k : ℝ)) := le_trans hp_small (min_le_right _ _)
      have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      calc 4 * (k : ℝ) * p ≤ 4 * (k : ℝ) * (ε / (16 * (k : ℝ))) := by gcongr
        _ = ε / 4 := by field_simp; ring
    linarith
  · have hp_gt : p0 < p := not_le.mp hp_small
    have hp3_le : p ^ 3 ≤ 1 := pow_le_one₀ hp0 hp1
    have hb := modHat_accept_le_of_large_p n hv hp0 hp1 hδ0 hδ1
    have h1 : (1 - p ^ 3) ^ (n / 2) < ε / 4 := by
      have hle_m : M1 ≤ n / 2 := by
        have : 2 * M1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
        omega
      have hM1' := hM1 (n / 2) hle_m
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) _)] at hM1'
      have hmono : (1 - p ^ 3) ^ (n / 2) ≤ (1 - p0 ^ 3) ^ (n / 2) :=
        pow_le_pow_left₀ (by linarith)
          (by nlinarith [pow_le_pow_left₀ (le_of_lt hp0_pos) (le_of_lt hp_gt) 3]) _
      linarith
    have h2 : (1 - p * δ ^ 3 / 6) ^ (n - n / 2) < ε / 4 := by
      have hle_m : M2 ≤ n - n / 2 := by
        have : 2 * M2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
        omega
      have hM2' := hM2 (n - n / 2) hle_m
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) _)] at hM2'
      have hmono : (1 - p * δ ^ 3 / 6) ^ (n - n / 2) ≤ (1 - p0 * δ ^ 3 / 6) ^ (n - n / 2) :=
        pow_le_pow_left₀ (by nlinarith [pow_nonneg (le_of_lt hδ0) 3])
          (by nlinarith [pow_pos hδ0 3]) _
      linarith
    linarith

/-- Section 4.4 Theorem (L676–690), limit form: for any fixed `p ∈ [0, 1]` and any family of
Modified Hat Graph weight functions `v n`, the probability that the Virtual Algorithm accepts
`e_∞` converges to `0` (and the rejection probability converges to `1`) as `n → ∞`. -/
theorem thm_virtualModifiedHatGraph_tendsto_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : ∀ n : ℕ, ModHatEdge n → ℝ) (hv : ∀ n, IsModHatWeight n (v n)) :
    Tendsto (fun n : ℕ =>
      (arrivalMeasure (ModHatEdge n)
        {t | ModHatEdge.eInfty ∈
          (virtualAlgo (modHatMatroid n) (v n) p hp0 hp1).accepted t}).toReal)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := thm_virtualModifiedHatGraph_uniform_vanishing hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact hN n hn (v n) (hv n) p hp0 hp1

/-- Section 4.4 Theorem (L676): the Virtual Algorithm does not obtain any constant utility
competitive ratio `α > 0` on the Modified Hat Graph (uniformly over all sampling thresholds
`p ∈ [0, 1]`). -/
theorem thm_virtualModifiedHatGraph_no_const_comp_ratio {α : ℝ} (hα : 0 < α) :
    ∃ (n : ℕ) (v : ModHatEdge n → ℝ), IsModHatWeight n v ∧
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
        ¬ HasUtilityCompRatio (modHatMatroid n) v
            (virtualAlgo (modHatMatroid n) v p hp0 hp1) α := by
  obtain ⟨n, hn⟩ := thm_virtualModifiedHatGraph_uniform_vanishing (ε := α / 2) (by linarith)
  let R : ℝ := (4 * n + 1 : ℝ) * (4 * n : ℝ) + 1
  have hRpos : 0 < R := by positivity
  let M : ℝ := max (4 * (n : ℝ) + 1) (2 * R / α + 1)
  have hMgt : (4 * n : ℝ) < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hMpos : 0 < M := lt_of_le_of_lt (by positivity) hMgt
  have hv : IsModHatWeight n (modHatWeight n M) := isModHatWeight_modHatWeight hMgt
  refine ⟨n, modHatWeight n M, hv, fun p hp0 hp1 hcomp => ?_⟩
  rw [hasUtilityCompRatio_iff, expectedWeight_eq_sum] at hcomp
  have he_mwb : ModHatEdge.eInfty ∈ mwb (modHatMatroid n) (modHatWeight n M) := by
    rw [← mwbOn_ground, modHatMatroid_ground, mem_mwbOn_modHatMatroid_eInfty hv]
    exact mem_univ _
  have hmwb_ge : M ≤ mwbWeight (modHatMatroid n) (modHatWeight n M) := by
    classical
    rw [mwbWeight_eq_sum]
    have hsingle := Finset.single_le_sum
      (f := fun e : ModHatEdge n =>
        if e ∈ mwb (modHatMatroid n) (modHatWeight n M) then modHatWeight n M e else 0)
      (fun e _ => by
        split_ifs
        · exact hv.nonneg e
        · exact le_rfl)
      (Finset.mem_univ (ModHatEdge.eInfty : ModHatEdge n))
    simpa [he_mwb, modHatWeight_eInfty] using hsingle
  let alg := virtualAlgo (modHatMatroid n) (modHatWeight n M) p hp0 hp1
  have hsum_other : ∑ e ∈ Finset.univ.erase (ModHatEdge.eInfty : ModHatEdge n),
      modHatWeight n M e *
        (arrivalMeasure (ModHatEdge n) {t | e ∈ alg.accepted t}).toReal ≤ R := by
    have hle1 : ∀ e : ModHatEdge n,
        (arrivalMeasure (ModHatEdge n) {t | e ∈ alg.accepted t}).toReal ≤ 1 := fun e => by
      have hm : arrivalMeasure (ModHatEdge n) {t | e ∈ alg.accepted t} ≤ 1 :=
        (measure_mono (subset_univ _)).trans (by rw [measure_univ])
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm)
    have hve_le : ∀ e ∈ Finset.univ.erase (ModHatEdge.eInfty : ModHatEdge n),
        modHatWeight n M e ≤ (4 * n : ℝ) := fun e he =>
      modHatWeight_le_four_mul_of_ne_eInfty M (Finset.mem_erase.mp he).1
    calc ∑ e ∈ Finset.univ.erase (ModHatEdge.eInfty : ModHatEdge n),
          modHatWeight n M e *
            (arrivalMeasure (ModHatEdge n) {t | e ∈ alg.accepted t}).toReal
      _ ≤ ∑ _e ∈ Finset.univ.erase (ModHatEdge.eInfty : ModHatEdge n), (4 * n : ℝ) := by
          refine Finset.sum_le_sum fun e he => ?_
          calc modHatWeight n M e *
                (arrivalMeasure (ModHatEdge n) {t | e ∈ alg.accepted t}).toReal
              ≤ modHatWeight n M e * 1 := mul_le_mul_of_nonneg_left (hle1 e) (hv.nonneg e)
            _ = modHatWeight n M e := mul_one _
            _ ≤ (4 * n : ℝ) := hve_le e he
      _ = ((Finset.univ.erase (ModHatEdge.eInfty : ModHatEdge n)).card : ℝ) * (4 * n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * n + 1 : ℝ) * (4 * n : ℝ) := by
          have hc : (Finset.univ.erase (ModHatEdge.eInfty : ModHatEdge n)).card ≤ 4 * n + 1 := by
            calc (Finset.univ.erase _).card ≤ (Finset.univ : Finset (ModHatEdge n)).card :=
                  Finset.card_le_card (Finset.erase_subset _ _)
              _ = 4 * n + 1 := by rw [Finset.card_univ, card_modHatEdge]
          have hcr : ((Finset.univ.erase (ModHatEdge.eInfty : ModHatEdge n)).card : ℝ) ≤
              (4 * n + 1 : ℝ) := by exact_mod_cast hc
          have : (0 : ℝ) ≤ (4 * n : ℝ) := by positivity
          gcongr
      _ ≤ R := by simp [R]
  have hprob_lt := hn n le_rfl (modHatWeight n M) hv p hp0 hp1
  have hsplit_sum := Finset.add_sum_erase Finset.univ
    (fun e : ModHatEdge n => modHatWeight n M e *
      (arrivalMeasure (ModHatEdge n) {t | e ∈ alg.accepted t}).toReal)
    (Finset.mem_univ (ModHatEdge.eInfty : ModHatEdge n))
  have hexp_lt : ∑ e : ModHatEdge n, modHatWeight n M e *
      (arrivalMeasure (ModHatEdge n) {t | e ∈ alg.accepted t}).toReal < α * M := by
    rw [← hsplit_sum]
    have h1 : modHatWeight n M .eInfty *
        (arrivalMeasure (ModHatEdge n) {t | ModHatEdge.eInfty ∈ alg.accepted t}).toReal <
        M * (α / 2) := by
      rw [modHatWeight_eInfty]
      exact mul_lt_mul_of_pos_left hprob_lt hMpos
    have h2 : R < M * (α / 2) := by
      have hM2 : 2 * R / α < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hmul := mul_lt_mul_of_pos_right hM2 (show 0 < α / 2 by linarith)
      have heq : 2 * R / α * (α / 2) = R := by field_simp
      linarith
    linarith
  have hcomp_M : α * M ≤ ∑ e : ModHatEdge n, modHatWeight n M e *
      (arrivalMeasure (ModHatEdge n) {t | e ∈ alg.accepted t}).toReal :=
    le_trans (mul_le_mul_of_nonneg_left hmwb_ge (le_of_lt hα)) hcomp
  linarith

end ModHatMainTheorem

end Papers.arxiv_2211_02755
