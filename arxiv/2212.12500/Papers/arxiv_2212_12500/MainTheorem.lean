module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Better bounds for the
   union-closed sets conjecture using the entropy approach", arXiv:2212.12500v1,
   https://arxiv.org/abs/2212.12500. Copyright © 2022 Stijn Cambie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UnionClosed
public import Papers.arxiv_2212_12500.Defs

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2212_12500.Coupling
import Papers.arxiv_2212_12500.FamilyVerification
import Papers.arxiv_2212_12500.QInterval
import Papers.arxiv_2212_12500.Quantization
import Papers.arxiv_2212_12500.ThreePointReduction

/-!
# Main Theorems: Sawin's Inequality and Improved Union-Closed Constant (`arxiv-2212.12500`)

Combines the variational three-point support reduction (`ThreePointReduction`), the verified
three-point boundary certificate (`FamilyVerification`), uniform mesh quantization (`Quantization`),
and the dependent element-wise coupling (`Coupling`) to establish Sawin's entropy inequality at
`(alpha₀, c₀)` and prove the improved constant `c₀ = 0.3823455` for Frankl's union-closed sets
conjecture (`sec:proof` of Cambie 2022, `arXiv:2212.12500v1`), under standard Lean axioms.

## Main declarations

* `discreteSawinInequality_alpha₀_c₀`: `DiscreteSawinInequality.{u} alpha₀ c₀`.
* `sawinInequalityLe_alpha₀_c₀`, `sawinInequality_alpha₀_c₀`: `SawinInequalityLe.{u} alpha₀ c₀`
  and `SawinInequality.{u} alpha₀ c₀` answering Question 2 (`ques:Sawin`, `eq:Sawin`) at
  `(0.0356069, 0.3823455)`.
* `exists_mem_freq_ge_c₀`, `exists_mem_freq_ge_c₀_type`: sharp repaired Theorem 3
  (`thr:improvement`): every union-closed family `ℱ` containing at least one nonempty set admits an
  element appearing in at least `c₀ * ℱ.card` sets of `ℱ`.
* `unionClosedSetsConjecture_implies_exists_mem_freq_ge_c₀`: consistency with Frankl's conjecture
  `Finset.FranklUnionClosedConjecture` (`conj:UC`).
* `counterexample_thr_improvement_singleton_empty`: counterexample showing `ℱ = {∅}` violates the
  unrepaired statement of `thr:improvement` when `∃ A ∈ ℱ, A.Nonempty` (`ℱ ≠ {∅}`) is omitted.

## Source correspondence

* `UCconj.tex:63-65`: `unionClosedSetsConjecture_implies_exists_mem_freq_ge_c₀`.
* `UCconj.tex:91-97`:
  `discreteSawinInequality_alpha₀_c₀`, `sawinInequalityLe_alpha₀_c₀`, `sawinInequality_alpha₀_c₀`.
* `UCconj.tex:118-121, 425-458`:
  `exists_mem_freq_ge_c₀`, `exists_mem_freq_ge_c₀_type`,
  `counterexample_thr_improvement_singleton_empty`.

## Formalization Notes

* `thr:improvement` (`UCconj.tex:118-121`, `UCconj.tex:426`) states "Let `\F \subset 2^{[n]}` be
  a nonempty union-closed family" without excluding `\F = {\emptyset}`; see
  `counterexample_thr_improvement_singleton_empty` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_12500

open MeasureTheory ProbabilityTheory InformationTheory PaperLib.Finset

section SawinAlpha0C0

/-- Discrete Sawin entropy inequality at Cambie's optimal parameters `(alpha₀, c₀)` across any
finite sample space universe `u`. -/
theorem discreteSawinInequality_alpha₀_c₀.{u} :
    DiscreteSawinInequality.{u} (alpha₀ : ℝ) (c₀ : ℝ) := by
  have hαw : (1 - (alpha₀ : ℝ))⁻¹ ≤ 1044 / 1000 := by
    have h1m : 0 < 1 - (alpha₀ : ℝ) := sub_pos.2 alpha₀_lt_one
    rw [inv_le_comm₀ h1m (by norm_num), alpha₀_eq]
    norm_num
  have hc₁ : (c₀ : ℝ) ≤ 39 / 100 := by
    rw [c₀_eq]
    norm_num
  exact discreteSawinInequality_of_threePoint.{u} alpha₀_pos.le alpha₀_lt_one hαw c₀_pos.le hc₁
    threePointSawinBound_alpha₀_c₀

/-- Weak-expectation Sawin entropy inequality (`E[p] ≤ c₀`) on arbitrary Borel probability spaces
at `alpha₀ = 0.0356069` and `c₀ = 0.3823455`. -/
theorem sawinInequalityLe_alpha₀_c₀.{u} : SawinInequalityLe.{u} (alpha₀ : ℝ) (c₀ : ℝ) :=
  sawinInequalityLe_of_discrete.{u} discreteSawinInequality_alpha₀_c₀.{0}

/-- Sawin's entropy inequality (`ques:Sawin`, `eq:Sawin`) at `alpha₀ = 0.0356069` and
`c₀ = 0.3823455`. -/
theorem sawinInequality_alpha₀_c₀.{u} : SawinInequality.{u} (alpha₀ : ℝ) (c₀ : ℝ) :=
  sawinInequality_of_discrete.{u} discreteSawinInequality_alpha₀_c₀.{0}

end SawinAlpha0C0

section UnionClosedBounds

private theorem exists_mem_freq_ge_c₀_of_zero_pos {n : ℕ} (hn : 0 < n)
    (ℱ : Finset (Finset (Fin n))) (huc : IsUnionClosed ℱ) (hℱ : ℱ.Nonempty)
    (h0 : 0 < memberFreq ℱ ⟨0, hn⟩) :
    ∃ k : Fin n, (c₀ : ℝ) * (ℱ.card : ℝ) ≤ (memberFreq ℱ k : ℝ) := by
  by_contra hnot
  push Not at hnot
  have hcard_pos : (0 : ℝ) < (ℱ.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hℱ)
  let P := couplingMeasure ℱ
  have hEntA : shannonEntropyRVReal (couplingA n) P = Real.log ℱ.card :=
    shannonEntropyRVReal_couplingA hℱ
  have hEntAB : shannonEntropyRVReal (couplingUnionAB n) P ≤ Real.log ℱ.card :=
    shannonEntropyRVReal_couplingUnionAB_le huc hℱ
  have hEntAC : shannonEntropyRVReal (couplingUnionAC n) P ≤ Real.log ℱ.card :=
    shannonEntropyRVReal_couplingUnionAC_le huc hℱ
  have hcomb_le : (1 - (alpha₀ : ℝ)) * shannonEntropyRVReal (couplingUnionAB n) P +
      (alpha₀ : ℝ) * shannonEntropyRVReal (couplingUnionAC n) P -
      shannonEntropyRVReal (couplingA n) P ≤ 0 := by
    nlinarith [alpha₀_pos, alpha₀_lt_one]
  have hchainA : shannonEntropyRVReal (couplingA n) P = ∑ k : Fin n,
      condEntropyRVReal (fun ω ↦ couplingA n ω k)
        (fun ω (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩) P :=
    shannonEntropyRVReal_pi_fin fun _ ↦ Measurable.of_discrete.aemeasurable
  have hchainAB : shannonEntropyRVReal (couplingUnionAB n) P = ∑ k : Fin n,
      condEntropyRVReal (fun ω ↦ couplingUnionAB n ω k)
        (fun ω (j : Fin k.val) ↦ couplingUnionAB n ω ⟨j.val, j.isLt.trans k.isLt⟩) P :=
    shannonEntropyRVReal_pi_fin fun _ ↦ Measurable.of_discrete.aemeasurable
  have hchainAC : shannonEntropyRVReal (couplingUnionAC n) P = ∑ k : Fin n,
      condEntropyRVReal (fun ω ↦ couplingUnionAC n ω k)
        (fun ω (j : Fin k.val) ↦ couplingUnionAC n ω ⟨j.val, j.isLt.trans k.isLt⟩) P :=
    shannonEntropyRVReal_pi_fin fun _ ↦ Measurable.of_discrete.aemeasurable
  let Δ : Fin n → ℝ := fun k ↦
    (1 - (alpha₀ : ℝ)) * condEntropyRVReal (fun ω ↦ couplingUnionAB n ω k)
      (fun ω (j : Fin k.val) ↦ couplingUnionAB n ω ⟨j.val, j.isLt.trans k.isLt⟩) P +
    (alpha₀ : ℝ) * condEntropyRVReal (fun ω ↦ couplingUnionAC n ω k)
      (fun ω (j : Fin k.val) ↦ couplingUnionAC n ω ⟨j.val, j.isLt.trans k.isLt⟩) P -
    condEntropyRVReal (fun ω ↦ couplingA n ω k)
      (fun ω (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩) P
  have hΔ₀_pos : 0 < Δ ⟨0, hn⟩ := by
    let p₀ : ℝ := (memberFreq ℱ ⟨0, hn⟩ : ℝ) / (ℱ.card : ℝ)
    have hp₀_pos : 0 < p₀ := div_pos (Nat.cast_pos.2 h0) hcard_pos
    have hp₀_lt : p₀ < (c₀ : ℝ) := (div_lt_iff₀ hcard_pos).2 (hnot ⟨0, hn⟩)
    have hgap₀ : 0 < sawinGap (alpha₀ : ℝ) P (fun _ ↦ p₀) (fun _ ↦ p₀) (fun _ ↦ p₀) :=
      strict_const_sawin_bound P hp₀_pos hp₀_lt.le (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hΔ₀_eq := coupling_zero_step_eq hn hℱ (alpha₀ : ℝ)
    dsimp only [Δ, P]
    rw [← hΔ₀_eq]
    exact mul_pos hgap₀ (Real.log_pos one_lt_two)
  have hΔ_nn : ∀ k : Fin n, 0 ≤ Δ k := fun k ↦ by
    have hfeas := coupling_step_feasible hℱ k
    have hexp : ∑ uv, couplingWeight ℱ k uv * couplingProb ℱ k uv ≤ (c₀ : ℝ) := by
      rw [hfeas.2.2.2.2.2]
      exact ((div_lt_iff₀ hcard_pos).2 (hnot k)).le
    have hdisc := (discreteSawinInequality_iff.{0} (alpha₀ : ℝ) (c₀ : ℝ)).1
      discreteSawinInequality_alpha₀_c₀.{0} (couplingWeight ℱ k) (couplingProb ℱ k)
      (couplingProbR ℱ k) hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1 hfeas.2.2.2.2.1 hexp
    have hstep_le := coupling_step_gap_le hℱ alpha₀_pos.le alpha₀_lt_one.le k
    exact (mul_nonneg hdisc (Real.log_pos one_lt_two).le).trans hstep_le
  have hsum_pos : 0 < ∑ k : Fin n, Δ k := by
    rw [← Finset.add_sum_erase Finset.univ Δ (Finset.mem_univ ⟨0, hn⟩)]
    exact add_pos_of_pos_of_nonneg hΔ₀_pos (Finset.sum_nonneg fun k _ ↦ hΔ_nn k)
  have hsum_eq : ∑ k : Fin n, Δ k =
      (1 - (alpha₀ : ℝ)) * shannonEntropyRVReal (couplingUnionAB n) P +
        (alpha₀ : ℝ) * shannonEntropyRVReal (couplingUnionAC n) P -
        shannonEntropyRVReal (couplingA n) P := by
    simp only [Δ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← hchainA, ← hchainAB, ← hchainAC]
  linarith

/-- **Improved Union-Closed Constant (`thr:improvement`, sharp repaired form)**:
every union-closed family `ℱ` on `Fin n` containing at least one nonempty set admits an element
`i ∈ ℱ.biUnion id` appearing in at least `c₀ * ℱ.card` sets of `ℱ` (`c₀ = 0.3823455`). -/
theorem exists_mem_freq_ge_c₀ {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (huc : IsUnionClosed ℱ) (hne : ∃ A ∈ ℱ, A.Nonempty) :
    ∃ i ∈ ℱ.biUnion id, (c₀ : ℝ) * (ℱ.card : ℝ) ≤ (memberFreq ℱ i : ℝ) := by
  obtain ⟨A₀, hA₀, i₀, hi₀⟩ := hne
  have hn : 0 < n := Fin.pos i₀
  let e := Equiv.swap (⟨0, hn⟩ : Fin n) i₀
  let ℱ' := ℱ.image (Finset.map e.toEmbedding)
  have huc' : IsUnionClosed ℱ' := (isUnionClosed_image_map_iff e.toEmbedding).2 huc
  have hℱ' : ℱ'.Nonempty := ⟨A₀.map e.toEmbedding, Finset.mem_image_of_mem _ hA₀⟩
  have h0_pos : 0 < memberFreq ℱ' ⟨0, hn⟩ := by
    have heq : memberFreq ℱ' ⟨0, hn⟩ = memberFreq ℱ i₀ := by
      have : (⟨0, hn⟩ : Fin n) = e i₀ := by simp [e, Equiv.swap_apply_right]
      rw [this]
      exact memberFreq_image_map ℱ e.toEmbedding i₀
    rw [heq]
    exact Finset.card_pos.2 ⟨A₀, Finset.mem_filter.2 ⟨hA₀, hi₀⟩⟩
  obtain ⟨j, hj⟩ := exists_mem_freq_ge_c₀_of_zero_pos hn ℱ' huc' hℱ' h0_pos
  have hcard : ℱ'.card = ℱ.card :=
    Finset.card_image_of_injective ℱ (Finset.map_injective e.toEmbedding)
  have hfreq : memberFreq ℱ' j = memberFreq ℱ (e j) := by
    have hj' : j = e (e j) := by simp [e]
    conv_lhs => rw [hj']
    exact memberFreq_image_map ℱ e.toEmbedding (e j)
  rw [hcard, hfreq] at hj
  have hpos_freq : 0 < memberFreq ℱ (e j) := by
    have hcard_pos : (0 : ℝ) < (ℱ.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨A₀, hA₀⟩)
    have hreal : (0 : ℝ) < (memberFreq ℱ (e j) : ℝ) := lt_of_lt_of_le (mul_pos c₀_pos hcard_pos) hj
    exact_mod_cast hreal
  exact ⟨e j, mem_biUnion_of_memberFreq_pos hpos_freq, hj⟩

/-- Universe-polymorphic form of `exists_mem_freq_ge_c₀` over an arbitrary ground type `α`. -/
theorem exists_mem_freq_ge_c₀_type.{u} {α : Type u} [DecidableEq α]
    {ℱ : Finset (Finset α)} (huc : IsUnionClosed ℱ) (hne : ∃ A ∈ ℱ, A.Nonempty) :
    ∃ x ∈ ℱ.biUnion id, (c₀ : ℝ) * (ℱ.card : ℝ) ≤ (memberFreq ℱ x : ℝ) := by
  let U : Finset α := ℱ.biUnion id
  let e : ↥U ≃ Fin (Fintype.card ↥U) := Fintype.equivFin ↥U
  let j : Fin (Fintype.card ↥U) ↪ α :=
    e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let g : Finset α → Finset (Fin (Fintype.card ↥U)) := fun A ↦ Finset.univ.filter fun i ↦ j i ∈ A
  let ℱ' : Finset (Finset (Fin (Fintype.card ↥U))) := ℱ.image g
  have hmap : ∀ A ∈ ℱ, (g A).map j = A := fun A hA ↦ by
    ext x
    simp only [g, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hxA ↦ ⟨e ⟨x, Finset.mem_biUnion.2 ⟨A, hA, hxA⟩⟩, ?_, ?_⟩⟩
    · rintro ⟨_, hi, rfl⟩; exact hi
    · simp [j, hxA]
    · simp [j]
  have himg : ℱ'.image (Finset.map j) = ℱ := by
    ext A
    simp only [ℱ', Finset.mem_image]
    refine ⟨?_, fun hA ↦ ⟨g A, ⟨A, hA, rfl⟩, hmap A hA⟩⟩
    rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    rwa [hmap B hB]
  have huc' : IsUnionClosed ℱ' := (isUnionClosed_image_map_iff j).1 (himg ▸ huc)
  obtain ⟨A₀, hA₀, x₀, hx₀⟩ := hne
  have hne' : ∃ B ∈ ℱ', B.Nonempty := by
    refine ⟨g A₀, Finset.mem_image_of_mem _ hA₀, ⟨e ⟨x₀, Finset.mem_biUnion.2 ⟨A₀, hA₀, hx₀⟩⟩, ?_⟩⟩
    simp [g, j, hx₀]
  obtain ⟨i, _, hi⟩ := exists_mem_freq_ge_c₀ huc' hne'
  have hcard : ℱ'.card = ℱ.card := by
    rw [← himg, Finset.card_image_of_injective _ (Finset.map_injective j)]
  have hfreq : memberFreq ℱ' i = memberFreq ℱ (j i) := by
    rw [← himg, memberFreq_image_map]
  rw [hcard, hfreq] at hi
  refine ⟨j i, ?_, hi⟩
  exact (e.symm i).2

/-- Consistency check: Frankl's union-closed sets conjecture (`conj:UC`) implies the lower bound
`exists_mem_freq_ge_c₀` immediately since `c₀ < 1 / 2`. -/
theorem unionClosedSetsConjecture_implies_exists_mem_freq_ge_c₀
    (hconj : FranklUnionClosedConjecture) {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (huc : IsUnionClosed ℱ) (hne : ∃ A ∈ ℱ, A.Nonempty) :
    ∃ i ∈ ℱ.biUnion id, (c₀ : ℝ) * (ℱ.card : ℝ) ≤ (memberFreq ℱ i : ℝ) := by
  obtain ⟨i, hi, hfreq⟩ := (hasAbundantElement_iff_real).1 (hconj.hasAbundantElement huc hne)
  refine ⟨i, hi, ?_⟩
  have hhalf : (c₀ : ℝ) * (ℱ.card : ℝ) ≤ (ℱ.card : ℝ) / 2 := by
    nlinarith [c₀_lt_half, (Nat.cast_nonneg ℱ.card : (0 : ℝ) ≤ (ℱ.card : ℝ))]
  exact hhalf.trans hfreq

/-- Counterexample to the literal unrepaired wording of Theorem 3 (`thr:improvement`,
`UCconj.tex:118-121`), showing that omitting `∃ A ∈ ℱ, A.Nonempty` (`ℱ ≠ {∅}`) fails for the
nonempty union-closed family `ℱ = {∅}` on `Fin 1`. -/
theorem counterexample_thr_improvement_singleton_empty :
    let ℱ : Finset (Finset (Fin 1)) := {∅}
    ℱ.Nonempty ∧ IsUnionClosed ℱ ∧
      ¬ ∃ i : Fin 1, (c₀ : ℝ) * (ℱ.card : ℝ) ≤ (memberFreq ℱ i : ℝ) := by
  refine ⟨⟨∅, Finset.mem_singleton_self ∅⟩, isUnionClosed_singleton ∅, ?_⟩
  rintro ⟨i, hi⟩
  have hfreq0 : memberFreq ({∅} : Finset (Finset (Fin 1))) i = 0 := by
    simp [memberFreq_def]
  rw [hfreq0, Finset.card_singleton] at hi
  exact absurd (by simpa using hi : (c₀ : ℝ) ≤ 0) c₀_pos.not_ge

end UnionClosedBounds

end Papers.arxiv_2212_12500
