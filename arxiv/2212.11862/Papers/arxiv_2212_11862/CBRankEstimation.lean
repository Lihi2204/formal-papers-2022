module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Radoica Draškić,
   Jordi Tura, Vedran Dunjko, "Reduce&chop: Shallow circuits for deeper problems",
   arXiv:2212.11862, https://arxiv.org/abs/2212.11862, DOI:
   https://doi.org/10.1103/PhysRevA.108.062423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11862.Defs
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Estimation of `CB_ε`-Rank via Two-Sample Measurements (`arXiv:2212.11862`)

This module formalizes Section 3.1, Algorithm 1 (`alg:measurement`, `main.tex:199-233`),
Lemma 3.2 (`le.CB^{(M)}easure`, `main.tex:236-243`), and Appendix C (`ap:cb_rank`,
`main.tex:670-710`) of *"Reduce&chop: Shallow circuits for deeper problems"*
(`arXiv:2212.11862`), using `Cslib.Quantum.measure` and the finite-PMF Hoeffding inequality
`Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`.

## Main definitions

* `Papers.arxiv_2212_11862.sampleBatchPMF`, `Papers.arxiv_2212_11862.twoSamplePMF`:
  independent `M`-shot and `(M, M)` two-sample measurement distributions of a unit state.
* `Papers.arxiv_2212_11862.orderedObserved`, `Papers.arxiv_2212_11862.topObservedSet`:
  observed first-sample bitstrings ordered in descending frequency and their top-`i` subsets.
* `Papers.arxiv_2212_11862.outsideCount`, `Papers.arxiv_2212_11862.hoeffdingBound`:
  number of second-sample misses outside a candidate set and the Hoeffding bound
  `exp(-2 M (ε - m / M)²)`.
* `Papers.arxiv_2212_11862.estimateCBRank`: Algorithm 1 (`alg:measurement`).

## Main results

* `Papers.arxiv_2212_11862.cbRank_measure_literal_false`: counterexample showing that for
  fixed `K < CB_ε(|ψ⟩)`, the deterministic proposition `K < CB_ε(|ψ⟩)` has probability `1`,
  exceeding `exp(-2 M (ε - m / M)²)`.
* `Papers.arxiv_2212_11862.prob_outsideCount_le_of_tail_ge`: fixed-set Hoeffding lower-tail
  p-value bound.
* `Papers.arxiv_2212_11862.prob_twoSample_lt_cbRank_and_outsideCount_le`: repaired Lemma 3.2
  for any fixed `K` and fixed cutoff `m₀ ≤ M ε` (valid for any first-sample selection rule
  of size `≤ K`).
* `Papers.arxiv_2212_11862.alg1_soundness_tail`,
  `Papers.arxiv_2212_11862.alg1_soundness_cbRank`:
  exact soundness of Algorithm 1 without a union bound over `i`, proving that the probability
  of returning `F = true` with an underestimated `CB_ε`-rank (or tail mass `> ε`) is at most
  `p_m`.
-/

public section

namespace Papers.arxiv_2212_11862

open Cslib.Quantum Cslib.Probability.PMF Finset
open scoped BigOperators

section TwoSampleModel

variable {ι : Type*} [Fintype ι]

/-- Distribution of `M` independent computational-basis measurements of a normalized quantum
state `ψ`. -/
noncomputable def sampleBatchPMF (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (M : ℕ) :
    PMF (Fin M → ι) :=
  Cslib.Probability.PMF.pi (fun _ : Fin M ↦ Cslib.Quantum.measure ψ hψ)

/-- Joint distribution of two independent batches of `M` computational-basis measurements each
(`2M` total measurements, `main.tex:212, 237`). -/
noncomputable def twoSamplePMF (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (M : ℕ) :
    PMF ((Fin M → ι) × (Fin M → ι)) :=
  (sampleBatchPMF ψ hψ M).bind fun s₁ ↦
    (sampleBatchPMF ψ hψ M).map fun s₂ ↦ (s₁, s₂)

/-- Conditioning identity for `twoSamplePMF`: if for every first sample `s₁` the conditional
probability of `{s₂ | (s₁, s₂) ∈ E}` is at most `B`, then the joint probability of `E` is
at most `B`. -/
theorem twoSamplePMF_toOuterMeasure_le (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (M : ℕ)
    (E : Set ((Fin M → ι) × (Fin M → ι))) {B : ℝ}
    (hB : ∀ s₁ : Fin M → ι,
      ((sampleBatchPMF ψ hψ M).toOuterMeasure {s₂ | (s₁, s₂) ∈ E}).toReal ≤ B) :
    ((twoSamplePMF ψ hψ M).toOuterMeasure E).toReal ≤ B := by
  classical
  rw [toOuterMeasure_toReal_eq_sum_ite]
  have hrew : ∑ p : (Fin M → ι) × (Fin M → ι),
      (twoSamplePMF ψ hψ M p).toReal * (if p ∈ E then (1 : ℝ) else 0) =
      ∑ s₁ : Fin M → ι, (sampleBatchPMF ψ hψ M s₁).toReal *
        ((sampleBatchPMF ψ hψ M).toOuterMeasure {s₂ | (s₁, s₂) ∈ E}).toReal := by
    rw [twoSamplePMF, sum_bind_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    congr 1
    rw [sum_map_mul, toOuterMeasure_toReal_eq_sum_ite]
    rfl
  rw [hrew]
  exact sum_mul_le (sampleBatchPMF ψ hψ M) _ B hB

omit [Fintype ι] in
/-- Number of occurrences of bitstring `x` in sample batch `s`. -/
def sampleCount [DecidableEq ι] {M : ℕ} (s : Fin M → ι) (x : ι) : ℕ :=
  (Finset.univ.filter fun j : Fin M ↦ s j = x).card

omit [Fintype ι] in
/-- Number of outcomes in sample batch `s₂` that do NOT lie in the candidate subset `S`
(`main.tex:237, 698`). -/
def outsideCount [DecidableEq ι] {M : ℕ} (S : Finset ι) (s₂ : Fin M → ι) : ℕ :=
  (Finset.univ.filter fun j : Fin M ↦ s₂ j ∉ S).card

omit [Fintype ι] in
/-- `outsideCount S s₂` equals `M - ∑ x ∈ S, sampleCount s₂ x` (`main.tex:216-219, 698`). -/
theorem outsideCount_add_sum_sampleCount [DecidableEq ι] {M : ℕ} (S : Finset ι)
    (s₂ : Fin M → ι) :
    outsideCount S s₂ + ∑ x ∈ S, sampleCount s₂ x = M := by
  have hsum : ∑ x ∈ S, sampleCount s₂ x = (Finset.univ.filter fun j : Fin M ↦ s₂ j ∈ S).card := by
    simp only [sampleCount]
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hj; exact ⟨s₂ j, hj, rfl⟩
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hjx hjy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjx hjy
      exact hxy (hjx.symm.trans hjy)
  rw [hsum, outsideCount]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
    (p := fun j ↦ s₂ j ∈ S)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  omega

omit [Fintype ι] in
/-- Monotonicity of `outsideCount`: enlarging the candidate set `S` can only decrease the
number of misses. -/
theorem outsideCount_anti [DecidableEq ι] {M : ℕ} {S₁ S₂ : Finset ι} (hsub : S₁ ⊆ S₂)
    (s₂ : Fin M → ι) :
    outsideCount S₂ s₂ ≤ outsideCount S₁ s₂ := by
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact fun h1 ↦ hj (hsub h1)

/-- The Hoeffding upper-bound formula `exp(-2 M (ε - m / M)²)` (`main.tex:221, 239`). -/
noncomputable def hoeffdingBound (M : ℕ) (ε : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-2 * (M : ℝ) * (ε - (m : ℝ) / (M : ℝ)) ^ 2)

/-- **Core Hoeffding lower-tail bound (real threshold)**: for any candidate subset `S` whose
true outside probability satisfies `ε ≤ measureProb ψ Sᶜ`, any `M > 0`, and any threshold
`t ≤ M * ε`, the probability that `outsideCount S s₂ ≤ t` is at most
`exp(-2 M (ε - t / M)²)`. -/
theorem prob_outsideCount_le_real_of_tail_ge [DecidableEq ι] (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) {M : ℕ} (hM : 0 < M) {S : Finset ι} {ε t : ℝ}
    (htail : ε ≤ measureProb ψ Sᶜ) (ht : t ≤ (M : ℝ) * ε) :
    ((sampleBatchPMF ψ hψ M).toOuterMeasure
      {s₂ : Fin M → ι | (outsideCount S s₂ : ℝ) ≤ t}).toReal ≤
      Real.exp (-2 * (M : ℝ) * (ε - t / (M : ℝ)) ^ 2) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set γ : ℝ := ε - t / (M : ℝ)
  have hγ : 0 ≤ γ := by
    have hdiv : t / (M : ℝ) ≤ ε := (div_le_iff₀ hMpos).mpr (by linarith)
    linarith
  let score : Fin M → ι → ℝ := fun _ x ↦ if x ∉ S then 1 else 0
  have hscore_sum : ∀ s₂ : Fin M → ι,
      ∑ j : Fin M, score j (s₂ j) = (outsideCount S s₂ : ℝ) := by
    intro s₂
    simp only [score, outsideCount, Finset.sum_boole]
  have hmean : ∑ j : Fin M, ∑ x : ι, (Cslib.Quantum.measure ψ hψ x).toReal * score j x =
      (M : ℝ) * measureProb ψ Sᶜ := by
    have hinner : ∀ j : Fin M,
        ∑ x : ι, (Cslib.Quantum.measure ψ hψ x).toReal * score j x = measureProb ψ Sᶜ := by
      intro j
      simp only [score, measure_apply, ENNReal.toReal_ofReal (sq_nonneg _), mul_ite, mul_one,
        mul_zero, ← Finset.sum_filter, measureProb]
      congr 1
      ext x
      simp [Finset.mem_compl]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hhoeff := pi_sum_le_mean_sub_card_mul (fun _ : Fin M ↦ Cslib.Quantum.measure ψ hψ)
    score (fun _ x _ ↦ by
      dsimp only [score]
      split_ifs <;> simp) hγ
  simp only [hscore_sum, hmean, Fintype.card_fin] at hhoeff
  have hsub : {s₂ : Fin M → ι | (outsideCount S s₂ : ℝ) ≤ t} ⊆
      {s₂ : Fin M → ι | (outsideCount S s₂ : ℝ) ≤ (M : ℝ) * measureProb ψ Sᶜ - (M : ℝ) * γ} := by
    intro s₂ hs₂
    simp only [Set.mem_ofPred_eq] at hs₂ ⊢
    have hMt : (M : ℝ) * γ = (M : ℝ) * ε - t := by
      dsimp only [γ]
      field_simp
    have hMtail : (M : ℝ) * ε ≤ (M : ℝ) * measureProb ψ Sᶜ :=
      mul_le_mul_of_nonneg_left htail hMpos.le
    linarith
  have hmono : ((sampleBatchPMF ψ hψ M).toOuterMeasure
      {s₂ : Fin M → ι | (outsideCount S s₂ : ℝ) ≤ t}).toReal ≤
      ((sampleBatchPMF ψ hψ M).toOuterMeasure
        {s₂ : Fin M → ι |
          (outsideCount S s₂ : ℝ) ≤ (M : ℝ) * measureProb ψ Sᶜ - (M : ℝ) * γ}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((sampleBatchPMF ψ hψ M).toOuterMeasure.mono hsub)
  exact hmono.trans hhoeff

/-- **Fixed-set Hoeffding p-value bound (integer cutoff `m₀`)**: if `ε ≤ measureProb ψ Sᶜ`
and `m₀ ≤ M * ε`, then `Pr_{s₂}(outsideCount S s₂ ≤ m₀) ≤ hoeffdingBound M ε m₀`. -/
theorem prob_outsideCount_le_of_tail_ge [DecidableEq ι] (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) {M : ℕ} (hM : 0 < M) {S : Finset ι} {ε : ℝ} {m₀ : ℕ}
    (htail : ε ≤ measureProb ψ Sᶜ) (hm : (m₀ : ℝ) ≤ (M : ℝ) * ε) :
    ((sampleBatchPMF ψ hψ M).toOuterMeasure
      {s₂ : Fin M → ι | outsideCount S s₂ ≤ m₀}).toReal ≤ hoeffdingBound M ε m₀ := by
  have heq : {s₂ : Fin M → ι | outsideCount S s₂ ≤ m₀} =
      {s₂ : Fin M → ι | (outsideCount S s₂ : ℝ) ≤ (m₀ : ℝ)} := by
    ext s₂
    simp only [Set.mem_ofPred_eq, Nat.cast_le]
  rw [heq, hoeffdingBound]
  exact prob_outsideCount_le_real_of_tail_ge ψ hψ hM htail hm

/-- **Repaired Lemma 3.2 (conditional fixed-`K` p-value form, `le.CB^{(M)}easure`,
`main.tex:236-243`)**: for any fixed `1 ≤ K < CB_ε(|ψ⟩)`, any candidate subset `S` of size at
most `K` (in particular, the `K` most frequent outcomes from the first sampling), and any fixed
cutoff `m₀ ≤ M ε`, the probability over the independent second sampling that at most `m₀`
outcomes fall outside `S` is at most `exp(-2 M (ε - m₀ / M)²)`. -/
theorem prob_outsideCount_le_of_lt_cbRank [DecidableEq ι] (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) {M K m₀ : ℕ} (hM : 0 < M) (hK1 : 1 ≤ K) {ε : ℝ} (hε : 0 ≤ ε)
    (hK : K < cbRank ε ψ) {S : Finset ι} (hS : S.card ≤ K) (hm : (m₀ : ℝ) ≤ (M : ℝ) * ε) :
    ((sampleBatchPMF ψ hψ M).toOuterMeasure
      {s₂ : Fin M → ι | outsideCount S s₂ ≤ m₀}).toReal ≤ hoeffdingBound M ε m₀ := by
  have htail : ε < measureProb ψ Sᶜ :=
    lt_measureProb_compl_of_one_le_lt_cbRank hε hK1 hψ hK hS
  exact prob_outsideCount_le_of_tail_ge ψ hψ hM htail.le hm

/-- **Repaired Lemma 3.2 (joint two-sample form, `le.CB^{(M)}easure`, `main.tex:236-243`)**:
for any fixed `K ≥ 1`, any first-sample selection rule `X : (Fin M → ι) → Finset ι` returning
at most `K` outcomes, and any fixed cutoff `m₀ ≤ M ε`, the joint probability under two
independent `M`-shot samplings that `K < CB_ε(|ψ⟩)` and `outsideCount (X s₁) s₂ ≤ m₀` is at
most `exp(-2 M (ε - m₀ / M)²)`. -/
theorem prob_twoSample_lt_cbRank_and_outsideCount_le [DecidableEq ι] (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) {M K m₀ : ℕ} (hM : 0 < M) (hK1 : 1 ≤ K) {ε : ℝ} (hε : 0 ≤ ε)
    (X : (Fin M → ι) → Finset ι) (hX : ∀ s₁, (X s₁).card ≤ K) (hm : (m₀ : ℝ) ≤ (M : ℝ) * ε) :
    ((twoSamplePMF ψ hψ M).toOuterMeasure
      {p : (Fin M → ι) × (Fin M → ι) |
        K < cbRank ε ψ ∧ outsideCount (X p.1) p.2 ≤ m₀}).toReal ≤
      hoeffdingBound M ε m₀ := by
  refine twoSamplePMF_toOuterMeasure_le ψ hψ M _ fun s₁ ↦ ?_
  have hsimp : {s₂ : Fin M → ι |
      (s₁, s₂) ∈ {p : (Fin M → ι) × (Fin M → ι) |
        K < cbRank ε ψ ∧ outsideCount (X p.1) p.2 ≤ m₀}} =
      {s₂ : Fin M → ι | K < cbRank ε ψ ∧ outsideCount (X s₁) s₂ ≤ m₀} := rfl
  rw [hsimp]
  by_cases hK : K < cbRank ε ψ
  · have hset : {s₂ : Fin M → ι | K < cbRank ε ψ ∧ outsideCount (X s₁) s₂ ≤ m₀} =
        {s₂ : Fin M → ι | outsideCount (X s₁) s₂ ≤ m₀} := by
      ext s₂; simp [hK]
    rw [hset]
    exact prob_outsideCount_le_of_lt_cbRank ψ hψ hM hK1 hε hK (hX s₁) hm
  · have hset : {s₂ : Fin M → ι | K < cbRank ε ψ ∧ outsideCount (X s₁) s₂ ≤ m₀} = ∅ := by
      ext s₂; simp [hK]
    rw [hset, MeasureTheory.measure_empty, ENNReal.toReal_zero, hoeffdingBound]
    positivity

end TwoSampleModel

section Algorithm1

variable {ι : Type*} [LinearOrder ι]

/-- Distinct outcomes observed in the first sample `s₁`. -/
def observedFinset {M : ℕ} (s₁ : Fin M → ι) : Finset ι :=
  Finset.univ.image s₁

/-- Distinct outcomes observed in the first sample `s₁`, ordered in descending order of
empirical frequency (`alg:measurement`, lines 213–214). -/
def orderedObserved {M : ℕ} (s₁ : Fin M → ι) : List ι :=
  ((observedFinset s₁).sort (· ≤ ·)).mergeSort
    (fun a b ↦ decide (sampleCount s₁ b ≤ sampleCount s₁ a))

/-- `orderedObserved s₁` has no duplicate bitstrings. -/
theorem orderedObserved_nodup {M : ℕ} (s₁ : Fin M → ι) :
    (orderedObserved s₁).Nodup :=
  ((List.mergeSort_perm _ _).nodup_iff).mpr ((observedFinset s₁).sort_nodup (· ≤ ·))

/-- `orderedObserved s₁` is ordered in descending order of `sampleCount s₁` (`main.tex:214`). -/
theorem orderedObserved_pairwise_ge {M : ℕ} (s₁ : Fin M → ι) :
    (orderedObserved s₁).Pairwise (fun a b ↦ sampleCount s₁ b ≤ sampleCount s₁ a) := by
  have hp := List.pairwise_mergeSort
    (le := fun a b ↦ decide (sampleCount s₁ b ≤ sampleCount s₁ a))
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab)
    (fun a b ↦ by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact le_total _ _)
    ((observedFinset s₁).sort (· ≤ ·))
  exact hp.imp fun {a b} h ↦ of_decide_eq_true h

/-- The set `X_i` of the top `i` most frequent observed bitstrings from the first sample `s₁`
(`main.tex:214, 237, 680`). -/
def topObservedSet {M : ℕ} (s₁ : Fin M → ι) (i : ℕ) : Finset ι :=
  ((orderedObserved s₁).take i).toFinset

/-- `topObservedSet s₁ i` has cardinality at most `i`. -/
theorem card_topObservedSet_le {M : ℕ} (s₁ : Fin M → ι) (i : ℕ) :
    (topObservedSet s₁ i).card ≤ i :=
  (List.toFinset_card_le _).trans (List.length_take_le i _)

/-- `topObservedSet s₁ i` is monotone in `i`. -/
theorem topObservedSet_mono {M : ℕ} (s₁ : Fin M → ι) {i j : ℕ} (hij : i ≤ j) :
    topObservedSet s₁ i ⊆ topObservedSet s₁ j := by
  intro x hx
  rw [topObservedSet, List.mem_toFinset] at hx ⊢
  exact (List.take_prefix_take_left hij).subset hx

/-- Acceptance condition at iteration `i` of Algorithm 1 (`alg:measurement`, lines 220–222):
`m < M * ε` and `exp(-2 M (ε - m / M)²) < p_m`. -/
def alg1Accepts (M : ℕ) (ε pₘ : ℝ) (s₁ s₂ : Fin M → ι) (i : ℕ) : Prop :=
  let m := outsideCount (topObservedSet s₁ i) s₂
  (m : ℝ) < (M : ℝ) * ε ∧ hoeffdingBound M ε m < pₘ

private noncomputable def alg1Loop (M : ℕ) (ε pₘ : ℝ) (s₁ s₂ : Fin M → ι) (C : ℕ) :
    ℕ → ℝ → ℕ × ℝ × Bool
  | 0, lastP => (C, lastP, false)
  | rem + 1, lastP => by
      classical
      let i : ℕ := C - rem
      let m : ℕ := outsideCount (topObservedSet s₁ i) s₂
      exact if (m : ℝ) < (M : ℝ) * ε then
        let p : ℝ := hoeffdingBound M ε m
        if p < pₘ then (i, p, true)
        else alg1Loop M ε pₘ s₁ s₂ C rem p
      else alg1Loop M ε pₘ s₁ s₂ C rem lastP

/-- **Algorithm 1 (`alg:measurement`, `main.tex:199-233`)**: given measurement budget `M`,
precision `ε`, failure-probability threshold `p_m`, and two independent `M`-shot sample
batches `(s₁, s₂)`, returns `(K, p, F)` where `K` is the estimated `CB_ε`-rank, `p` is the
computed Hoeffding bound, and `F` is the success flag. -/
noncomputable def estimateCBRank (M : ℕ) (ε pₘ : ℝ) (s₁ s₂ : Fin M → ι) :
    ℕ × ℝ × Bool :=
  let C : ℕ := (orderedObserved s₁).length
  alg1Loop M ε pₘ s₁ s₂ C C 1

private theorem alg1Loop_spec (M : ℕ) (ε pₘ : ℝ) (s₁ s₂ : Fin M → ι) (C : ℕ) :
    ∀ (rem : ℕ), rem ≤ C → ∀ (lastP : ℝ),
      (alg1Loop M ε pₘ s₁ s₂ C rem lastP).2.2 = true →
        let K := (alg1Loop M ε pₘ s₁ s₂ C rem lastP).1
        C - rem + 1 ≤ K ∧ K ≤ C ∧ alg1Accepts M ε pₘ s₁ s₂ K ∧
          (alg1Loop M ε pₘ s₁ s₂ C rem lastP).2.1 =
            hoeffdingBound M ε (outsideCount (topObservedSet s₁ K) s₂)
  | 0, _, lastP, htrue => by
      simp [alg1Loop] at htrue
  | rem + 1, hrem, lastP, htrue => by
      classical
      unfold alg1Loop at htrue ⊢
      dsimp only at htrue ⊢
      split_ifs at htrue ⊢ with hm hp
      · refine ⟨by omega, by omega, ⟨hm, hp⟩, rfl⟩
      · have ih := alg1Loop_spec M ε pₘ s₁ s₂ C rem (by omega)
          (hoeffdingBound M ε (outsideCount (topObservedSet s₁ (C - rem)) s₂)) htrue
        refine ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2⟩
      · have ih := alg1Loop_spec M ε pₘ s₁ s₂ C rem (by omega) lastP htrue
        refine ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2⟩

/-- Whenever Algorithm 1 (`estimateCBRank`) returns `F = true`, the returned rank `K` satisfies
`1 ≤ K ≤ C`, the acceptance condition `alg1Accepts M ε pₘ s₁ s₂ K`, and
`p = hoeffdingBound M ε (outsideCount (topObservedSet s₁ K) s₂) < pₘ`. -/
theorem estimateCBRank_spec (M : ℕ) (ε pₘ : ℝ) (s₁ s₂ : Fin M → ι)
    (htrue : (estimateCBRank M ε pₘ s₁ s₂).2.2 = true) :
    let res := estimateCBRank M ε pₘ s₁ s₂
    1 ≤ res.1 ∧ res.1 ≤ (orderedObserved s₁).length ∧
      alg1Accepts M ε pₘ s₁ s₂ res.1 ∧
      res.2.1 = hoeffdingBound M ε (outsideCount (topObservedSet s₁ res.1) s₂) ∧
      res.2.1 < pₘ := by
  have h := alg1Loop_spec M ε pₘ s₁ s₂ (orderedObserved s₁).length (orderedObserved s₁).length
    le_rfl 1 htrue
  have hsub : (orderedObserved s₁).length - (orderedObserved s₁).length + 1 = 1 := by omega
  rw [hsub] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  change (alg1Loop M ε pₘ s₁ s₂ (orderedObserved s₁).length (orderedObserved s₁).length 1).2.1 < pₘ
  rw [h.2.2.2]
  exact h.2.2.1.2

/-- **Algorithm 1 Exact Soundness (tail-mass form, `alg:measurement` & `le.CB^{(M)}easure`)**:
under two independent `M`-shot samplings of a unit state `ψ` (`M ≥ 1`), for any `pₘ ∈ (0, 1]`,
the probability that Algorithm 1 succeeds (`F = true`) while selecting a top-`K` subset
missing more than `ε` probability mass is at most `pₘ` (with no union bound over `K`). -/
theorem alg1_soundness_tail [Fintype ι] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) {M : ℕ}
    (hM : 0 < M) {ε pₘ : ℝ} (hp₀ : 0 < pₘ) (hp₁ : pₘ ≤ 1) :
    ((twoSamplePMF ψ hψ M).toOuterMeasure
      {p : (Fin M → ι) × (Fin M → ι) |
        (estimateCBRank M ε pₘ p.1 p.2).2.2 = true ∧
        ε < measureProb ψ (topObservedSet p.1 (estimateCBRank M ε pₘ p.1 p.2).1)ᶜ}).toReal ≤
      pₘ := by
  refine twoSamplePMF_toOuterMeasure_le ψ hψ M _ fun s₁ ↦ ?_
  have hslice : {s₂ : Fin M → ι |
      (s₁, s₂) ∈ {p : (Fin M → ι) × (Fin M → ι) |
        (estimateCBRank M ε pₘ p.1 p.2).2.2 = true ∧
        ε < measureProb ψ (topObservedSet p.1 (estimateCBRank M ε pₘ p.1 p.2).1)ᶜ}} =
      {s₂ : Fin M → ι |
        (estimateCBRank M ε pₘ s₁ s₂).2.2 = true ∧
        ε < measureProb ψ (topObservedSet s₁ (estimateCBRank M ε pₘ s₁ s₂).1)ᶜ} := rfl
  rw [hslice]
  set C : ℕ := (orderedObserved s₁).length
  set Bad : Finset ℕ := (Finset.Icc 1 C).filter fun i ↦ ε < measureProb ψ (topObservedSet s₁ i)ᶜ
  by_cases hBad : Bad.Nonempty
  · set iMax : ℕ := Bad.max' hBad
    have hiMax_mem : iMax ∈ Bad := Finset.max'_mem Bad hBad
    have htail : ε < measureProb ψ (topObservedSet s₁ iMax)ᶜ :=
      (Finset.mem_filter.mp hiMax_mem).2
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hlog_nonpos : Real.log pₘ ≤ 0 := Real.log_nonpos hp₀.le hp₁
    set γ : ℝ := Real.sqrt ((-Real.log pₘ) / (2 * (M : ℝ)))
    have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
    set t : ℝ := (M : ℝ) * (ε - γ)
    have ht_le : t ≤ (M : ℝ) * ε := by
      dsimp only [t]
      nlinarith
    have hsub : {s₂ : Fin M → ι |
        (estimateCBRank M ε pₘ s₁ s₂).2.2 = true ∧
        ε < measureProb ψ (topObservedSet s₁ (estimateCBRank M ε pₘ s₁ s₂).1)ᶜ} ⊆
        {s₂ : Fin M → ι | (outsideCount (topObservedSet s₁ iMax) s₂ : ℝ) ≤ t} := by
      intro s₂ ⟨htrue, hmiss⟩
      simp only [Set.mem_ofPred_eq]
      have hspec := estimateCBRank_spec M ε pₘ s₁ s₂ htrue
      set K : ℕ := (estimateCBRank M ε pₘ s₁ s₂).1
      have hK_bad : K ∈ Bad := by
        simp only [Bad, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hspec.1, hspec.2.1⟩, hmiss⟩
      have hK_le : K ≤ iMax := Finset.le_max' Bad K hK_bad
      have hm_le : outsideCount (topObservedSet s₁ iMax) s₂ ≤
          outsideCount (topObservedSet s₁ K) s₂ :=
        outsideCount_anti (topObservedSet_mono s₁ hK_le) s₂
      have hmK_lt : (outsideCount (topObservedSet s₁ K) s₂ : ℝ) < (M : ℝ) * ε := hspec.2.2.1.1
      have hm_leR : (outsideCount (topObservedSet s₁ iMax) s₂ : ℝ) ≤
          (outsideCount (topObservedSet s₁ K) s₂ : ℝ) := Nat.cast_le.mpr hm_le
      have hgapK_pos : 0 < ε - (outsideCount (topObservedSet s₁ K) s₂ : ℝ) / (M : ℝ) := by
        have hdiv : (outsideCount (topObservedSet s₁ K) s₂ : ℝ) / (M : ℝ) < ε :=
          (div_lt_iff₀ hMpos).mpr (by linarith)
        linarith
      have hgap_ge : ε - (outsideCount (topObservedSet s₁ K) s₂ : ℝ) / (M : ℝ) ≤
          ε - (outsideCount (topObservedSet s₁ iMax) s₂ : ℝ) / (M : ℝ) := by
        have hdiv : (outsideCount (topObservedSet s₁ iMax) s₂ : ℝ) / (M : ℝ) ≤
            (outsideCount (topObservedSet s₁ K) s₂ : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right hm_leR hMpos.le
        linarith
      have hexp_lt : Real.exp (-2 * (M : ℝ) *
          (ε - (outsideCount (topObservedSet s₁ K) s₂ : ℝ) / (M : ℝ)) ^ 2) < pₘ :=
        hspec.2.2.1.2
      have hlog_lt : -2 * (M : ℝ) *
          (ε - (outsideCount (topObservedSet s₁ K) s₂ : ℝ) / (M : ℝ)) ^ 2 < Real.log pₘ := by
        rwa [← Real.lt_log_iff_exp_lt hp₀] at hexp_lt
      have hsq_ge : (-Real.log pₘ) / (2 * (M : ℝ)) ≤
          (ε - (outsideCount (topObservedSet s₁ iMax) s₂ : ℝ) / (M : ℝ)) ^ 2 := by
        have hsqK : (-Real.log pₘ) / (2 * (M : ℝ)) ≤
            (ε - (outsideCount (topObservedSet s₁ K) s₂ : ℝ) / (M : ℝ)) ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hsq_mono :
            (ε - (outsideCount (topObservedSet s₁ K) s₂ : ℝ) / (M : ℝ)) ^ 2 ≤
            (ε - (outsideCount (topObservedSet s₁ iMax) s₂ : ℝ) / (M : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hgapK_pos.le hgap_ge 2
        exact hsqK.trans hsq_mono
      have hγ_le : γ ≤ ε - (outsideCount (topObservedSet s₁ iMax) s₂ : ℝ) / (M : ℝ) := by
        rw [← Real.sqrt_sq (hgapK_pos.le.trans hgap_ge)]
        exact Real.sqrt_le_sqrt hsq_ge
      have hdiv_le : (outsideCount (topObservedSet s₁ iMax) s₂ : ℝ) / (M : ℝ) ≤ ε - γ := by
        linarith
      have hmul := (div_le_iff₀ hMpos).mp hdiv_le
      dsimp only [t]
      linarith
    have hmono : ((sampleBatchPMF ψ hψ M).toOuterMeasure
        {s₂ : Fin M → ι |
          (estimateCBRank M ε pₘ s₁ s₂).2.2 = true ∧
          ε < measureProb ψ (topObservedSet s₁ (estimateCBRank M ε pₘ s₁ s₂).1)ᶜ}).toReal ≤
        ((sampleBatchPMF ψ hψ M).toOuterMeasure
          {s₂ : Fin M → ι | (outsideCount (topObservedSet s₁ iMax) s₂ : ℝ) ≤ t}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((sampleBatchPMF ψ hψ M).toOuterMeasure.mono hsub)
    have hhoeff := prob_outsideCount_le_real_of_tail_ge ψ hψ hM htail.le ht_le
    have hexp_eq : Real.exp (-2 * (M : ℝ) * (ε - t / (M : ℝ)) ^ 2) = pₘ := by
      have hsub_t : ε - t / (M : ℝ) = γ := by
        dsimp only [t]
        field_simp
        ring
      rw [hsub_t]
      have hγsq : γ ^ 2 = (-Real.log pₘ) / (2 * (M : ℝ)) :=
        Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
      rw [hγsq]
      have harg : -2 * (M : ℝ) * ((-Real.log pₘ) / (2 * (M : ℝ))) = Real.log pₘ := by
        field_simp
      rw [harg, Real.exp_log hp₀]
    exact hmono.trans (hhoeff.trans_eq hexp_eq)
  · have hempty : {s₂ : Fin M → ι |
        (estimateCBRank M ε pₘ s₁ s₂).2.2 = true ∧
        ε < measureProb ψ (topObservedSet s₁ (estimateCBRank M ε pₘ s₁ s₂).1)ᶜ} = ∅ := by
      ext s₂
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro htrue hmiss
      have hspec := estimateCBRank_spec M ε pₘ s₁ s₂ htrue
      exact hBad ⟨(estimateCBRank M ε pₘ s₁ s₂).1, by
        simp only [Bad, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hspec.1, hspec.2.1⟩, hmiss⟩⟩
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    exact hp₀.le

/-- **Algorithm 1 Exact Soundness (`CB_ε`-rank form, `alg:measurement` & `le.CB^{(M)}easure`)**:
for any normalized state `ψ`, measurement budget `M ≥ 1`, precision `ε ≥ 0`, and failure
threshold `pₘ ∈ (0, 1]`, the probability that Algorithm 1 succeeds (`F = true`) and
underestimates the `CB_ε`-rank (`K < CB_ε(|ψ⟩)`) is at most `pₘ`. -/
theorem alg1_soundness_cbRank [Fintype ι] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) {M : ℕ}
    (hM : 0 < M) {ε pₘ : ℝ} (hε : 0 ≤ ε) (hp₀ : 0 < pₘ) (hp₁ : pₘ ≤ 1) :
    ((twoSamplePMF ψ hψ M).toOuterMeasure
      {p : (Fin M → ι) × (Fin M → ι) |
        (estimateCBRank M ε pₘ p.1 p.2).2.2 = true ∧
        (estimateCBRank M ε pₘ p.1 p.2).1 < cbRank ε ψ}).toReal ≤ pₘ := by
  have hsub : {p : (Fin M → ι) × (Fin M → ι) |
      (estimateCBRank M ε pₘ p.1 p.2).2.2 = true ∧
      (estimateCBRank M ε pₘ p.1 p.2).1 < cbRank ε ψ} ⊆
      {p : (Fin M → ι) × (Fin M → ι) |
        (estimateCBRank M ε pₘ p.1 p.2).2.2 = true ∧
        ε < measureProb ψ (topObservedSet p.1 (estimateCBRank M ε pₘ p.1 p.2).1)ᶜ} := by
    intro p ⟨htrue, hlt⟩
    refine ⟨htrue, ?_⟩
    have hspec := estimateCBRank_spec M ε pₘ p.1 p.2 htrue
    exact lt_measureProb_compl_of_one_le_lt_cbRank hε hspec.1 hψ hlt
      (card_topObservedSet_le p.1 _)
  have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((twoSamplePMF ψ hψ M).toOuterMeasure.mono hsub)
  exact hmono.trans (alg1_soundness_tail ψ hψ hM hp₀ hp₁)

end Algorithm1

section Lemma32Counterexample

/-- **Counterexample to literal fixed-`K` reading of Lemma 3.2 (`le.CB^{(M)}easure`,
`main.tex:236-240`)**: for `|ψ⟩ = (|0⟩ + |1⟩) / √2`, `ε = 1/4`, fixed `K = 1`, `M = 10`, and
observed `m = 0 < M ε`, we have `CB_{1/4}(|ψ⟩) = 2`, so the deterministic event `K < CB_ε(|ψ⟩)`
has probability `1` under `twoSamplePMF ψ hψ M` (and even conditioned on observing `m = 0`),
strictly exceeding `exp(-2 M (ε - m / M)²) = exp(-5/4) < 1`. -/
theorem cbRank_measure_literal_false :
    ∃ (ψ : Qubits 1) (hψ : ‖ψ‖ = 1),
      let ε : ℝ := 1 / 4
      let M : ℕ := 10
      let K : ℕ := 1
      let m : ℕ := 0
      (m : ℝ) < (M : ℝ) * ε ∧
      hoeffdingBound M ε m <
        ((twoSamplePMF ψ hψ M).toOuterMeasure
          {_p : (Fin M → (Fin 1 → Bool)) × (Fin M → (Fin 1 → Bool)) | K < cbRank ε ψ}).toReal := by
  let ψ : Qubits 1 := WithLp.toLp 2 fun _ : Fin 1 → Bool ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hcard : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hb : b 0
    · left; funext i; fin_cases i; exact hb
    · right; funext i; fin_cases i; exact hb
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦
    Bool.false_ne_true (congrFun h 0)
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, hcard, Finset.sum_pair hne]
      simp only [ψ, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg ψ]
  refine ⟨ψ, hψ, ?_, ?_⟩
  · norm_num
  · have hrank : 1 < cbRank (1 / 4 : ℝ) ψ := by
      by_contra hle
      push Not at hle
      rw [cbRank_le_iff (by norm_num) hψ, hasApproxCBRankAtMost_iff] at hle
      obtain ⟨φ, hφ, hfid⟩ := hle
      have hpos : 1 ≤ (cbSupport φ).card :=
        Finset.one_le_card.mpr (cbSupport_nonempty_of_norm_eq_one hφ.norm_eq_one)
      have hcard1 : (cbSupport φ).card = 1 := le_antisymm hφ.card_cbSupport_le hpos
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      have hφx : ‖φ.ofLp x‖ = 1 := by
        have hmp := measureProb_cbSupport φ
        rw [hx, hφ.norm_eq_one, one_pow, measureProb, Finset.sum_singleton] at hmp
        nlinarith [norm_nonneg (φ.ofLp x)]
      have hinner : ‖inner ℂ ψ φ‖ ^ 2 = 1 / 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        have hsum : ∑ y : Fin 1 → Bool, φ.ofLp y * star (ψ.ofLp y) =
            φ.ofLp x * star (ψ.ofLp x) := by
          refine Finset.sum_eq_single x (fun y _ hyx ↦ ?_) (fun h ↦ absurd (Finset.mem_univ x) h)
          have hy0 : φ.ofLp y = 0 := by
            have hnot : y ∉ cbSupport φ := by rw [hx, Finset.mem_singleton]; exact hyx
            rwa [mem_cbSupport_iff, not_not] at hnot
          rw [hy0, zero_mul]
        change ‖∑ y : Fin 1 → Bool, φ.ofLp y * star (ψ.ofLp y)‖ ^ 2 = 1 / 2
        rw [hsum, norm_mul, norm_star, hφx, one_mul]
        simp only [ψ, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [fidelity_eq_norm_inner_sq, hinner] at hfid
      norm_num at hfid
    have huniv :
        {_p : (Fin 10 → (Fin 1 → Bool)) × (Fin 10 → (Fin 1 → Bool)) | 1 < cbRank (1 / 4 : ℝ) ψ} =
        Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hrank
    have hprob1 : ((twoSamplePMF ψ hψ 10).toOuterMeasure Set.univ).toReal = 1 := by
      have h := toOuterMeasure_toReal_add_compl (twoSamplePMF ψ hψ 10) Set.univ
      rw [Set.compl_univ, MeasureTheory.measure_empty, ENNReal.toReal_zero, add_zero] at h
      exact h
    rw [huniv, hprob1, hoeffdingBound]
    have hneg : -2 * ((10 : ℕ) : ℝ) * (1 / 4 - ((0 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ 2 < 0 := by
      norm_num
    exact Real.exp_lt_one_iff.mpr hneg

/-- **Unconditional non-degenerate producer witness for `alg1Accepts`**: on the 4-dimensional
2-qubit basis `Fin 4` with `M = 16` shots alternating between `|00⟩` (`0`) and `|11⟩` (`3`),
`ε = 1/4`, and `pₘ = 1/2`, Algorithm 1 accepts at rank `i = 2` with `outsideCount = 0` and
`hoeffdingBound 16 (1/4) 0 = exp(-2) < 1/2`. -/
theorem alg1Accepts_witness_twoQubit :
    let s : Fin 16 → Fin 4 := fun j ↦ if j.val % 2 = 0 then 0 else 3
    alg1Accepts 16 (1 / 4 : ℝ) (1 / 2 : ℝ) s s 2 := by
  intro s
  have hobs : observedFinset s = {0, 3} := by
    ext x
    simp only [observedFinset, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      dsimp only [s]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by decide⟩, by decide⟩
      · exact ⟨⟨1, by decide⟩, by decide⟩
  have hperm := List.mergeSort_perm ((observedFinset s).sort (· ≤ ·))
    (fun a b ↦ decide (sampleCount s b ≤ sampleCount s a))
  have hlen : (orderedObserved s).length = 2 := by
    rw [orderedObserved, hperm.length_eq, Finset.length_sort, hobs]
    decide
  have htop : topObservedSet s 2 = {0, 3} := by
    ext x
    rw [topObservedSet, List.take_of_length_le hlen.le, List.mem_toFinset,
      orderedObserved, hperm.mem_iff, Finset.mem_sort, hobs]
  have hout : outsideCount (topObservedSet s 2) s = 0 := by
    rw [outsideCount, htop, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    simp only [not_not, Finset.mem_insert, Finset.mem_singleton, s]
    split_ifs <;> simp
  rw [alg1Accepts]
  change ((outsideCount (topObservedSet s 2) s : ℕ) : ℝ) < (16 : ℕ) * (1 / 4 : ℝ) ∧
    hoeffdingBound 16 (1 / 4 : ℝ) (outsideCount (topObservedSet s 2) s) < (1 / 2 : ℝ)
  rw [hout]
  refine ⟨by norm_num, ?_⟩
  rw [hoeffdingBound]
  have harg : -2 * ((16 : ℕ) : ℝ) * (1 / 4 - ((0 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) ^ 2 = -2 := by
    norm_num
  rw [harg, Real.exp_neg]
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hinv : (Real.exp 2)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
  linarith

end Lemma32Counterexample

end Papers.arxiv_2212_11862
