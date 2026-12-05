module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumaila Dembele, Gane Samb Lo, "The exact
   probability law for the approximated similarity from the Minhashing method",
   arXiv:2209.10031v2, https://arxiv.org/abs/2209.10031v2, DOI:
   https://doi.org/10.16929/as/2017.1199.100. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2209_10031.Defs
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Distributions.Hypergeometric.Symmetry
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Conditional Probability, Urn Expectation, and Strong Law for Jaccard Similarity

This module formalizes Sections 3.I, 3.II, and 3.III of Dembele and Lo (`arXiv:2209.10031`),
developing the conditional-probability interpretation of Jaccard similarity, the hypergeometric
urn model for normal similarity, and the strong law of large numbers with quantitative convergence
rates for empirical similarity estimation:

1. **Similarity as conditional probability**:
   `jaccardSim (S h) (S l)` equals the conditional probability of drawing a row with `1` in both
   columns `h` and `l` given that at least one column is `1` (`jaccardSim_eq_cond_prob` and
   `jaccardSim_eq_cond_prob_of_hasLaw`). For the accompanying remark, we prove the true Steinhaus
   metric triangle inequality for `jaccardDist` (`jaccardDist_triangle`), prove fixed-event
   conditional subadditivity (`cond_symmDiff_le_sum_of_fixed_event`), and construct concrete
   counterexamples showing that varying conditioning events across triples of sets break naive
   conditional-probability subadditivity (`exists_cond_subadditivity_failure` and
   `exists_distinct_union_conditioning_events`).
2. **Expected and normal similarity in the urn model**:
   We define the ordered urn draw `urnJointOrder` / `urnJointFirst` and the fair coin-flip
   symmetrized urn law `urnSymLaw` on `Finset U × Finset U`. Using `TauCeti`'s hypergeometric
   sampling and symmetry theorems, we identify the intersection-cardinality law
   (`urnIntersection_law_first`, `urnIntersection_law_sym`, `urnIntersection_sym_prob_eq`) and
   derive the exact expectation (`urn_expected_jaccardSim_eq`) and arbitrary integer moments
   (`urn_higher_moment_jaccardSim_eq`).
3. **Strong law and Chebyshev rate for empirical similarity**:
   We define the i.i.d. empirical Jaccard estimator `empiricalJaccard` and establish almost-sure
   convergence via the strong law of large numbers both for general ambient laws conditioned on
   `S₁ ∪ S₂` (`empiricalCondJaccard_tendsto_ae`, `empiricalCondJaccard_uniformOn_univ_tendsto_ae`)
   and for uniform sampling on `S₁ ∪ S₂` (`empiricalJaccard_tendsto_ae`). Using Chebyshev's
   inequality for binomial sums, we also establish the quantitative tail bound
   `empiricalJaccard_prob_rate_le` at rate `N^(-1/4)` (with tail bound `O(N^(-1/2))`).

## Main declarations

- `Papers.«arxiv-2209.10031».jaccardSim_eq_cond_prob`,
  `Papers.«arxiv-2209.10031».jaccardSim_eq_cond_prob_of_hasLaw`,
  `Papers.«arxiv-2209.10031».jaccardDist`,
  `Papers.«arxiv-2209.10031».jaccardDist_triangle`,
  `Papers.«arxiv-2209.10031».exists_cond_subadditivity_failure`.
- `Papers.«arxiv-2209.10031».urnJointOrder`,
  `Papers.«arxiv-2209.10031».urnJointFirst`,
  `Papers.«arxiv-2209.10031».urnSymLaw`,
  `Papers.«arxiv-2209.10031».urnSymIntersectionProb`,
  `Papers.«arxiv-2209.10031».urnIntersection_law_first`,
  `Papers.«arxiv-2209.10031».urnIntersection_sym_prob_eq`,
  `Papers.«arxiv-2209.10031».urn_expected_jaccardSim_eq`,
  `Papers.«arxiv-2209.10031».urn_higher_moment_jaccardSim_eq`.
- `Papers.«arxiv-2209.10031».empiricalJaccard`,
  `Papers.«arxiv-2209.10031».empiricalCondJaccard_tendsto_ae`,
  `Papers.«arxiv-2209.10031».empiricalJaccard_tendsto_ae`,
  `Papers.«arxiv-2209.10031».empiricalJaccard_chebyshev_le`,
  `Papers.«arxiv-2209.10031».empiricalJaccard_prob_rate_le`.

## Source correspondence

Source file: `main.tex` (Sections 3.I, 3.II, and 3.III):

- Section 3.I, Theorem `\label{t01}`: `jaccardSim_eq_cond_prob`,
  `jaccardSim_eq_cond_prob_of_hasLaw`, `isProbabilityMeasure_cond_reprMatrix_union`.
- Section 3.I, Remark after `\label{t01}`: `jaccardDist`, `jaccardDist_eq_cond_prob`,
  `jaccardDist_triangle`, `cond_symmDiff_le_sum_of_fixed_event`,
  `exists_cond_subadditivity_failure`, `exists_distinct_union_conditioning_events`.
- Section 3.II, Proposition (Eqs. `\label{sim01}`, `\label{sim02}`, `\label{esp}`):
  `urnJointOrder`, `urnJointFirst`, `urnSymLaw`, `urnSymIntersectionProb`,
  `map_card_inter_fixed_uniformOn_powersetCard`, `urnIntersection_law_first`,
  `urnIntersection_law_sym`, `urnIntersection_sym_prob_eq`,
  `jaccardSim_eq_card_inter_div_of_card`, `urn_expected_jaccardSim_eq`,
  `urn_higher_moment_jaccardSim_eq`.
- Section 3.III, Theorem `\label{gclaw}`: `empiricalJaccard`,
  `empiricalCondJaccard_tendsto_ae`, `empiricalCondJaccard_uniformOn_univ_tendsto_ae`,
  `empiricalJaccard_tendsto_ae`, `empiricalJaccard_chebyshev_le`,
  `empiricalJaccard_prob_rate_le`, `empiricalJaccard_prob_rate_tendsto`.

## Formalization notes

- In Section 3.II, Eqs. (`\label{sim01}`) and (`\label{sim02}`) write `C_m^n` and `C_k^n` in the
  denominators where `C_n^m` (`Nat.choose n m`) and `C_n^k` (`Nat.choose n k`) are meant. Moreover,
  the text states Eq. (`\label{sim02}`) as the `p`-th moment for all `p ≤ 1`, omitting the
  exponent `p` on the ratio `j / (m + k - j)` when `p ≠ 1`; here `urn_expected_jaccardSim_eq`
  proves Eq. (`\label{sim02}`) for the first moment `p = 1`, and `urn_higher_moment_jaccardSim_eq`
  supplies the exact formula with exponent `r` for all `r : ℕ`.
- In Section 3.III, Theorem `\label{gclaw}` draws independent fixed-size subsets `S_{1,n} ⊆ S₁`
  and `S_{2,n} ⊆ S₂`, which does not in general converge to `sim(S₁, S₂)` when `S₁` and `S₂`
  overlap properly; the faithful repaired theorem is formulated via i.i.d. sampling from
  `S₁ ∪ S₂` (or an ambient probability space conditioned on `S₁ ∪ S₂`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset Topology symmDiff

namespace Papers.arxiv_2209_10031

section SimilarityAsConditionalProbability

/-- For `0 < n`, Jaccard similarity between `S h` and `S l` equals the conditional probability
that a uniformly chosen row `i : Fin n` has `1` in both columns `h` and `l`, conditioned on the
event that the two-column sum at row `i` is at least `1`. When `S h ∪ S l = ∅`, both sides
totalize to `0`. -/
theorem jaccardSim_eq_cond_prob {m n : ℕ} (hn : 0 < n)
    (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (h l : Fin m) :
    jaccardSim (S h) (S l) =
      ((uniformOn (Set.univ : Set (Fin n)))[|
        {i : Fin n | 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l}]).real
          {i : Fin n | reprMatrix S σ i h = 1 ∧ reprMatrix S σ i l = 1} := by
  let s : Set (Fin n) := {i : Fin n | 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l}
  let t : Set (Fin n) := {i : Fin n | reprMatrix S σ i h = 1 ∧ reprMatrix S σ i l = 1}
  have hsub : t ⊆ s := fun i hi ↦ by
    simp only [t, s, Set.mem_ofPred_eq] at hi ⊢
    omega
  rw [ProbabilityTheory.cond_real_of_subset (MeasurableSet.of_discrete) hsub]
  have hs_coe :
      s = ((Finset.univ.filter fun i : Fin n ↦
        1 ≤ reprMatrix S σ i h + reprMatrix S σ i l : Finset (Fin n)) : Set (Fin n)) := by
    ext i
    simp [s]
  have ht_coe :
      t = ((Finset.univ.filter fun i : Fin n ↦
        reprMatrix S σ i h = 1 ∧ reprMatrix S σ i l = 1 : Finset (Fin n)) : Set (Fin n)) := by
    ext i
    simp [t]
  rw [hs_coe, ht_coe, Finset.uniformOn_univ_real_finset, Finset.uniformOn_univ_real_finset]
  have hcard_pos : (Fintype.card (Fin n) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast hn.ne'
  rw [← card_inter_eq_card_filter_reprMatrix S σ h l,
    ← card_union_eq_card_filter_one_le_reprMatrix_add S σ h l,
    jaccardSim_def]
  field_simp

/-- Random-variable form of `jaccardSim_eq_cond_prob` for any random row `X : Ω → Fin n` whose
law under `P` is uniform on `Set.univ`. -/
theorem jaccardSim_eq_cond_prob_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} (hn : 0 < n) {X : Ω → Fin n}
    (hX : HasLaw X (uniformOn (Set.univ : Set (Fin n))) P)
    (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (h l : Fin m) :
    jaccardSim (S h) (S l) =
      (P[|{ω : Ω | 1 ≤ reprMatrix S σ (X ω) h + reprMatrix S σ (X ω) l}]).real
        {ω : Ω | reprMatrix S σ (X ω) h = 1 ∧ reprMatrix S σ (X ω) l = 1} := by
  let s : Set (Fin n) := {i : Fin n | 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l}
  let t : Set (Fin n) := {i : Fin n | reprMatrix S σ i h = 1 ∧ reprMatrix S σ i l = 1}
  have hcond : HasLaw X ((uniformOn (Set.univ : Set (Fin n)))[|s]) (P[|X ⁻¹' s]) :=
    hX.cond MeasurableSet.of_discrete
  have hmeas_eq := hcond.measureReal_eq (p := fun i ↦ i ∈ t) MeasurableSet.of_discrete
  have hpre_s : X ⁻¹' s = {ω : Ω | 1 ≤ reprMatrix S σ (X ω) h + reprMatrix S σ (X ω) l} := rfl
  have hpre_t : {ω : Ω | X ω ∈ t} =
      {ω : Ω | reprMatrix S σ (X ω) h = 1 ∧ reprMatrix S σ (X ω) l = 1} := rfl
  rw [hpre_s, hpre_t] at hmeas_eq
  rw [jaccardSim_eq_cond_prob hn S σ h l, hmeas_eq]
  rfl

private lemma uniformOn_reprMatrix_union_ne_zero {m n : ℕ}
    (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (h l : Fin m)
    (hne : (S h ∪ S l).Nonempty) :
    uniformOn (Set.univ : Set (Fin n))
      {i : Fin n | 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l} ≠ 0 := by
  have hcoe :
      {i : Fin n | 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l} =
        ((Finset.univ.filter fun i : Fin n ↦
          1 ≤ reprMatrix S σ i h + reprMatrix S σ i l : Finset (Fin n)) : Set (Fin n)) := by
    ext i
    simp
  rw [hcoe, ← Finset.coe_univ, ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter]
  have hcard :
      0 < #(Finset.univ.filter fun i : Fin n ↦ 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l) := by
    rw [← card_union_eq_card_filter_one_le_reprMatrix_add S σ h l]
    exact hne.card_pos
  exact ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr hcard.ne', ENNReal.natCast_ne_top _⟩

/-- When `S h ∪ S l` is nonempty, conditioning the uniform row distribution on the event
`1 ≤ reprMatrix S σ i h + reprMatrix S σ i l` yields a probability measure. -/
theorem isProbabilityMeasure_cond_reprMatrix_union {m n : ℕ}
    (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (h l : Fin m)
    (hne : (S h ∪ S l).Nonempty) :
    IsProbabilityMeasure
      ((uniformOn (Set.univ : Set (Fin n)))[|
        {i : Fin n | 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l}]) :=
  ProbabilityTheory.cond_isProbabilityMeasure
    (uniformOn_reprMatrix_union_ne_zero S σ h l hne)

/-- Jaccard distance `1 - jaccardSim S₁ S₂` on finite sets. -/
noncomputable def jaccardDist {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α) : ℝ :=
  1 - jaccardSim S₁ S₂

/-- Definitional unfolding lemma for `jaccardDist`. -/
theorem jaccardDist_def {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α) :
    jaccardDist S₁ S₂ = 1 - jaccardSim S₁ S₂ := rfl

/-- Jaccard distance is always nonnegative. -/
theorem jaccardDist_nonneg {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α) :
    0 ≤ jaccardDist S₁ S₂ := by
  rw [jaccardDist_def]
  linarith [jaccardSim_le_one S₁ S₂]

/-- Jaccard distance is at most `1`. -/
theorem jaccardDist_le_one {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α) :
    jaccardDist S₁ S₂ ≤ 1 := by
  rw [jaccardDist_def]
  linarith [jaccardSim_nonneg S₁ S₂]

/-- Jaccard distance is symmetric in its two arguments. -/
theorem jaccardDist_comm {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α) :
    jaccardDist S₁ S₂ = jaccardDist S₂ S₁ := by
  rw [jaccardDist_def, jaccardDist_def, jaccardSim_comm]

/-- A nonempty finite set has Jaccard distance `0` to itself. -/
theorem jaccardDist_self_of_nonempty {α : Type*} [DecidableEq α] {S : Finset α}
    (h : S.Nonempty) : jaccardDist S S = 0 := by
  rw [jaccardDist_def, jaccardSim_self_of_nonempty h, sub_self]

/-- Jaccard distance vanishes if and only if `S₁ ∪ S₂` is nonempty and `S₁ = S₂`. -/
theorem jaccardDist_eq_zero_iff {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α) :
    jaccardDist S₁ S₂ = 0 ↔ (S₁ ∪ S₂).Nonempty ∧ S₁ = S₂ := by
  rw [jaccardDist_def, sub_eq_zero, eq_comm, jaccardSim_eq_one_iff]

/-- Symmetric-difference ratio expression for `jaccardDist` when `S₁ ∪ S₂` is nonempty. -/
theorem jaccardDist_eq_card_symmDiff_div {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    (hne : (S₁ ∪ S₂).Nonempty) :
    jaccardDist S₁ S₂ = (#(S₁ ∆ S₂) : ℝ) / #(S₁ ∪ S₂) := by
  have hpart : #(S₁ ∆ S₂) + #(S₁ ∩ S₂) = #(S₁ ∪ S₂) := by
    have hdisj : Disjoint (S₁ ∆ S₂) (S₁ ∩ S₂) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_symmDiff, Finset.mem_inter] at hx1 hx2
      rcases hx1 with ⟨_, hnx2⟩ | ⟨_, hnx1⟩
      · exact hnx2 hx2.2
      · exact hnx1 hx2.1
    have hunion : S₁ ∆ S₂ ∪ (S₁ ∩ S₂) = S₁ ∪ S₂ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcast : (#(S₁ ∆ S₂) : ℝ) + #(S₁ ∩ S₂) = #(S₁ ∪ S₂) := by
    exact_mod_cast hpart
  have hpos : (#(S₁ ∪ S₂) : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  rw [jaccardDist_def, jaccardSim_def, one_sub_div hpos]
  congr 1
  linarith

/-- For a nonempty pair `(S h, S l)`, `jaccardDist` equals the conditional probability that the
two-column row sum in `reprMatrix` is `1` given that it is at least `1`. -/
theorem jaccardDist_eq_cond_prob {m n : ℕ}
    (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (h l : Fin m)
    (hne : (S h ∪ S l).Nonempty) :
    jaccardDist (S h) (S l) =
      ((uniformOn (Set.univ : Set (Fin n)))[|
        {i : Fin n | 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l}]).real
          {i : Fin n | reprMatrix S σ i h + reprMatrix S σ i l = 1} := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hne.choose.isLt
  let μc : Measure (Fin n) :=
    (uniformOn (Set.univ : Set (Fin n)))[|
      {i : Fin n | 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l}]
  let _ : IsProbabilityMeasure μc := isProbabilityMeasure_cond_reprMatrix_union S σ h l hne
  let A : Set (Fin n) := {i : Fin n | reprMatrix S σ i h = 1 ∧ reprMatrix S σ i l = 1}
  let B : Set (Fin n) := {i : Fin n | reprMatrix S σ i h + reprMatrix S σ i l = 1}
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro i hiA hiB
    simp only [A, B, Set.mem_ofPred_eq] at hiA hiB
    omega
  have hunion : A ∪ B = {i : Fin n | 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l} := by
    ext i
    simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
    have h1 := reprMatrix_le_one S σ i h
    have h2 := reprMatrix_le_one S σ i l
    omega
  have hcond_self : μc.real (A ∪ B) = 1 := by
    rw [hunion, measureReal_def]
    have hne0 := uniformOn_reprMatrix_union_ne_zero S σ h l hne
    rw [show μc = (uniformOn (Set.univ : Set (Fin n)))[|
        {i : Fin n | 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l}] from rfl,
      ProbabilityTheory.cond_apply_self hne0 (measure_ne_top _ _), ENNReal.toReal_one]
  have hadd : μc.real A + μc.real B = 1 := by
    rw [← measureReal_union hdisj MeasurableSet.of_discrete, hcond_self]
  rw [jaccardDist_def, jaccardSim_eq_cond_prob hn S σ h l]
  change 1 - μc.real A = μc.real B
  linarith

private lemma div_le_add_div_add_of_le {x y r : ℝ} (hy : 0 < y) (hxy : x ≤ y) (hr : 0 ≤ r) :
    x / y ≤ (x + r) / (y + r) := by
  rw [div_le_div_iff₀ hy (by linarith)]
  nlinarith

private lemma card_union_inter_add_sdiff {α : Type*} [DecidableEq α] (A B C : Finset α) :
    #(A ∪ B) = #(A ∪ (B ∩ (A ∪ C))) + #(B \ (A ∪ C)) := by
  let B₁ := B ∩ (A ∪ C)
  let B₂ := B \ (A ∪ C)
  have hdisj : Disjoint (A ∪ B₁) B₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [B₁, B₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2
    tauto
  have hunion : (A ∪ B₁) ∪ B₂ = A ∪ B := by
    ext x
    simp only [B₁, B₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_symmDiff_inter_add_sdiff {α : Type*} [DecidableEq α] (A B C : Finset α) :
    #(A ∆ B) = #(A ∆ (B ∩ (A ∪ C))) + #(B \ (A ∪ C)) := by
  let B₁ := B ∩ (A ∪ C)
  let B₂ := B \ (A ∪ C)
  have hdisj : Disjoint (A ∆ B₁) B₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [B₁, B₂, Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_union] at hx1 hx2
    tauto
  have hunion : (A ∆ B₁) ∪ B₂ = A ∆ B := by
    ext x
    simp only [B₁, B₂, Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- Steinhaus triangle inequality for Jaccard distance: `jaccardDist` satisfies the triangle
inequality unconditionally on all finite sets. -/
theorem jaccardDist_triangle {α : Type*} [DecidableEq α] (A B C : Finset α) :
    jaccardDist A C ≤ jaccardDist A B + jaccardDist B C := by
  by_cases hA : A.Nonempty
  swap
  · have hAB : jaccardDist ∅ B = 1 := by simp [jaccardDist_def]
    have hAC : jaccardDist ∅ C = 1 := by simp [jaccardDist_def]
    rw [Finset.not_nonempty_iff_eq_empty.mp hA, hAB, hAC]
    linarith [jaccardDist_nonneg B C]
  by_cases hC : C.Nonempty
  swap
  · have hAC : jaccardDist A ∅ = 1 := by simp [jaccardDist_def]
    have hBC : jaccardDist B ∅ = 1 := by simp [jaccardDist_def]
    rw [Finset.not_nonempty_iff_eq_empty.mp hC, hAC, hBC]
    linarith [jaccardDist_nonneg A B]
  let B₁ : Finset α := B ∩ (A ∪ C)
  let r : ℕ := #(B \ (A ∪ C))
  have hAB_ne : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have hBC_ne : (B ∪ C).Nonempty := hC.mono Finset.subset_union_right
  have hAC_ne : (A ∪ C).Nonempty := hA.mono Finset.subset_union_left
  have hAB₁_ne : (A ∪ B₁).Nonempty := hA.mono Finset.subset_union_left
  have hB₁C_ne : (B₁ ∪ C).Nonempty := hC.mono Finset.subset_union_right
  have hAB_eq : (#(A ∪ B) : ℝ) = #(A ∪ B₁) + r := by
    exact_mod_cast card_union_inter_add_sdiff A B C
  have hDAB_eq : (#(A ∆ B) : ℝ) = #(A ∆ B₁) + r := by
    exact_mod_cast card_symmDiff_inter_add_sdiff A B C
  have hBC_eq : (#(B ∪ C) : ℝ) = #(C ∪ B₁) + r := by
    have hnat : #(B ∪ C) = #(C ∪ B₁) + r := by
      rw [Finset.union_comm B C, card_union_inter_add_sdiff C B A, Finset.union_comm C A]
    exact_mod_cast hnat
  have hDBC_eq : (#(B ∆ C) : ℝ) = #(C ∆ B₁) + r := by
    have hnat : #(B ∆ C) = #(C ∆ B₁) + r := by
      rw [symmDiff_comm B C, card_symmDiff_inter_add_sdiff C B A, Finset.union_comm C A]
    exact_mod_cast hnat
  have hAB₁_le : #(A ∪ B₁) ≤ #(A ∪ C) :=
    Finset.card_le_card (Finset.union_subset Finset.subset_union_left Finset.inter_subset_right)
  have hCB₁_le : #(C ∪ B₁) ≤ #(A ∪ C) :=
    Finset.card_le_card (Finset.union_subset Finset.subset_union_right Finset.inter_subset_right)
  have hDAB₁_le_U : #(A ∆ B₁) ≤ #(A ∪ B₁) := by
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
    tauto
  have hDCB₁_le_U : #(C ∆ B₁) ≤ #(C ∪ B₁) := by
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
    tauto
  have hAB₁_pos : (0 : ℝ) < #(A ∪ B₁) := by exact_mod_cast hAB₁_ne.card_pos
  have hCB₁_pos : (0 : ℝ) < #(C ∪ B₁) := by
    rw [Finset.union_comm]
    exact_mod_cast hB₁C_ne.card_pos
  have hAC_pos : (0 : ℝ) < #(A ∪ C) := by exact_mod_cast hAC_ne.card_pos
  have hstepAB : (#(A ∆ B₁) : ℝ) / #(A ∪ C) ≤ jaccardDist A B := by
    rw [jaccardDist_eq_card_symmDiff_div hAB_ne, hAB_eq, hDAB_eq]
    calc
      (#(A ∆ B₁) : ℝ) / #(A ∪ C)
        ≤ (#(A ∆ B₁) : ℝ) / #(A ∪ B₁) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hAB₁_pos (by exact_mod_cast hAB₁_le)
      _ ≤ ((#(A ∆ B₁) : ℝ) + r) / (#(A ∪ B₁) + r) :=
          div_le_add_div_add_of_le hAB₁_pos (by exact_mod_cast hDAB₁_le_U) (Nat.cast_nonneg _)
  have hstepBC : (#(C ∆ B₁) : ℝ) / #(A ∪ C) ≤ jaccardDist B C := by
    rw [jaccardDist_eq_card_symmDiff_div hBC_ne, hBC_eq, hDBC_eq]
    calc
      (#(C ∆ B₁) : ℝ) / #(A ∪ C)
        ≤ (#(C ∆ B₁) : ℝ) / #(C ∪ B₁) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hCB₁_pos (by exact_mod_cast hCB₁_le)
      _ ≤ ((#(C ∆ B₁) : ℝ) + r) / (#(C ∪ B₁) + r) :=
          div_le_add_div_add_of_le hCB₁_pos (by exact_mod_cast hDCB₁_le_U) (Nat.cast_nonneg _)
  have htri_card : #(A ∆ C) ≤ #(A ∆ B₁) + #(C ∆ B₁) := by
    have hsub : A ∆ C ⊆ A ∆ B₁ ∪ C ∆ B₁ := fun x hx ↦ by
      simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
      tauto
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [jaccardDist_eq_card_symmDiff_div hAC_ne]
  calc
    (#(A ∆ C) : ℝ) / #(A ∪ C)
      ≤ ((#(A ∆ B₁) : ℝ) + #(C ∆ B₁)) / #(A ∪ C) :=
        div_le_div_of_nonneg_right (by exact_mod_cast htri_card) hAC_pos.le
    _ = (#(A ∆ B₁) : ℝ) / #(A ∪ C) + (#(C ∆ B₁) : ℝ) / #(A ∪ C) := add_div _ _ _
    _ ≤ jaccardDist A B + jaccardDist B C := add_le_add hstepAB hstepBC

/-- On any fixed conditioning event `E`, the conditional probabilities of symmetric differences
satisfy the triangle inequality by finite subadditivity of `μ[|E]`. -/
theorem cond_symmDiff_le_sum_of_fixed_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E A B C : Set Ω) :
    (μ[|E]).real (A ∆ C) ≤ (μ[|E]).real (A ∆ B) + (μ[|E]).real (B ∆ C) := by
  have hsub : A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := symmDiff_triangle A B C
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Varying the conditioning event across pairs breaks naive conditional-probability subadditivity:
there exist events `A₁₂ ⊆ E₁₂`, `A₂₃ ⊆ E₂₃`, and `A₁₃ ⊆ E₁₃` satisfying `A₁₃ ⊆ A₁₂ ∪ A₂₃` and
strictly positive conditioning probabilities under `uniformOn Set.univ` on `Fin 3`, yet
`(μ[|E₁₃]).real A₁₃ > (μ[|E₁₂]).real A₁₂ + (μ[|E₂₃]).real A₂₃`. -/
theorem exists_cond_subadditivity_failure :
    ∃ (E₁₂ E₂₃ E₁₃ A₁₂ A₂₃ A₁₃ : Set (Fin 3)),
      let μ : Measure (Fin 3) := uniformOn Set.univ
      A₁₂ ⊆ E₁₂ ∧ A₂₃ ⊆ E₂₃ ∧ A₁₃ ⊆ E₁₃ ∧ A₁₃ ⊆ A₁₂ ∪ A₂₃ ∧
        0 < μ.real E₁₂ ∧ 0 < μ.real E₂₃ ∧ 0 < μ.real E₁₃ ∧
        (μ[|E₁₂]).real A₁₂ + (μ[|E₂₃]).real A₂₃ < (μ[|E₁₃]).real A₁₃ := by
  let E₁₂ : Set (Fin 3) := Set.univ
  let E₂₃ : Set (Fin 3) := Set.univ
  let E₁₃ : Set (Fin 3) := ({0, 1} : Finset (Fin 3))
  let A₁₂ : Set (Fin 3) := ({0} : Finset (Fin 3))
  let A₂₃ : Set (Fin 3) := ({1} : Finset (Fin 3))
  let A₁₃ : Set (Fin 3) := ({0, 1} : Finset (Fin 3))
  refine ⟨E₁₂, E₂₃, E₁₃, A₁₂, A₂₃, A₁₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.subset_univ _
  · exact Set.subset_univ _
  · exact Set.Subset.rfl
  · intro x hx
    simp only [A₁₃, A₁₂, A₂₃, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    exact hx
  · rw [show E₁₂ = ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) by simp [E₁₂],
      Finset.uniformOn_univ_real_finset]
    norm_num
  · rw [show E₂₃ = ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) by simp [E₂₃],
      Finset.uniformOn_univ_real_finset]
    norm_num
  · rw [Finset.uniformOn_univ_real_finset]
    norm_num
  · have h12 :
        ((uniformOn (Set.univ : Set (Fin 3)))[|E₁₂]).real A₁₂ = 1 / 3 := by
      rw [ProbabilityTheory.cond_univ, Finset.uniformOn_univ_real_finset]
      norm_num [A₁₂]
    have h23 :
        ((uniformOn (Set.univ : Set (Fin 3)))[|E₂₃]).real A₂₃ = 1 / 3 := by
      rw [ProbabilityTheory.cond_univ, Finset.uniformOn_univ_real_finset]
      norm_num [A₂₃]
    have h13 :
        ((uniformOn (Set.univ : Set (Fin 3)))[|E₁₃]).real A₁₃ = 1 := by
      rw [ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete Set.Subset.rfl,
        Finset.uniformOn_univ_real_finset]
      norm_num [E₁₃]
    linarith

/-- Witness on `Fin 3` under the identity permutation of three sets `(S 0, S 1, S 2)` whose
pairwise union-conditioning events `{i | 1 ≤ reprMatrix S 1 i h + reprMatrix S 1 i l}` from
`jaccardSim_eq_cond_prob` are pairwise distinct. -/
theorem exists_distinct_union_conditioning_events :
    ∃ (S : Fin 3 → Finset (Fin 3)),
      let E (h l : Fin 3) : Set (Fin 3) :=
        {i : Fin 3 | 1 ≤ reprMatrix S 1 i h + reprMatrix S 1 i l}
      E 0 1 ≠ E 1 2 ∧ E 1 2 ≠ E 0 2 ∧ E 0 1 ≠ E 0 2 := by
  let S : Fin 3 → Finset (Fin 3) := fun j ↦ {j}
  refine ⟨S, ?_, ?_, ?_⟩ <;> intro h <;> dsimp only at h
  · have h0 : (0 : Fin 3) ∈ {i : Fin 3 | 1 ≤ reprMatrix S 1 i 0 + reprMatrix S 1 i 1} := by
      simp [one_le_reprMatrix_add_iff, S]
    rw [h] at h0
    simp [one_le_reprMatrix_add_iff, S] at h0
  · have h1 : (1 : Fin 3) ∈ {i : Fin 3 | 1 ≤ reprMatrix S 1 i 1 + reprMatrix S 1 i 2} := by
      simp [one_le_reprMatrix_add_iff, S]
    rw [h] at h1
    simp [one_le_reprMatrix_add_iff, S] at h1
  · have h0 : (1 : Fin 3) ∈ {i : Fin 3 | 1 ≤ reprMatrix S 1 i 0 + reprMatrix S 1 i 1} := by
      simp [one_le_reprMatrix_add_iff, S]
    rw [h] at h0
    simp [one_le_reprMatrix_add_iff, S] at h0

end SimilarityAsConditionalProbability

section ExpectedOrNormalSimilarity

/-- Ordered urn draw of a `k`-element subset followed by an independent `m`-element subset of a
finite urn `U`. -/
noncomputable def urnJointOrder (U : Type*) [Fintype U] (k m : ℕ) :
    Measure (Finset U × Finset U) :=
  (uniformOn ((Finset.univ : Finset U).powersetCard k : Set (Finset U))).prod
    (uniformOn ((Finset.univ : Finset U).powersetCard m : Set (Finset U)))

/-- Definitional unfolding lemma for `urnJointOrder`. -/
theorem urnJointOrder_def (U : Type*) [Fintype U] (k m : ℕ) :
    urnJointOrder U k m =
      (uniformOn ((Finset.univ : Finset U).powersetCard k : Set (Finset U))).prod
        (uniformOn ((Finset.univ : Finset U).powersetCard m : Set (Finset U))) := rfl

/-- Ordered urn draw on the canonical `n`-element urn `Fin n`. -/
noncomputable def urnJointFirst (n k m : ℕ) :
    Measure (Finset (Fin n) × Finset (Fin n)) :=
  urnJointOrder (Fin n) k m

/-- Definitional unfolding lemma for `urnJointFirst`. -/
theorem urnJointFirst_def (n k m : ℕ) :
    urnJointFirst n k m = urnJointOrder (Fin n) k m := rfl

/-- Fair coin-flip symmetrized urn law on `Finset U × Finset U`, assigning weight `1 / 2` to
picking sizes `(k, m)` first and weight `1 / 2` to picking `(m, k)` first. -/
noncomputable def urnSymLaw (U : Type*) [Fintype U] (k m : ℕ) :
    Measure (Finset U × Finset U) :=
  (1 / 2 : ℝ≥0∞) • urnJointOrder U k m + (1 / 2 : ℝ≥0∞) • urnJointOrder U m k

/-- Definitional unfolding lemma for `urnSymLaw`. -/
theorem urnSymLaw_def (U : Type*) [Fintype U] (k m : ℕ) :
    urnSymLaw U k m =
      (1 / 2 : ℝ≥0∞) • urnJointOrder U k m + (1 / 2 : ℝ≥0∞) • urnJointOrder U m k := rfl

/-- The symmetrized urn law is symmetric in the two subset sizes `k` and `m`. -/
theorem urnSymLaw_comm (U : Type*) [Fintype U] (k m : ℕ) :
    urnSymLaw U k m = urnSymLaw U m k := by
  rw [urnSymLaw_def, urnSymLaw_def, add_comm]

/-- Symmetrized hypergeometric mass at intersection size `j` for subsets of sizes `k` and `m`
drawn from an `n`-element urn. -/
noncomputable def urnSymIntersectionProb (n k m j : ℕ) : ℝ :=
  if j ≤ min k m then
    (1 / 2 : ℝ) *
      (((k.choose j : ℝ) * ((n - k).choose (m - j) : ℝ) / (n.choose m : ℝ)) +
       ((m.choose j : ℝ) * ((n - m).choose (k - j) : ℝ) / (n.choose k : ℝ)))
  else 0

/-- Definitional unfolding lemma for `urnSymIntersectionProb`. -/
theorem urnSymIntersectionProb_def (n k m j : ℕ) :
    urnSymIntersectionProb n k m j =
      if j ≤ min k m then
        (1 / 2 : ℝ) *
          (((k.choose j : ℝ) * ((n - k).choose (m - j) : ℝ) / (n.choose m : ℝ)) +
           ((m.choose j : ℝ) * ((n - m).choose (k - j) : ℝ) / (n.choose k : ℝ)))
      else 0 := rfl

private lemma powersetCard_univ_nonempty {U : Type*} [Fintype U] {k : ℕ}
    (hk : k ≤ Fintype.card U) :
    ((Finset.univ : Finset U).powersetCard k : Set (Finset U)).Nonempty := by
  have hpos : 0 < #((Finset.univ : Finset U).powersetCard k) := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hk
  exact Finset.card_pos.mp hpos

private lemma isProbabilityMeasure_uniformOn_powersetCard (U : Type*) [Fintype U]
    {k : ℕ} (hk : k ≤ Fintype.card U) :
    IsProbabilityMeasure
      (uniformOn ((Finset.univ : Finset U).powersetCard k : Set (Finset U))) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn
    ((Finset.univ : Finset U).powersetCard k).finite_toSet (powersetCard_univ_nonempty hk)

/-- For `k, m ≤ Fintype.card U`, `urnJointOrder U k m` is a probability measure. -/
theorem isProbabilityMeasure_urnJointOrder (U : Type*) [Fintype U]
    {k m : ℕ} (hk : k ≤ Fintype.card U) (hm : m ≤ Fintype.card U) :
    IsProbabilityMeasure (urnJointOrder U k m) := by
  let _ := isProbabilityMeasure_uniformOn_powersetCard U hk
  let _ := isProbabilityMeasure_uniformOn_powersetCard U hm
  rw [urnJointOrder_def]
  infer_instance

/-- For `k, m ≤ Fintype.card U`, `urnSymLaw U k m` is a probability measure. -/
theorem isProbabilityMeasure_urnSymLaw (U : Type*) [Fintype U]
    {k m : ℕ} (hk : k ≤ Fintype.card U) (hm : m ≤ Fintype.card U) :
    IsProbabilityMeasure (urnSymLaw U k m) := by
  let _ := isProbabilityMeasure_urnJointOrder U hk hm
  let _ := isProbabilityMeasure_urnJointOrder U hm hk
  refine ⟨?_⟩
  rw [urnSymLaw_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- Given a fixed `k`-element subset `X ⊆ U`, the intersection cardinality `#(X ∩ Y)` with a
uniformly chosen `m`-element subset `Y ⊆ U` has the hypergeometric law. -/
theorem map_card_inter_fixed_uniformOn_powersetCard {U : Type*} [Fintype U] [DecidableEq U]
    {X : Finset U} {k m : ℕ} (hX : #X = k) :
    (uniformOn ((Finset.univ : Finset U).powersetCard m : Set (Finset U))).map
        (fun Y ↦ #(X ∩ Y)) =
      TauCeti.Probability.hypergeometricMeasure (Fintype.card U) k m := by
  have hfun : (fun Y : Finset U ↦ #(X ∩ Y)) = fun Y ↦ #(Y ∩ X) := by
    funext Y
    rw [Finset.inter_comm]
  rw [hfun, Finset.map_card_inter_uniformOn_powersetCard Finset.univ X m,
    Finset.card_univ, Finset.univ_inter, hX]

/-- Under the ordered urn draw `urnJointOrder U k m`, the intersection size `#(p.1 ∩ p.2)` follows
the hypergeometric law `hypergeometricMeasure (Fintype.card U) k m`. -/
theorem urnIntersection_law_order (U : Type*) [Fintype U] [DecidableEq U]
    {k m : ℕ} (hk : k ≤ Fintype.card U) (hm : m ≤ Fintype.card U) :
    (urnJointOrder U k m).map (fun p ↦ #(p.1 ∩ p.2)) =
      TauCeti.Probability.hypergeometricMeasure (Fintype.card U) k m := by
  let μk : Measure (Finset U) :=
    uniformOn ((Finset.univ : Finset U).powersetCard k : Set (Finset U))
  let μm : Measure (Finset U) :=
    uniformOn ((Finset.univ : Finset U).powersetCard m : Set (Finset U))
  let _ := isProbabilityMeasure_uniformOn_powersetCard U hk
  let _ := isProbabilityMeasure_uniformOn_powersetCard U hm
  have hmeas : Measurable (fun p : Finset U × Finset U ↦ #(p.1 ∩ p.2)) :=
    measurable_of_countable _
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton j), urnJointOrder_def,
    Measure.prod_apply (hmeas (measurableSet_singleton j))]
  have hae :
      (fun X : Finset U ↦ μm (Prod.mk X ⁻¹' ((fun p : Finset U × Finset U ↦ #(p.1 ∩ p.2)) ⁻¹'
        {j}))) =ᵐ[μk]
        fun _ ↦ TauCeti.Probability.hypergeometricMeasure (Fintype.card U) k m {j} := by
    filter_upwards [ProbabilityTheory.ae_cond_mem
      ((Finset.univ : Finset U).powersetCard k).measurableSet] with X hX
    have hXcard : #X = k := (Finset.mem_powersetCard.mp hX).2
    have hpre :
        Prod.mk X ⁻¹' ((fun p : Finset U × Finset U ↦ #(p.1 ∩ p.2)) ⁻¹' {j}) =
          (fun Y : Finset U ↦ #(X ∩ Y)) ⁻¹' {j} := rfl
    rw [hpre, ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton j),
      map_card_inter_fixed_uniformOn_powersetCard hXcard]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- Under the ordered urn draw `urnJointFirst n k m` on `Fin n`, `#(p.1 ∩ p.2)` has law
`hypergeometricMeasure n k m`. -/
theorem urnIntersection_law_first {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ n) :
    (urnJointFirst n k m).map (fun p ↦ #(p.1 ∩ p.2)) =
      TauCeti.Probability.hypergeometricMeasure n k m := by
  rw [urnJointFirst_def]
  simpa [Fintype.card_fin] using
    urnIntersection_law_order (Fin n) (by simpa using hk) (by simpa using hm)

/-- Under the symmetrized urn law `urnSymLaw U k m`, `#(p.1 ∩ p.2)` also has the hypergeometric
law `hypergeometricMeasure (Fintype.card U) k m`. -/
theorem urnIntersection_law_sym (U : Type*) [Fintype U] [DecidableEq U]
    {k m : ℕ} (hk : k ≤ Fintype.card U) (hm : m ≤ Fintype.card U) :
    (urnSymLaw U k m).map (fun p ↦ #(p.1 ∩ p.2)) =
      TauCeti.Probability.hypergeometricMeasure (Fintype.card U) k m := by
  have hmeas : Measurable (fun p : Finset U × Finset U ↦ #(p.1 ∩ p.2)) :=
    measurable_of_countable _
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton j), urnSymLaw_def, add_apply,
    smul_apply, smul_apply, ← Measure.map_apply hmeas (measurableSet_singleton j),
    ← Measure.map_apply hmeas (measurableSet_singleton j),
    urnIntersection_law_order U hk hm, urnIntersection_law_order U hm hk,
    TauCeti.Probability.hypergeometricMeasure_comm (Fintype.card U) m k,
    ← add_smul, ENNReal.add_halves, one_smul]

/-- Exact symmetrized hypergeometric formula for the probability `(urnSymLaw U k m).real
{p | #(p.1 ∩ p.2) = j}`. -/
theorem urnIntersection_sym_prob_eq (U : Type*) [Fintype U] [DecidableEq U]
    {k m : ℕ} (hk : k ≤ Fintype.card U) (hm : m ≤ Fintype.card U) (j : ℕ) :
    (urnSymLaw U k m).real {p | #(p.1 ∩ p.2) = j} =
      urnSymIntersectionProb (Fintype.card U) k m j := by
  let _ := isProbabilityMeasure_urnJointOrder U hk hm
  let _ := isProbabilityMeasure_urnJointOrder U hm hk
  let _ := isProbabilityMeasure_urnSymLaw U hk hm
  let A : Set (Finset U × Finset U) := {p | #(p.1 ∩ p.2) = j}
  have hA : A = (fun p : Finset U × Finset U ↦ #(p.1 ∩ p.2)) ⁻¹' {j} := rfl
  have hmeas : Measurable (fun p : Finset U × Finset U ↦ #(p.1 ∩ p.2)) :=
    measurable_of_countable _
  have h1 : (urnJointOrder U k m).real A =
      (TauCeti.Probability.hypergeometricMeasure (Fintype.card U) k m).real {j} := by
    rw [measureReal_def, hA, ← Measure.map_apply hmeas (measurableSet_singleton j),
      urnIntersection_law_order U hk hm, measureReal_def]
  have h2 : (urnJointOrder U m k).real A =
      (TauCeti.Probability.hypergeometricMeasure (Fintype.card U) m k).real {j} := by
    rw [measureReal_def, hA, ← Measure.map_apply hmeas (measurableSet_singleton j),
      urnIntersection_law_order U hm hk, measureReal_def]
  have hsum :
      (urnSymLaw U k m).real A =
        (1 / 2 : ℝ) * ((urnJointOrder U k m).real A + (urnJointOrder U m k).real A) := by
    rw [measureReal_def, urnSymLaw_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_add
        (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
        (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    ring
  rw [hsum, h1, h2, TauCeti.Probability.hypergeometricMeasure_real_singleton hk j,
    TauCeti.Probability.hypergeometricMeasure_real_singleton hm j, urnSymIntersectionProb_def]
  by_cases hj : j ≤ min k m
  · have hjk : j ≤ k := hj.trans (min_le_left _ _)
    have hjm : j ≤ m := hj.trans (min_le_right _ _)
    simp [hj, hjk, hjm]
  · rcases min_lt_iff.mp (Nat.lt_of_not_ge hj) with hkj | hmj
    · simp [hj, not_le.mpr hkj, Nat.choose_eq_zero_of_lt hkj]
    · simp [hj, not_le.mpr hmj, Nat.choose_eq_zero_of_lt hmj]

/-- Specialization of `jaccardSim_eq_card_inter_div_add_sub` when `#X = m` and `#Y = k`. -/
theorem jaccardSim_eq_card_inter_div_of_card {α : Type*} [DecidableEq α]
    {X Y : Finset α} {m k : ℕ} (hX : #X = m) (hY : #Y = k) :
    jaccardSim X Y = (#(X ∩ Y) : ℝ) / ((m : ℝ) + k - #(X ∩ Y)) := by
  rw [jaccardSim_eq_card_inter_div_add_sub, hX, hY]

private lemma ae_cards_urnJointOrder (U : Type*) [Fintype U]
    {k m : ℕ} (hk : k ≤ Fintype.card U) (hm : m ≤ Fintype.card U) :
    ∀ᵐ p ∂urnJointOrder U k m, #p.1 = k ∧ #p.2 = m := by
  let μk : Measure (Finset U) :=
    uniformOn ((Finset.univ : Finset U).powersetCard k : Set (Finset U))
  let μm : Measure (Finset U) :=
    uniformOn ((Finset.univ : Finset U).powersetCard m : Set (Finset U))
  let _ := isProbabilityMeasure_uniformOn_powersetCard U hk
  let _ := isProbabilityMeasure_uniformOn_powersetCard U hm
  have hfst : ∀ᵐ p : Finset U × Finset U ∂(μk.prod μm), #p.1 = k := by
    have hmem : ∀ᵐ X ∂μk, X ∈ ((Finset.univ : Finset U).powersetCard k : Set (Finset U)) :=
      ProbabilityTheory.ae_cond_mem ((Finset.univ : Finset U).powersetCard k).measurableSet
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hmem] with p hp
    exact (Finset.mem_powersetCard.mp hp).2
  have hsnd : ∀ᵐ p : Finset U × Finset U ∂(μk.prod μm), #p.2 = m := by
    have hmem : ∀ᵐ Y ∂μm, Y ∈ ((Finset.univ : Finset U).powersetCard m : Set (Finset U)) :=
      ProbabilityTheory.ae_cond_mem ((Finset.univ : Finset U).powersetCard m).measurableSet
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hmem] with p hp
    exact (Finset.mem_powersetCard.mp hp).2
  filter_upwards [hfst, hsnd] with p hp1 hp2
  exact ⟨hp1, hp2⟩

private lemma urnJointOrder_moment_jaccardSim_eq (U : Type*) [Fintype U] [DecidableEq U]
    {k m : ℕ} (hk : k ≤ Fintype.card U) (hm : m ≤ Fintype.card U) (r : ℕ) :
    ∫ p, (jaccardSim p.1 p.2) ^ r ∂urnJointOrder U k m =
      ∑ j ∈ Finset.range (min k m + 1),
        ((j : ℝ) ^ r / ((m : ℝ) + k - j) ^ r) *
          ((k.choose j : ℝ) * ((Fintype.card U - k).choose (m - j) : ℝ) /
            ((Fintype.card U).choose m : ℝ)) := by
  let _ := isProbabilityMeasure_urnJointOrder U hk hm
  let g : ℕ → ℝ := fun j ↦ (j : ℝ) ^ r / ((m : ℝ) + k - j) ^ r
  have hae :
      (fun p : Finset U × Finset U ↦ (jaccardSim p.1 p.2) ^ r) =ᵐ[urnJointOrder U k m]
        fun p ↦ g (#(p.1 ∩ p.2)) := by
    filter_upwards [ae_cards_urnJointOrder U hk hm] with p hp
    rw [jaccardSim_eq_card_inter_div_of_card hp.1 hp.2, add_comm (k : ℝ) m, div_pow]
  rw [integral_congr_ae hae,
    ← integral_map (measurable_of_countable _).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable,
    urnIntersection_law_order U hk hm,
    TauCeti.Probability.integral_hypergeometricMeasure g hk]
  simp only [smul_eq_mul]
  have hsub : Finset.range (min k m + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_subset_range.mpr (Nat.add_le_add_right (min_le_right k m) 1)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hsub hj))
    rw [TauCeti.Probability.hypergeometricWeight_of_le hjm, ENNReal.toReal_div,
      ENNReal.toReal_mul]
    simp only [ENNReal.toReal_natCast]
    rw [mul_comm]
  · intro j hj1 hj2
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
    have hkj : k < j := by
      simp only [Finset.mem_range, not_lt] at hj2
      omega
    have hwt : TauCeti.Probability.hypergeometricWeight (Fintype.card U) k m j = 0 := by
      rw [TauCeti.Probability.hypergeometricWeight_of_le hjm, Nat.choose_eq_zero_of_lt hkj]
      simp
    simp [hwt]

/-- Compact moment formula for `(jaccardSim p.1 p.2) ^ r` under the symmetrized urn law in
terms of `urnSymIntersectionProb`. -/
theorem urn_moment_jaccardSim_eq_symProb (U : Type*) [Fintype U] [DecidableEq U]
    {k m : ℕ} (hk : k ≤ Fintype.card U) (hm : m ≤ Fintype.card U) (r : ℕ) :
    ∫ p, (jaccardSim p.1 p.2) ^ r ∂urnSymLaw U k m =
      ∑ j ∈ Finset.range (min k m + 1),
        ((j : ℝ) ^ r / ((m : ℝ) + k - j) ^ r) *
          urnSymIntersectionProb (Fintype.card U) k m j := by
  let _ := isProbabilityMeasure_urnJointOrder U hk hm
  let _ := isProbabilityMeasure_urnJointOrder U hm hk
  have hbound : ∀ p : Finset U × Finset U, ‖(jaccardSim p.1 p.2) ^ r‖ ≤ 1 := fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (jaccardSim_nonneg _ _) _)]
    exact pow_le_one₀ (jaccardSim_nonneg _ _) (jaccardSim_le_one _ _)
  have hint1 : Integrable (fun p : Finset U × Finset U ↦ (jaccardSim p.1 p.2) ^ r)
      ((1 / 2 : ℝ≥0∞) • urnJointOrder U k m) :=
    (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall hbound)).smul_measure (by simp)
  have hint2 : Integrable (fun p : Finset U × Finset U ↦ (jaccardSim p.1 p.2) ^ r)
      ((1 / 2 : ℝ≥0∞) • urnJointOrder U m k) :=
    (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall hbound)).smul_measure (by simp)
  rw [urnSymLaw_def, integral_add_measure hint1 hint2, integral_smul_measure,
    integral_smul_measure]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, smul_eq_mul, smul_eq_mul, urnJointOrder_moment_jaccardSim_eq U hk hm r,
    urnJointOrder_moment_jaccardSim_eq U hm hk r, min_comm m k]
  simp only [add_comm (k : ℝ) m]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjmin : j ≤ min k m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [urnSymIntersectionProb_def, ite_eq_left hjmin]
  ring

/-- Exact `r`-th integer moment of `jaccardSim` under the symmetrized urn law `urnSymLaw U k m`.
For `r = 1` this specializes to the expected Jaccard similarity; for general `r ≠ 1` it carries
the exponent `r` on both numerator and denominator of `j / (m + k - j)`. -/
theorem urn_higher_moment_jaccardSim_eq (U : Type*) [Fintype U] [DecidableEq U]
    {k m : ℕ} (hk : k ≤ Fintype.card U) (hm : m ≤ Fintype.card U) (r : ℕ) :
    ∫ p, (jaccardSim p.1 p.2) ^ r ∂urnSymLaw U k m =
      ∑ j ∈ Finset.range (min k m + 1),
        ((j : ℝ) ^ r / (2 * ((m : ℝ) + k - j) ^ r)) *
          (((k.choose j : ℝ) * ((Fintype.card U - k).choose (m - j) : ℝ) /
              ((Fintype.card U).choose m : ℝ)) +
           ((m.choose j : ℝ) * ((Fintype.card U - m).choose (k - j) : ℝ) /
              ((Fintype.card U).choose k : ℝ))) := by
  rw [urn_moment_jaccardSim_eq_symProb U hk hm r]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjmin : j ≤ min k m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [urnSymIntersectionProb_def, ite_eq_left hjmin]
  ring

/-- Expected (normal) Jaccard similarity under the symmetrized urn law `urnSymLaw U k m`, matching
the `p = 1` case of the urn expectation formula. -/
theorem urn_expected_jaccardSim_eq (U : Type*) [Fintype U] [DecidableEq U]
    {k m : ℕ} (hk : k ≤ Fintype.card U) (hm : m ≤ Fintype.card U) :
    ∫ p, jaccardSim p.1 p.2 ∂urnSymLaw U k m =
      ∑ j ∈ Finset.range (min k m + 1),
        ((j : ℝ) / (2 * ((m : ℝ) + k - j))) *
          (((k.choose j : ℝ) * ((Fintype.card U - k).choose (m - j) : ℝ) /
              ((Fintype.card U).choose m : ℝ)) +
           ((m.choose j : ℝ) * ((Fintype.card U - m).choose (k - j) : ℝ) /
              ((Fintype.card U).choose k : ℝ))) := by
  simpa using urn_higher_moment_jaccardSim_eq U hk hm 1

end ExpectedOrNormalSimilarity

section SLLNApproximatedSimilarity

/-- Empirical Jaccard similarity estimator formed from the first `N` samples of a sequence
`x : ℕ → α`, totalized to `0` when no sample hits `S₁ ∪ S₂`. -/
noncomputable def empiricalJaccard {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α)
    (N : ℕ) (x : ℕ → α) : ℝ :=
  (#((Finset.range N).filter fun t ↦ x t ∈ S₁ ∩ S₂) : ℝ) /
    (#((Finset.range N).filter fun t ↦ x t ∈ S₁ ∪ S₂) : ℝ)

/-- Definitional unfolding lemma for `empiricalJaccard`. -/
theorem empiricalJaccard_def {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α)
    (N : ℕ) (x : ℕ → α) :
    empiricalJaccard S₁ S₂ N x =
      (#((Finset.range N).filter fun t ↦ x t ∈ S₁ ∩ S₂) : ℝ) /
        (#((Finset.range N).filter fun t ↦ x t ∈ S₁ ∪ S₂) : ℝ) := rfl

/-- Strong law of large numbers for `empiricalJaccard` under an arbitrary ambient probability
measure `Q` assigning positive mass to `S₁ ∪ S₂`: almost surely, `empiricalJaccard S₁ S₂ N x`
converges to `Q.real (S₁ ∩ S₂) / Q.real (S₁ ∪ S₂)`. -/
theorem empiricalCondJaccard_tendsto_ae {α : Type*} [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (Q : Measure α) [IsProbabilityMeasure Q] (S₁ S₂ : Finset α)
    (hpos : 0 < Q.real ((S₁ ∪ S₂ : Finset α) : Set α)) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun N ↦ empiricalJaccard S₁ S₂ N x) atTop
        (𝓝 (Q.real ((S₁ ∩ S₂ : Finset α) : Set α) /
          Q.real ((S₁ ∪ S₂ : Finset α) : Set α))) := by
  let fInter : α → ℝ := Set.indicator ((S₁ ∩ S₂ : Finset α) : Set α) 1
  let fUnion : α → ℝ := Set.indicator ((S₁ ∪ S₂ : Finset α) : Set α) 1
  have hintInter : Integrable fInter Q :=
    (integrable_const (1 : ℝ)).indicator (S₁ ∩ S₂).measurableSet
  have hintUnion : Integrable fUnion Q :=
    (integrable_const (1 : ℝ)).indicator (S₁ ∪ S₂).measurableSet
  have hslInter := TauCeti.Probability.strong_law_ae_infinitePi Q hintInter
  have hslUnion := TauCeti.Probability.strong_law_ae_infinitePi Q hintUnion
  have hmeanInter : ∫ y, fInter y ∂Q = Q.real ((S₁ ∩ S₂ : Finset α) : Set α) := by
    rw [integral_indicator_one (S₁ ∩ S₂).measurableSet]
  have hmeanUnion : ∫ y, fUnion y ∂Q = Q.real ((S₁ ∪ S₂ : Finset α) : Set α) := by
    rw [integral_indicator_one (S₁ ∪ S₂).measurableSet]
  rw [hmeanInter] at hslInter
  rw [hmeanUnion] at hslUnion
  filter_upwards [hslInter, hslUnion] with x hxInter hxUnion
  have hdiv :
      Tendsto
        (fun N : ℕ ↦
          ((N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, fInter (x t)) /
            ((N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, fUnion (x t)))
        atTop
        (𝓝 (Q.real ((S₁ ∩ S₂ : Finset α) : Set α) /
          Q.real ((S₁ ∪ S₂ : Finset α) : Set α))) :=
    hxInter.div hxUnion hpos.ne'
  refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN0 : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hsumInter :
      ∑ t ∈ Finset.range N, fInter (x t) =
        (#((Finset.range N).filter fun t ↦ x t ∈ S₁ ∩ S₂) : ℝ) := by
    simp only [fInter, Set.indicator, Pi.one_apply, SetLike.mem_coe, Finset.sum_boole]
  have hsumUnion :
      ∑ t ∈ Finset.range N, fUnion (x t) =
        (#((Finset.range N).filter fun t ↦ x t ∈ S₁ ∪ S₂) : ℝ) := by
    simp only [fUnion, Set.indicator, Pi.one_apply, SetLike.mem_coe, Finset.sum_boole]
  simp only [empiricalJaccard_def, smul_eq_mul, hsumInter, hsumUnion,
    mul_div_mul_left _ _ hN0]

/-- Strong law specialization to uniform sampling on a finite ambient universe `α`: when
`(S₁ ∪ S₂).Nonempty`, `empiricalJaccard S₁ S₂ N x` converges almost surely to `jaccardSim S₁ S₂`
under i.i.d. uniform draws from `α`. -/
theorem empiricalCondJaccard_uniformOn_univ_tendsto_ae {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {S₁ S₂ : Finset α} (hne : (S₁ ∪ S₂).Nonempty) :
    let Q : Measure α := uniformOn (Set.univ : Set α)
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun N ↦ empiricalJaccard S₁ S₂ N x) atTop (𝓝 (jaccardSim S₁ S₂)) := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Nonempty α := ⟨hne.choose⟩
  let Q : Measure α := uniformOn (Set.univ : Set α)
  have hpos : 0 < Q.real ((S₁ ∪ S₂ : Finset α) : Set α) := by
    rw [Finset.uniformOn_univ_real_finset]
    exact div_pos (by exact_mod_cast hne.card_pos) (by exact_mod_cast Fintype.card_pos)
  have hlim :
      Q.real ((S₁ ∩ S₂ : Finset α) : Set α) / Q.real ((S₁ ∪ S₂ : Finset α) : Set α) =
        jaccardSim S₁ S₂ := by
    have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Finset.uniformOn_univ_real_finset, Finset.uniformOn_univ_real_finset, jaccardSim_def]
    field_simp
  have hmain := empiricalCondJaccard_tendsto_ae Q S₁ S₂ hpos
  rwa [hlim] at hmain

private lemma uniformOn_union_real_inter {α : Type*} [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (S₁ S₂ : Finset α) :
    (uniformOn ((S₁ ∪ S₂ : Finset α) : Set α)).real ((S₁ ∩ S₂ : Finset α) : Set α) =
      jaccardSim S₁ S₂ := by
  rw [measureReal_def, ProbabilityTheory.uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans Finset.subset_union_left),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, jaccardSim_def]

/-- Repaired strong law of large numbers: for nonempty `S₁ ∪ S₂` and i.i.d. uniform draws from
`S₁ ∪ S₂`, `empiricalJaccard S₁ S₂ N x` converges almost surely to `jaccardSim S₁ S₂`. -/
theorem empiricalJaccard_tendsto_ae {α : Type*} [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {S₁ S₂ : Finset α} (hne : (S₁ ∪ S₂).Nonempty) :
    let Q : Measure α := uniformOn ((S₁ ∪ S₂ : Finset α) : Set α)
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun N ↦ empiricalJaccard S₁ S₂ N x) atTop (𝓝 (jaccardSim S₁ S₂)) := by
  let Q : Measure α := uniformOn ((S₁ ∪ S₂ : Finset α) : Set α)
  let _ : IsProbabilityMeasure Q :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (S₁ ∪ S₂).finite_toSet hne
  have hQ_union : Q.real ((S₁ ∪ S₂ : Finset α) : Set α) = 1 := by
    rw [measureReal_def, ProbabilityTheory.uniformOn_self (S₁ ∪ S₂).finite_toSet hne,
      ENNReal.toReal_one]
  have hpos : 0 < Q.real ((S₁ ∪ S₂ : Finset α) : Set α) := by
    rw [hQ_union]
    exact zero_lt_one
  have hlim :
      Q.real ((S₁ ∩ S₂ : Finset α) : Set α) / Q.real ((S₁ ∪ S₂ : Finset α) : Set α) =
        jaccardSim S₁ S₂ := by
    rw [hQ_union, div_one, uniformOn_union_real_inter S₁ S₂]
  have hmain := empiricalCondJaccard_tendsto_ae Q S₁ S₂ hpos
  rwa [hlim] at hmain

/-- Quantitative Chebyshev tail bound for `empiricalJaccard` under i.i.d. uniform draws from
`S₁ ∪ S₂`: for `1 ≤ N` and `0 < ε`, the deviation probability is at most `1 / (4 * N * ε ^ 2)`. -/
theorem empiricalJaccard_chebyshev_le {α : Type*} [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {S₁ S₂ : Finset α} (hne : (S₁ ∪ S₂).Nonempty)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    let Q : Measure α := uniformOn ((S₁ ∪ S₂ : Finset α) : Set α)
    (Measure.infinitePi fun _ : ℕ ↦ Q).real
      {x : ℕ → α | ε ≤ |empiricalJaccard S₁ S₂ N x - jaccardSim S₁ S₂|} ≤
        1 / (4 * (N : ℝ) * ε ^ 2) := by
  let Q : Measure α := uniformOn ((S₁ ∪ S₂ : Finset α) : Set α)
  let _ : IsProbabilityMeasure Q :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (S₁ ∪ S₂).finite_toSet hne
  let P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ Q
  let p : unitInterval :=
    ⟨jaccardSim S₁ S₂, jaccardSim_nonneg S₁ S₂, jaccardSim_le_one S₁ S₂⟩
  let indInter : α → ℕ := ((S₁ ∩ S₂ : Finset α) : Set α).indicator (1 : α → ℕ)
  let X : Fin N → (ℕ → α) → ℕ := fun t x ↦ indInter (x t.1)
  have hQ_inter :
      (⟨Q.real ((S₁ ∩ S₂ : Finset α) : Set α),
        ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩⟩ :
          unitInterval) = p :=
    Subtype.ext (uniformOn_union_real_inter S₁ S₂)
  have hindLaw : HasLaw indInter Ber((1 : ℕ), 0, p) Q := by
    rw [← hQ_inter]
    exact ProbabilityTheory.hasLaw_indicator_one_bernoulliMeasure
      (S₁ ∩ S₂).measurableSet.nullMeasurableSet
  have hX_law : ∀ t : Fin N, HasLaw (X t) Ber((1 : ℕ), 0, p) P := fun t ↦
    hindLaw.comp (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) t.1).hasLaw
  have hindep : iIndepFun X P := by
    have heval := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)
    have hpre := heval.precomp (Fin.val_injective (n := N))
    exact hpre.comp (fun _ ↦ indInter) fun _ ↦
      measurable_one.indicator (S₁ ∩ S₂).measurableSet
  have hsumLaw : HasLaw (fun x ↦ ∑ t : Fin N, X t x) Bin(N, p) P := by
    simpa only [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      hindep hX_law
  let SN : (ℕ → α) → ℝ := fun x ↦ ((∑ t : Fin N, X t x : ℕ) : ℝ)
  have hcastLaw : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, N, p) Bin(N, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hSNLaw : HasLaw SN Bin(ℝ, N, p) P := hcastLaw.comp hsumLaw
  let Y : (ℕ → α) → ℝ := fun x ↦ (N : ℝ)⁻¹ * SN x
  have hY_meas : AEMeasurable Y P := hSNLaw.aemeasurable.const_mul (N : ℝ)⁻¹
  have hY_mem : MemLp Y 2 P := by
    refine MemLp.of_bound hY_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    have hX_le : ∀ t : Fin N, X t x ≤ 1 := fun t ↦ by
      simp only [X, indInter, Set.indicator, Pi.one_apply]
      split_ifs <;> norm_num
    have hnat_le : ∑ t : Fin N, X t x ≤ N :=
      (Finset.sum_le_card_nsmul Finset.univ (fun t ↦ X t x) 1 fun t _ ↦ hX_le t).trans
        (by simp)
    have hSN_le : SN x ≤ N := by
      dsimp only [SN]
      exact_mod_cast hnat_le
    have hSN_nonneg : 0 ≤ SN x := Nat.cast_nonneg _
    have hY_nonneg : 0 ≤ Y x := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hSN_nonneg
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hY_le : Y x ≤ 1 := by
      rw [show (1 : ℝ) = (N : ℝ)⁻¹ * N from (inv_mul_cancel₀ hN0).symm]
      exact mul_le_mul_of_nonneg_left hSN_le (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg hY_nonneg]
    exact hY_le
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hY_mean : P[Y] = jaccardSim S₁ S₂ := by
    rw [show Y = fun x ↦ (N : ℝ)⁻¹ * SN x from rfl, integral_const_mul,
      ProbabilityTheory.integral_of_hasLaw_binomial hSNLaw]
    change (N : ℝ)⁻¹ * (jaccardSim S₁ S₂ * N) = jaccardSim S₁ S₂
    rw [mul_comm (jaccardSim S₁ S₂) N, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
  have hY_var : Var[Y; P] ≤ 1 / (4 * (N : ℝ)) := by
    rw [show Y = fun x ↦ (N : ℝ)⁻¹ * SN x from rfl, ProbabilityTheory.variance_const_mul,
      TauCeti.Probability.variance_of_hasLaw_binomial hSNLaw]
    have hp_bound : (p : ℝ) * (1 - p) ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    calc
      ((N : ℝ)⁻¹) ^ 2 * ((p : ℝ) * (1 - p) * N)
        ≤ ((N : ℝ)⁻¹) ^ 2 * ((1 / 4 : ℝ) * N) := by
          gcongr
      _ = 1 / (4 * (N : ℝ)) := by
          field_simp
  have hae_mem : ∀ᵐ x ∂P, ∀ t : Fin N, x t.1 ∈ (S₁ ∪ S₂ : Finset α) := by
    rw [ae_all_iff]
    intro t
    have hQ_mem : ∀ᵐ y ∂Q, y ∈ ((S₁ ∪ S₂ : Finset α) : Set α) :=
      ProbabilityTheory.ae_cond_mem (S₁ ∪ S₂).measurableSet
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) t.1).quasiMeasurePreserving.ae hQ_mem
  have hae_eq : (fun x ↦ empiricalJaccard S₁ S₂ N x) =ᵐ[P] Y := by
    filter_upwards [hae_mem] with x hx
    have hnum :
        (#((Finset.range N).filter fun t ↦ x t ∈ S₁ ∩ S₂) : ℝ) = SN x := by
      have hnat :
          #((Finset.range N).filter fun t ↦ x t ∈ S₁ ∩ S₂) = ∑ t : Fin N, X t x := by
        rw [Fin.sum_univ_eq_sum_range (fun t ↦ indInter (x t)), Finset.card_filter]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp [indInter, Set.indicator]
      dsimp only [SN]
      exact_mod_cast hnat
    have hden :
        ((Finset.range N).filter fun t ↦ x t ∈ S₁ ∪ S₂) = Finset.range N := by
      rw [Finset.filter_eq_self]
      intro t ht
      exact hx ⟨t, Finset.mem_range.mp ht⟩
    rw [empiricalJaccard_def, hnum, hden, Finset.card_range, div_eq_inv_mul]
  have hset_ae :
      {x : ℕ → α | ε ≤ |empiricalJaccard S₁ S₂ N x - jaccardSim S₁ S₂|} =ᵐ[P]
        {x : ℕ → α | ε ≤ |Y x - P[Y]|} := by
    filter_upwards [hae_eq] with x hx
    rw [hx, hY_mean]
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hY_mem hε
  dsimp only
  change P.real {x : ℕ → α | ε ≤ |empiricalJaccard S₁ S₂ N x - jaccardSim S₁ S₂|} ≤
    1 / (4 * (N : ℝ) * ε ^ 2)
  rw [measureReal_congr hset_ae, measureReal_def]
  calc
    (P {x : ℕ → α | ε ≤ |Y x - P[Y]|}).toReal
      ≤ (ENNReal.ofReal (Var[Y; P] / ε ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    _ = Var[Y; P] / ε ^ 2 :=
        ENNReal.toReal_ofReal (div_nonneg (variance_nonneg Y P) (sq_nonneg ε))
    _ ≤ (1 / (4 * (N : ℝ))) / ε ^ 2 := by
        gcongr
    _ = 1 / (4 * (N : ℝ) * ε ^ 2) := by
        ring

/-- Quantitative `N^(-1/4)` convergence rate in probability for `empiricalJaccard`: for `1 ≤ N`
and `0 < c`, the probability that `|empiricalJaccard S₁ S₂ N x - jaccardSim S₁ S₂| ≥ c N^(-1/4)`
is at most `(1 / (4 * c ^ 2)) * N ^ (-1/2)`. -/
theorem empiricalJaccard_prob_rate_le {α : Type*} [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {S₁ S₂ : Finset α} (hne : (S₁ ∪ S₂).Nonempty)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c) :
    let Q : Measure α := uniformOn ((S₁ ∪ S₂ : Finset α) : Set α)
    (Measure.infinitePi fun _ : ℕ ↦ Q).real
      {x : ℕ → α |
        c * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ |empiricalJaccard S₁ S₂ N x - jaccardSim S₁ S₂|} ≤
      (1 / (4 * c ^ 2)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < c * (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
    mul_pos hc (Real.rpow_pos_of_pos hNpos _)
  have hcheb := empiricalJaccard_chebyshev_le hne hN hε
  refine hcheb.trans_eq ?_
  have hrpow2 : ((N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hNpos.le]
    norm_num
  have hrpow_mul : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) =
        (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one],
      ← Real.rpow_add hNpos]
    norm_num
  have hrpow_inv : ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (Real.rpow_neg hNpos.le (1 / 2)).symm
  rw [mul_pow, hrpow2]
  calc
    1 / (4 * (N : ℝ) * (c ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ))))
      = (1 / (4 * c ^ 2)) * ((N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
        ring
    _ = (1 / (4 * c ^ 2)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hrpow_mul, hrpow_inv]

/-- The Chebyshev tail bound `(1 / (4 * c ^ 2)) * N ^ (-1/2)` converges to `0` as `N → ∞`. -/
theorem empiricalJaccard_prob_rate_tendsto {c : ℝ} :
    Tendsto (fun N : ℕ ↦ (1 / (4 * c ^ 2)) * (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hmul := hbase.const_mul (1 / (4 * c ^ 2))
  rw [mul_zero] at hmul
  exact hmul

end SLLNApproximatedSimilarity

end Papers.arxiv_2209_10031
