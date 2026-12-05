module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Adam Osękowski,
   "Contradictory predictions with multiple agents", arXiv:2211.02446,
   https://arxiv.org/abs/2211.02446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.PopoviciuVariance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Core Probabilistic and Bellman Definitions for Contradictory Predictions

This module defines the probabilistic coherence notions, Bellman dynamic-programming sequence
functionals, and supremum objectives for Stanisław Cichomski and Adam Osękowski,
*"Contradictory predictions with multiple agents"* (`arXiv:2211.02446v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.02446».maxDiff`: maximum pairwise discrepancy
  `\max_{1 \le i < j \le n} |X_i - X_j|` of an `n`-tuple of random variables.
- `Papers.«arxiv-2211.02446».IsCoherentWitness`, `Papers.«arxiv-2211.02446».IsCoherent`,
  `Papers.«arxiv-2211.02446».IsBoundedCardCoherent`,
  `Papers.«arxiv-2211.02446».IsSymmCoherent`: coherent families `\mathcal{C}`, bounded-cardinality
  coherent families `\mathcal{C}(n, m)`, and symmetrized coherent families `\mathcal{C}'(n, m)`.
- `Papers.«arxiv-2211.02446».IsAdmissibleSeq`, `Papers.«arxiv-2211.02446».seqWeight`,
  `Papers.«arxiv-2211.02446».bellmanPhi`, `Papers.«arxiv-2211.02446».bellmanPsi`: admissible
  dynamic-programming sequences and the Bellman function `\Phi` and candidate `\Psi`.
- `Papers.«arxiv-2211.02446».contradictoryProbSup`, `Papers.«arxiv-2211.02446».boundedCardProbSup`,
  `Papers.«arxiv-2211.02446».symmProbSup`, `Papers.«arxiv-2211.02446».expectedMaxDiffSup`:
  probabilistic supremum functionals and intended-domain non-vacuity checks.

## Source correspondence

- `Contradictory.tex` (`arXiv:2211.02446v1`):
  - Section 1 (`\eqref{Cdef}`, `\eqref{EqN}`, `\eqref{obj}`): `maxDiff`, `IsCoherent`,
    `contradictoryProbSup`, `expectedMaxDiffSup`.
  - Section 2 (`\mathcal{C}(n, m)`, `\mathcal{C}'(n, m)`): `IsBoundedCardCoherent`,
    `IsSymmCoherent`, `boundedCardProbSup`, `symmProbSup`.
  - Section 3 (`\eqref{BELL}`, `\Psi`): `IsAdmissibleSeq`, `seqWeight`, `bellmanPhi`,
    `bellmanPsi`.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2211_02446

/-! ### Pairwise Maximum Discrepancy -/

section MaxDiff

private lemma pairFinset_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp [Fin.lt_def]

/-- Maximum pairwise absolute difference `\max_{1 \le i < j \le n} |X_i(\omega) - X_j(\omega)|`
of an `n`-tuple of real-valued functions (totalized to `0` when `n < 2`). -/
def maxDiff {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  if h : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).Nonempty then
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).sup' h
      (fun p ↦ |X p.1 ω - X p.2 ω|)
  else 0

/-- Unfolding formula for `Papers.«arxiv-2211.02446».maxDiff`. -/
lemma maxDiff_def {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) :
    maxDiff X ω =
      if h : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).Nonempty then
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).sup' h
          (fun p ↦ |X p.1 ω - X p.2 ω|)
      else 0 :=
  rfl

/-- `maxDiff X ω` is always nonnegative. -/
@[simp]
lemma maxDiff_nonneg {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) :
    0 ≤ maxDiff X ω := by
  rw [maxDiff_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun q : Fin n × Fin n ↦ |X q.1 ω - X q.2 ω|) hp)
  · exact le_rfl

/-- Every ordered pair `i < j` has `|X i ω - X j ω| ≤ maxDiff X ω`. -/
lemma abs_sub_le_maxDiff {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω)
    {i j : Fin n} (hij : i < j) :
    |X i ω - X j ω| ≤ maxDiff X ω := by
  have hp : (i, j) ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hne : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).Nonempty := ⟨(i, j), hp⟩
  simp only [maxDiff_def, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : Fin n × Fin n ↦ |X p.1 ω - X p.2 ω|) hp

/-- For `r ≥ 0`, `maxDiff X ω ≤ r` if and only if `|X i ω - X j ω| ≤ r` for all `i < j`. -/
lemma maxDiff_le_iff {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω)
    {r : ℝ} (hr : 0 ≤ r) :
    maxDiff X ω ≤ r ↔ ∀ i j : Fin n, i < j → |X i ω - X j ω| ≤ r := by
  rw [maxDiff_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    constructor
    · intro hsup i j hij
      exact hsup (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    · rintro hij ⟨i, j⟩ hp
      exact hij i j (Finset.mem_filter.mp hp).2
  · constructor
    · intro _ i j hij
      exact absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ h
    · intro _
      exact hr

/-- For `2 ≤ n`, `r ≤ maxDiff X ω` if and only if there exist `i < j` with
`r ≤ |X i ω - X j ω|`. -/
lemma le_maxDiff_iff {Ω : Type*} {n : ℕ} (hn : 2 ≤ n) (X : Fin n → Ω → ℝ) (ω : Ω) (r : ℝ) :
    r ≤ maxDiff X ω ↔ ∃ i j : Fin n, i < j ∧ r ≤ |X i ω - X j ω| := by
  have hne : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).Nonempty :=
    pairFinset_nonempty hn
  simp only [maxDiff_def, hne, ↓reduceDIte, Finset.le_sup'_iff]
  constructor
  · rintro ⟨⟨i, j⟩, hp, hr⟩
    exact ⟨i, j, (Finset.mem_filter.mp hp).2, hr⟩
  · rintro ⟨i, j, hij, hr⟩
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hr⟩

/-- For `2 ≤ n`, `maxDiff X ω` equals the range `sup' - inf'` of `i ↦ X i ω`. -/
lemma maxDiff_eq_sup'_sub_inf' {Ω : Type*} {n : ℕ} (hn : 2 ≤ n)
    (X : Fin n → Ω → ℝ) (ω : Ω) :
    maxDiff X ω =
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ X i ω) -
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ X i ω) := by
  have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  set M := Finset.univ.sup' ⟨⟨0, by omega⟩, h0⟩ (fun i ↦ X i ω)
  set m := Finset.univ.inf' ⟨⟨0, by omega⟩, h0⟩ (fun i ↦ X i ω)
  have hmM : m ≤ M :=
    (Finset.inf'_le (fun i ↦ X i ω) h0).trans (Finset.le_sup' (fun i ↦ X i ω) h0)
  apply le_antisymm
  · rw [maxDiff_le_iff X ω (sub_nonneg.mpr hmM)]
    intro i j _
    have hi_le : X i ω ≤ M := Finset.le_sup' (fun k ↦ X k ω) (Finset.mem_univ i)
    have hm_le_i : m ≤ X i ω := Finset.inf'_le (fun k ↦ X k ω) (Finset.mem_univ i)
    have hj_le : X j ω ≤ M := Finset.le_sup' (fun k ↦ X k ω) (Finset.mem_univ j)
    have hm_le_j : m ≤ X j ω := Finset.inf'_le (fun k ↦ X k ω) (Finset.mem_univ j)
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · obtain ⟨iMax, _, hiMax⟩ :=
      Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin n))) ⟨⟨0, by omega⟩, h0⟩
        (fun i ↦ X i ω)
    obtain ⟨iMin, _, hiMin⟩ :=
      Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin n))) ⟨⟨0, by omega⟩, h0⟩
        (fun i ↦ X i ω)
    rcases lt_trichotomy iMax iMin with hlt | heq | hgt
    · have hle := abs_sub_le_maxDiff X ω hlt
      rw [← hiMax, ← hiMin, abs_of_nonneg (sub_nonneg.mpr hmM)] at hle
      exact hle
    · have hzero : M - m = 0 := by
        dsimp [M, m]
        rw [hiMax, hiMin, heq, sub_self]
      rw [hzero]
      exact maxDiff_nonneg X ω
    · have hle := abs_sub_le_maxDiff X ω hgt
      rw [← hiMax, ← hiMin, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmM)] at hle
      exact hle

/-- For `n = 2`, `maxDiff X ω = |X 0 ω - X 1 ω|`. -/
@[simp]
lemma maxDiff_fin_two {Ω : Type*} (X : Fin 2 → Ω → ℝ) (ω : Ω) :
    maxDiff X ω = |X 0 ω - X 1 ω| := by
  have hne : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2)).Nonempty :=
    pairFinset_nonempty le_rfl
  simp only [maxDiff_def, hne, ↓reduceDIte]
  have hfilter : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp
  have hcongr :
      (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2)).sup' hne
          (fun p ↦ |X p.1 ω - X p.2 ω|) =
        ({(0, 1)} : Finset (Fin 2 × Fin 2)).sup' (Finset.singleton_nonempty _)
          (fun p ↦ |X p.1 ω - X p.2 ω|) :=
    Finset.sup'_congr hne hfilter (fun _ _ ↦ rfl)
  rw [hcongr, Finset.sup'_singleton]

/-- Reflecting `X ↦ 1 - X` preserves `maxDiff`. -/
@[simp]
lemma maxDiff_one_sub {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) :
    maxDiff (fun i ω' ↦ 1 - X i ω') ω = maxDiff X ω := by
  simp only [maxDiff_def]
  split_ifs with h
  · refine Finset.sup'_congr h rfl fun p _ ↦ ?_
    rw [show (1 - X p.1 ω) - (1 - X p.2 ω) = -(X p.1 ω - X p.2 ω) by ring, abs_neg]
  · rfl

/-- Pointwise `ε`-approximation yields `2 * ε`-approximation for `maxDiff`. -/
lemma maxDiff_sub_maxDiff_le {Ω : Type*} {n : ℕ} (X Y : Fin n → Ω → ℝ) (ω : Ω)
    {ε : ℝ} (hε : 0 ≤ ε) (hXY : ∀ i, |X i ω - Y i ω| ≤ ε) :
    maxDiff X ω ≤ maxDiff Y ω + 2 * ε := by
  rw [maxDiff_le_iff X ω (add_nonneg (maxDiff_nonneg Y ω) (by positivity))]
  intro i j hij
  have h1 : |X i ω - Y i ω| ≤ ε := hXY i
  have h2 : |X j ω - Y j ω| ≤ ε := hXY j
  have h3 : |Y i ω - Y j ω| ≤ maxDiff Y ω := abs_sub_le_maxDiff Y ω hij
  have ha : |(X i ω - Y i ω) + (Y i ω - Y j ω)| ≤ |X i ω - Y i ω| + |Y i ω - Y j ω| :=
    abs_add_le _ _
  have hb : |((X i ω - Y i ω) + (Y i ω - Y j ω)) + (Y j ω - X j ω)| ≤
      |(X i ω - Y i ω) + (Y i ω - Y j ω)| + |Y j ω - X j ω| :=
    abs_add_le _ _
  have heq : X i ω - X j ω = ((X i ω - Y i ω) + (Y i ω - Y j ω)) + (Y j ω - X j ω) := by ring
  rw [abs_sub_comm (Y j ω) (X j ω)] at hb
  rw [heq]
  linarith

private lemma measurable_sup'_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
      by_cases hsne : s.Nonempty
      · have heq : (fun ω ↦ (insert a s).sup' (Finset.insert_nonempty a s) (fun i ↦ f i ω)) =
            fun ω ↦ max (f a ω) (s.sup' hsne (fun i ↦ f i ω)) := by
          ext ω
          exact Finset.sup'_insert (s := s) (b := a) hsne (fun i ↦ f i ω)
        rw [heq]
        exact (hf a (Finset.mem_insert_self a s)).max
          (ih hsne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      · rw [Finset.not_nonempty_iff_eq_empty] at hsne
        subst hsne
        simp [hf a (Finset.mem_singleton_self a)]

/-- Measurability of `maxDiff X` when each coordinate `X i` is measurable. -/
lemma measurable_maxDiff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) :
    Measurable (maxDiff X) := by
  classical
  have h_eq : maxDiff X = fun ω ↦
      if h : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).Nonempty then
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).sup' h
          (fun p ↦ |X p.1 ω - X p.2 ω|)
      else 0 := by
    ext ω
    exact maxDiff_def X ω
  rw [h_eq]
  split_ifs with h
  · exact measurable_sup'_finset _ h _ fun p _ ↦
      continuous_abs.measurable.comp ((hX p.1).sub (hX p.2))
  · exact measurable_const

/-- Almost-everywhere congruence for `maxDiff`. -/
lemma maxDiff_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X Y : Fin n → Ω → ℝ} (hXY : ∀ i, X i =ᵐ[P] Y i) :
    maxDiff X =ᵐ[P] maxDiff Y := by
  have hall : ∀ᵐ ω ∂P, ∀ i, X i ω = Y i ω := ae_all_iff.mpr hXY
  filter_upwards [hall] with ω hω
  simp only [maxDiff_def]
  split_ifs with h
  · refine Finset.sup'_congr h rfl fun p _ ↦ ?_
    rw [hω p.1, hω p.2]
  · rfl

/-- Precomposition invariance for `maxDiff`. -/
@[simp]
lemma maxDiff_comp {Ω Ω' : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (f : Ω' → Ω) (ω' : Ω') :
    maxDiff (fun i x ↦ X i (f x)) ω' = maxDiff X (f ω') :=
  rfl

end MaxDiff

/-! ### Coherent Families of Random Variables -/

section Coherence

/-- Explicit coherence witness: `X j` is measurable and `P`-a.e. equal to `P(A | G j)`
for sub-`σ`-algebras `G j ≤ mΩ` and an event `A`. -/
def IsCoherentWitness {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (G : Fin n → MeasurableSpace Ω) (A : Set Ω) : Prop :=
  (∀ j, Measurable (X j)) ∧ (∀ j, G j ≤ mΩ) ∧ MeasurableSet A ∧
    ∀ j, X j =ᵐ[P] P[A.indicator (fun _ ↦ (1 : ℝ)) | G j]

/-- Unfolding formula for `Papers.«arxiv-2211.02446».IsCoherentWitness`. -/
lemma isCoherentWitness_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (G : Fin n → MeasurableSpace Ω) (A : Set Ω) :
    IsCoherentWitness P X G A ↔
      (∀ j, Measurable (X j)) ∧ (∀ j, G j ≤ mΩ) ∧ MeasurableSet A ∧
        ∀ j, X j =ᵐ[P] P[A.indicator (fun _ ↦ (1 : ℝ)) | G j] :=
  Iff.rfl

/-- An `n`-tuple of random variables `(X₁, …, Xₙ)` is coherent (`(X₁, …, Xₙ) ∈ \mathcal{C}`) if
there exist sub-`σ`-algebras `G₁, …, Gₙ` and an event `A` such that `X_j = \mathbb{P}(A | G_j)`
almost surely for all `j`. -/
def IsCoherent {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) : Prop :=
  ∃ G A, IsCoherentWitness P X G A

/-- Unfolding formula for `Papers.«arxiv-2211.02446».IsCoherent`. -/
lemma isCoherent_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) :
    IsCoherent P X ↔ ∃ G A, IsCoherentWitness P X G A :=
  Iff.rfl

/-- Bounded-cardinality coherent family `\mathcal{C}(n, m)`: coherent `n`-tuples where each
coordinate `X_j` takes at most `m` distinct values. -/
def IsBoundedCardCoherent {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m : ℕ) {n : ℕ} (X : Fin n → Ω → ℝ) : Prop :=
  IsCoherent P X ∧ ∀ j, ∃ S : Finset ℝ, S.card ≤ m ∧ ∀ ω, X j ω ∈ S

/-- Unfolding formula for `Papers.«arxiv-2211.02446».IsBoundedCardCoherent`. -/
lemma isBoundedCardCoherent_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m : ℕ) {n : ℕ} (X : Fin n → Ω → ℝ) :
    IsBoundedCardCoherent P m X ↔
      IsCoherent P X ∧ ∀ j, ∃ S : Finset ℝ, S.card ≤ m ∧ ∀ ω, X j ω ∈ S :=
  Iff.rfl

/-- Symmetrized bounded-cardinality coherent family `\mathcal{C}'(n, m)`: pairs `(X, A)` where
`X` is `m`-valued coherent with event `A`, `\mathbb{P}(A) = 1/2`, and
`((1 - x) / x) ∑_i \mathbb{P}({X_i = x} ∩ A) = ∑_i \mathbb{P}({X_i = 1 - x} ∩ A)` for all
`x ∈ (0, 1]`. -/
def IsSymmCoherent {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m : ℕ) {n : ℕ} (X : Fin n → Ω → ℝ) (A : Set Ω) : Prop :=
  (∃ G, IsCoherentWitness P X G A) ∧
    (∀ j, ∃ S : Finset ℝ, S.card ≤ m ∧ ∀ ω, X j ω ∈ S) ∧
    P A = 1 / 2 ∧
    ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      ((1 - x) / x) * ∑ i : Fin n, P.real ({ω | X i ω = x} ∩ A) =
        ∑ i : Fin n, P.real ({ω | X i ω = 1 - x} ∩ A)

/-- Unfolding formula for `Papers.«arxiv-2211.02446».IsSymmCoherent`. -/
lemma isSymmCoherent_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m : ℕ) {n : ℕ} (X : Fin n → Ω → ℝ) (A : Set Ω) :
    IsSymmCoherent P m X A ↔
      (∃ G, IsCoherentWitness P X G A) ∧
        (∀ j, ∃ S : Finset ℝ, S.card ≤ m ∧ ∀ ω, X j ω ∈ S) ∧
        P A = 1 / 2 ∧
        ∀ x ∈ Set.Ioc (0 : ℝ) 1,
          ((1 - x) / x) * ∑ i : Fin n, P.real ({ω | X i ω = x} ∩ A) =
            ∑ i : Fin n, P.real ({ω | X i ω = 1 - x} ∩ A) :=
  Iff.rfl

lemma IsCoherent.measurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : IsCoherent P X) :
    ∀ j, Measurable (X j) := by
  obtain ⟨_, _, hW⟩ := hX
  exact hW.1

lemma IsCoherentWitness.ae_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {G : Fin n → MeasurableSpace Ω} {A : Set Ω}
    (hW : IsCoherentWitness P X G A) (j : Fin n) :
    0 ≤ᵐ[P] X j := by
  have hnn : (0 : Ω → ℝ) ≤ᵐ[P] A.indicator (fun _ ↦ (1 : ℝ)) :=
    ae_of_all P fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  exact (condExp_nonneg hnn).trans (hW.2.2.2 j).symm.le

lemma IsCoherentWitness.ae_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {G : Fin n → MeasurableSpace Ω} {A : Set Ω}
    (hW : IsCoherentWitness P X G A) (j : Fin n) :
    X j ≤ᵐ[P] 1 := by
  have hle : A.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
    ae_of_all P fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω
  have hmono : P[A.indicator (fun _ ↦ (1 : ℝ)) | G j] ≤ᵐ[P] P[fun _ ↦ (1 : ℝ) | G j] :=
    condExp_mono ((integrable_const (1 : ℝ)).indicator hW.2.2.1) (integrable_const 1) hle
  have hconst : P[fun _ : Ω ↦ (1 : ℝ) | G j] =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    rw [condExp_const (hW.2.1 j) (1 : ℝ)]
  exact (hW.2.2.2 j).le.trans (hmono.trans hconst.le)

lemma IsCoherent.ae_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : IsCoherent P X) (j : Fin n) :
    ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨G, A, hW⟩ := hX
  exact (hW.ae_nonneg j).and (hW.ae_le_one j)

lemma IsCoherent.ae_maxDiff_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : IsCoherent P X) :
    ∀ᵐ ω ∂P, maxDiff X ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hall : ∀ᵐ ω ∂P, ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hX.ae_mem_Icc
  filter_upwards [hall] with ω hω
  refine ⟨maxDiff_nonneg X ω, (maxDiff_le_iff X ω zero_le_one).mpr fun i j _ ↦ ?_⟩
  rw [abs_sub_le_iff]
  constructor <;> linarith [(hω i).1, (hω i).2, (hω j).1, (hω j).2]

lemma IsCoherent.integrable_maxDiff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : IsCoherent P X) :
    Integrable (maxDiff X) P := by
  refine Integrable.of_bound (measurable_maxDiff hX.measurable).aestronglyMeasurable 1 ?_
  filter_upwards [hX.ae_maxDiff_mem_Icc] with ω hω
  rw [Real.norm_of_nonneg hω.1]
  exact hω.2

lemma IsCoherent.congr_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {n : ℕ}
    {X Y : Fin n → Ω → ℝ} (hX : IsCoherent P X) (hYm : ∀ j, Measurable (Y j))
    (hXY : ∀ j, X j =ᵐ[P] Y j) :
    IsCoherent P Y := by
  obtain ⟨G, A, _, hG, hA, hW⟩ := hX
  exact ⟨G, A, hYm, hG, hA, fun j ↦ (hXY j).symm.trans (hW j)⟩

lemma IsCoherentWitness.one_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {G : Fin n → MeasurableSpace Ω} {A : Set Ω}
    (hW : IsCoherentWitness P X G A) :
    IsCoherentWitness P (fun j ω ↦ 1 - X j ω) G Aᶜ := by
  refine ⟨fun j ↦ measurable_const.sub (hW.1 j), hW.2.1, hW.2.2.1.compl, fun j ↦ ?_⟩
  have hind : Aᶜ.indicator (fun _ ↦ (1 : ℝ)) =
      (fun _ ↦ (1 : ℝ)) - A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  have hsub : P[Aᶜ.indicator (fun _ ↦ (1 : ℝ)) | G j] =ᵐ[P]
      P[fun _ : Ω ↦ (1 : ℝ) | G j] - P[A.indicator (fun _ ↦ (1 : ℝ)) | G j] := by
    rw [hind]
    exact condExp_sub (integrable_const 1) ((integrable_const 1).indicator hW.2.2.1) (G j)
  have hconst : P[fun _ : Ω ↦ (1 : ℝ) | G j] =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    rw [condExp_const (hW.2.1 j) (1 : ℝ)]
  filter_upwards [hsub, hconst, hW.2.2.2 j] with ω h1 h2 h3
  simp only [Pi.sub_apply] at h1 h3 ⊢
  linarith

lemma IsCoherent.one_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : IsCoherent P X) :
    IsCoherent P (fun j ω ↦ 1 - X j ω) := by
  obtain ⟨G, A, hW⟩ := hX
  exact ⟨G, Aᶜ, hW.one_sub⟩

lemma IsSymmCoherent.isBoundedCardCoherent {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m n : ℕ} {X : Fin n → Ω → ℝ} {A : Set Ω} (h : IsSymmCoherent P m X A) :
    IsBoundedCardCoherent P m X :=
  ⟨⟨h.1.choose, A, h.1.choose_spec⟩, h.2.1⟩

lemma IsBoundedCardCoherent.isCoherent {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m n : ℕ} {X : Fin n → Ω → ℝ} (h : IsBoundedCardCoherent P m X) :
    IsCoherent P X :=
  h.1

lemma IsBoundedCardCoherent.mono {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂) {X : Fin n → Ω → ℝ} (h : IsBoundedCardCoherent P m₁ X) :
    IsBoundedCardCoherent P m₂ X := by
  refine ⟨h.1, fun j ↦ ?_⟩
  obtain ⟨S, hcard, hmem⟩ := h.2 j
  exact ⟨S, hcard.trans hm, hmem⟩

end Coherence

/-! ### Bellman Dynamic Programming Sequences and Functions `\Phi`, `\Psi` -/

section Bellman

/-- Admissible dynamic-programming sequence `u : ℕ → ℝ` starting at `x` with parameter `δ`:
`u 0 = x`, `u n ∈ [δ, 1]`, and `1 - u n + δ ≤ u (n + 1)` for all `n`. -/
def IsAdmissibleSeq (δ x : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = x ∧ (∀ n, u n ∈ Set.Icc δ 1) ∧ ∀ n, 1 - u n + δ ≤ u (n + 1)

lemma isAdmissibleSeq_def (δ x : ℝ) (u : ℕ → ℝ) :
    IsAdmissibleSeq δ x u ↔
      u 0 = x ∧ (∀ n, u n ∈ Set.Icc δ 1) ∧ ∀ n, 1 - u n + δ ≤ u (n + 1) :=
  Iff.rfl

/-- Infinite product-sum objective `\sum_{n=0}^\infty \prod_{i=0}^n \frac{1 - u_i}{u_i}`. -/
noncomputable def seqWeight (u : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, ∏ i ∈ Finset.range (n + 1), (1 - u i) / u i

lemma seqWeight_def (u : ℕ → ℝ) :
    seqWeight u = ∑' n : ℕ, ∏ i ∈ Finset.range (n + 1), (1 - u i) / u i :=
  rfl

/-- Bellman value function `\Phi(x) = \sup_{u \text{ admissible}} \text{seqWeight}(u)`. -/
noncomputable def bellmanPhi (δ x : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ u : ℕ → ℝ, IsAdmissibleSeq δ x u ∧ r = seqWeight u }

lemma bellmanPhi_def (δ x : ℝ) :
    bellmanPhi δ x = sSup { r : ℝ | ∃ u : ℕ → ℝ, IsAdmissibleSeq δ x u ∧ r = seqWeight u } :=
  rfl

/-- Explicit candidate Bellman function `\Psi(x) = \frac{1 - x}{\delta}`. -/
noncomputable def bellmanPsi (δ x : ℝ) : ℝ :=
  (1 - x) / δ

lemma bellmanPsi_def (δ x : ℝ) :
    bellmanPsi δ x = (1 - x) / δ :=
  rfl

/-- Every `x ∈ [δ, 1]` (with `δ ≤ 1`) admits an admissible sequence (namely `u 0 = x`,
`u (n + 1) = 1`). -/
lemma exists_admissibleSeq {δ x : ℝ} (hδ1 : δ ≤ 1) (hx : x ∈ Set.Icc δ 1) :
    ∃ u : ℕ → ℝ, IsAdmissibleSeq δ x u := by
  refine ⟨fun n ↦ if n = 0 then x else 1, rfl, fun n ↦ ?_, fun n ↦ ?_⟩
  · cases n with
    | zero => exact hx
    | succ k => exact ⟨hδ1, le_rfl⟩
  · cases n with
    | zero =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        linarith [hx.1]
    | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        linarith

private lemma prod_le_pow_of_nonneg {f : ℕ → ℝ} {q : ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hfq : ∀ i, f i ≤ q) (n : ℕ) :
    ∏ i ∈ Finset.range (n + 1), f i ≤ q ^ (n + 1) := by
  induction n with
  | zero =>
      simpa using hfq 0
  | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul ih (hfq (k + 1)) (hf0 (k + 1))
        (pow_nonneg ((hf0 0).trans (hfq 0)) (k + 1))

/-- Every admissible sequence has a summable series in `seqWeight`, bounded termwise by
`((1 - δ) / δ) ^ (n + 1)`. -/
lemma IsAdmissibleSeq.summable {δ x : ℝ} (hδ : 1 / 2 < δ) {u : ℕ → ℝ}
    (hu : IsAdmissibleSeq δ x u) :
    Summable (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), (1 - u i) / u i) := by
  have hδpos : 0 < δ := by linarith
  have hδ1 : δ ≤ 1 := (hu.2.1 0).1.trans (hu.2.1 0).2
  set q : ℝ := (1 - δ) / δ
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hδ1) hδpos.le
  have hq1 : q < 1 := (div_lt_one hδpos).mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n ↦ Finset.prod_nonneg fun i _ ↦ ?_) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective)
  · exact div_nonneg (sub_nonneg.mpr (hu.2.1 i).2) (hδpos.trans_le (hu.2.1 i).1).le
  · exact prod_le_pow_of_nonneg
      (fun i ↦ div_nonneg (sub_nonneg.mpr (hu.2.1 i).2) (hδpos.trans_le (hu.2.1 i).1).le)
      (fun i ↦ div_le_div₀ (sub_nonneg.mpr hδ1)
        (sub_le_sub_left (hu.2.1 i).1 1) hδpos (hu.2.1 i).1) n

lemma bellmanPhi_bddAbove {δ x : ℝ} (hδ : 1 / 2 < δ) (hδ1 : δ ≤ 1) :
    BddAbove { r : ℝ | ∃ v : ℕ → ℝ, IsAdmissibleSeq δ x v ∧ r = seqWeight v } := by
  have hδpos : 0 < δ := by linarith
  set q : ℝ := (1 - δ) / δ
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hδ1) hδpos.le
  have hq1 : q < 1 := (div_lt_one hδpos).mpr (by linarith)
  refine ⟨∑' n : ℕ, q ^ (n + 1), ?_⟩
  rintro r ⟨v, hv, rfl⟩
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (hv.summable hδ)
    ((summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective)
  exact prod_le_pow_of_nonneg
    (fun i ↦ div_nonneg (sub_nonneg.mpr (hv.2.1 i).2) (hδpos.trans_le (hv.2.1 i).1).le)
    (fun i ↦ div_le_div₀ (sub_nonneg.mpr hδ1)
      (sub_le_sub_left (hv.2.1 i).1 1) hδpos (hv.2.1 i).1) n

lemma bellmanPhi_nonneg {δ x : ℝ} (hδ : 1 / 2 < δ) (hδ1 : δ ≤ 1)
    (hx : x ∈ Set.Icc δ 1) :
    0 ≤ bellmanPhi δ x := by
  obtain ⟨u, hu⟩ := exists_admissibleSeq hδ1 hx
  have hmem :
      seqWeight u ∈ { r : ℝ | ∃ v : ℕ → ℝ, IsAdmissibleSeq δ x v ∧ r = seqWeight v } :=
    ⟨u, hu, rfl⟩
  have hδpos : 0 < δ := by linarith
  have h0 : 0 ≤ seqWeight u := tsum_nonneg fun n ↦ Finset.prod_nonneg fun i _ ↦
    div_nonneg (sub_nonneg.mpr (hu.2.1 i).2) (hδpos.trans_le (hu.2.1 i).1).le
  exact h0.trans (le_csSup (bellmanPhi_bddAbove hδ hδ1) hmem)

end Bellman

/-! ### Probabilistic Supremum Functionals and Intended-Domain Non-Vacuity -/

section Suprema

/-- Supremum of `\mathbb{P}(\max_{1 \le i < j \le n} |X_i - X_j| \ge \delta)` over all
probability spaces and all `n`-tuples of coherent random variables. -/
noncomputable def contradictoryProbSup (n : ℕ) (δ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℝ),
    IsCoherent P X ∧ r = P.real {ω | δ ≤ maxDiff X ω} }

/-- Supremum of `\mathbb{P}(\max_{1 \le i < j \le n} |X_i - X_j| \ge \delta)` over
bounded-cardinality coherent families `\mathcal{C}(n, m)` (`m ≥ 1`). -/
noncomputable def boundedCardProbSup (n : ℕ) (δ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (m : ℕ) (_ : 0 < m) (X : Fin n → Ω → ℝ),
    IsBoundedCardCoherent P m X ∧ r = P.real {ω | δ ≤ maxDiff X ω} }

/-- Supremum of `\mathbb{P}(\{\max_{1 \le i < j \le n} |X_i - X_j| \ge \delta\} \cap A)` over
symmetrized bounded-cardinality coherent families `\mathcal{C}'(n, m)` (`m ≥ 1`). -/
noncomputable def symmProbSup (n : ℕ) (δ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (m : ℕ) (_ : 0 < m) (X : Fin n → Ω → ℝ) (A : Set Ω),
    IsSymmCoherent P m X A ∧ r = P.real ({ω | δ ≤ maxDiff X ω} ∩ A) }

/-- Supremum of `\mathbb{E}[\max_{1 \le i < j \le n} |X_i - X_j|]` over all probability
spaces and all `n`-tuples of coherent random variables. -/
noncomputable def expectedMaxDiffSup (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℝ),
    IsCoherent P X ∧ r = ∫ ω, maxDiff X ω ∂P }

lemma contradictoryProbSup_def (n : ℕ) (δ : ℝ) :
    contradictoryProbSup n δ =
      sSup { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℝ),
        IsCoherent P X ∧ r = P.real {ω | δ ≤ maxDiff X ω} } :=
  rfl

lemma boundedCardProbSup_def (n : ℕ) (δ : ℝ) :
    boundedCardProbSup n δ =
      sSup { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (m : ℕ) (_ : 0 < m) (X : Fin n → Ω → ℝ),
        IsBoundedCardCoherent P m X ∧ r = P.real {ω | δ ≤ maxDiff X ω} } :=
  rfl

lemma symmProbSup_def (n : ℕ) (δ : ℝ) :
    symmProbSup n δ =
      sSup { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (m : ℕ) (_ : 0 < m) (X : Fin n → Ω → ℝ) (A : Set Ω),
        IsSymmCoherent P m X A ∧ r = P.real ({ω | δ ≤ maxDiff X ω} ∩ A) } :=
  rfl

lemma expectedMaxDiffSup_def (n : ℕ) :
    expectedMaxDiffSup n =
      sSup { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℝ),
        IsCoherent P X ∧ r = ∫ ω, maxDiff X ω ∂P } :=
  rfl

/-- Intended-domain non-vacuity witness for `IsSymmCoherent`: on a two-point uniform space
`(↥(Finset.univ : Finset (Fin 2)), P)` with event `A = {0}`, trivial `σ`-algebras `⊥`, and
`X_i ≡ 1/2`, all coherence, cardinality, half-mass, and symmetry conditions hold
simultaneously. -/
theorem exists_nondegenerate_symmCoherent (n m : ℕ) (hm : 0 < m) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin n → Ω → ℝ) (A : Set Ω),
      @IsSymmCoherent Ω mΩ P m n X A := by
  let s : Finset (Fin 2) := Finset.univ
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hp_nn : ∀ i ∈ s, 0 ≤ p i := fun _ _ ↦ by norm_num
  have hp_sum : ∑ i ∈ s, p i = 1 := by simp [s, p]
  let P : @Measure (↥s) ⊤ := ProbabilityTheory.finsetWeightMeasure s p hp_nn hp_sum
  have hprob : @IsProbabilityMeasure (↥s) ⊤ P :=
    ProbabilityTheory.instIsProbabilityMeasureFinsetWeightMeasure s p hp_nn hp_sum
  let ω₀ : ↥s := ⟨0, Finset.mem_univ 0⟩
  let A : Set (↥s) := {ω₀}
  let X : Fin n → ↥s → ℝ := fun _ _ ↦ 1 / 2
  let G : Fin n → MeasurableSpace (↥s) := fun _ ↦ ⊥
  have hA_meas : @MeasurableSet (↥s) ⊤ A := trivial
  have hA_prob : P A = 1 / 2 := by
    rw [ProbabilityTheory.finsetWeightMeasure_apply_singleton s p hp_nn hp_sum ω₀]
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have hW : @IsCoherentWitness (↥s) ⊤ P n X G A := by
    refine ⟨fun _ _ _ ↦ trivial, fun _ ↦ le_top, hA_meas, fun j ↦ ?_⟩
    refine MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq (m := G j) (m₀ := ⊤) (μ := P)
      (f := A.indicator fun _ ↦ (1 : ℝ)) (g := X j) le_top
      ((integrable_const (1 : ℝ)).indicator hA_meas)
      (fun U _ _ ↦ (integrable_const (1 / 2 : ℝ)).integrableOn)
      (fun U hU _ ↦ ?_)
      (measurable_const.stronglyMeasurable.aestronglyMeasurable)
    rcases MeasurableSpace.measurableSet_bot_iff.mp hU with rfl | rfl
    · simp
    · simp only [X, integral_const, Measure.restrict_univ, probReal_univ, smul_eq_mul]
      rw [MeasureTheory.integral_indicator (mX := ⊤) hA_meas,
        MeasureTheory.setIntegral_const (mX := ⊤) (c := (1 : ℝ)), smul_eq_mul, mul_one,
        measureReal_def, hA_prob]
      norm_num
  refine ⟨↥s, ⊤, P, hprob, X, A, ⟨G, hW⟩,
    fun _ ↦ ⟨{1 / 2}, hm, fun _ ↦ Finset.mem_singleton_self _⟩, hA_prob, fun x _ ↦ ?_⟩
  by_cases hx : x = 1 / 2
  · subst hx
    norm_num
  · have hne1 : (1 / 2 : ℝ) ≠ x := Ne.symm hx
    have hne2 : (1 / 2 : ℝ) ≠ 1 - x := fun h ↦ hx (by linarith)
    have hA0 : ∀ i : Fin n, ({ω : ↥s | X i ω = x} ∩ A) = ∅ :=
      fun i ↦ Set.eq_empty_of_forall_notMem fun ω hω ↦ hne1 hω.1
    have hB0 : ∀ i : Fin n, ({ω : ↥s | X i ω = 1 - x} ∩ A) = ∅ :=
      fun i ↦ Set.eq_empty_of_forall_notMem fun ω hω ↦ hne2 hω.1
    simp [hA0, hB0]

lemma symmProbSup_nonempty (n : ℕ) (δ : ℝ) :
    { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (m : ℕ) (_ : 0 < m) (X : Fin n → Ω → ℝ) (A : Set Ω),
      IsSymmCoherent P m X A ∧ r = P.real ({ω | δ ≤ maxDiff X ω} ∩ A) }.Nonempty := by
  obtain ⟨Ω, mΩ, P, hprob, X, A, hS⟩ := exists_nondegenerate_symmCoherent n 1 one_pos
  exact ⟨_, Ω, mΩ, P, hprob, 1, one_pos, X, A, hS, rfl⟩

lemma boundedCardProbSup_nonempty (n : ℕ) (δ : ℝ) :
    { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (m : ℕ) (_ : 0 < m) (X : Fin n → Ω → ℝ),
      IsBoundedCardCoherent P m X ∧ r = P.real {ω | δ ≤ maxDiff X ω} }.Nonempty := by
  obtain ⟨Ω, mΩ, P, hprob, X, A, hS⟩ := exists_nondegenerate_symmCoherent n 1 one_pos
  exact ⟨_, Ω, mΩ, P, hprob, 1, one_pos, X, hS.isBoundedCardCoherent, rfl⟩

lemma contradictoryProbSup_nonempty (n : ℕ) (δ : ℝ) :
    { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℝ),
      IsCoherent P X ∧ r = P.real {ω | δ ≤ maxDiff X ω} }.Nonempty := by
  obtain ⟨Ω, mΩ, P, hprob, X, A, hS⟩ := exists_nondegenerate_symmCoherent n 1 one_pos
  exact ⟨_, Ω, mΩ, P, hprob, X, hS.isBoundedCardCoherent.isCoherent, rfl⟩

lemma expectedMaxDiffSup_nonempty (n : ℕ) :
    { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℝ),
      IsCoherent P X ∧ r = ∫ ω, maxDiff X ω ∂P }.Nonempty := by
  obtain ⟨Ω, mΩ, P, hprob, X, A, hS⟩ := exists_nondegenerate_symmCoherent n 1 one_pos
  exact ⟨_, Ω, mΩ, P, hprob, X, hS.isBoundedCardCoherent.isCoherent, rfl⟩

private lemma prob_real_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P) (s := s))

lemma contradictoryProbSup_bddAbove (n : ℕ) (δ : ℝ) :
    BddAbove { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℝ),
      IsCoherent P X ∧ r = P.real {ω | δ ≤ maxDiff X ω} } :=
  ⟨1, by rintro r ⟨_, _, P, _, _, _, rfl⟩; exact prob_real_le_one P _⟩

lemma boundedCardProbSup_bddAbove (n : ℕ) (δ : ℝ) :
    BddAbove { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (m : ℕ) (_ : 0 < m) (X : Fin n → Ω → ℝ),
      IsBoundedCardCoherent P m X ∧ r = P.real {ω | δ ≤ maxDiff X ω} } :=
  ⟨1, by rintro r ⟨_, _, P, _, _, _, _, _, rfl⟩; exact prob_real_le_one P _⟩

lemma symmProbSup_bddAbove (n : ℕ) (δ : ℝ) :
    BddAbove { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (m : ℕ) (_ : 0 < m) (X : Fin n → Ω → ℝ) (A : Set Ω),
      IsSymmCoherent P m X A ∧ r = P.real ({ω | δ ≤ maxDiff X ω} ∩ A) } :=
  ⟨1, by rintro r ⟨_, _, P, _, _, _, _, _, _, rfl⟩; exact prob_real_le_one P _⟩

lemma expectedMaxDiffSup_bddAbove (n : ℕ) :
    BddAbove { r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℝ),
      IsCoherent P X ∧ r = ∫ ω, maxDiff X ω ∂P } := by
  refine ⟨1, ?_⟩
  rintro r ⟨Ω, mΩ, P, hprob, X, hX, rfl⟩
  calc ∫ ω, maxDiff X ω ∂P
      ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
        integral_mono_ae hX.integrable_maxDiff (integrable_const 1)
          (by filter_upwards [hX.ae_maxDiff_mem_Icc] with ω hω; exact hω.2)
    _ = 1 := by simp

end Suprema

end Papers.arxiv_2211_02446
