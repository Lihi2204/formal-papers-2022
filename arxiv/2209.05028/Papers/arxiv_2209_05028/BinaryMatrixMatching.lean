module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Gilles Mordant, "Extrema
   of multinomial assignment process", arXiv:2209.05028, https://arxiv.org/abs/2209.05028.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomAssignment.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.UniformOn

import PaperLib.Combinatorics.Hall.Permutation
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Uniform Binary Matrix Ensembles and Erdős–Rényi Perfect Matchings

This module formalizes under standard Lean axioms the random $\{0, 1\}$-matrix perfect matching
theory used in the subcritical zero-minimum assignment regime of Mikhail Lifshits and Gilles
Mordant, *Extrema of multinomial assignment process* (`arXiv:2209.05028`):

1. **Subset-to-matrix carrier and uniform $\{0, 1\}$-matrix law**: `binaryMatrixOfFinset`,
   `HasBinaryPerfectMatching` (and its equivalence with $\sup_\sigma \sum_i Y_{i, \sigma(i)} = n$),
   and the uniform law `uniformBinaryMatrixMeasure n M` with counting and singleton-mass formulas.
2. **Monotonicity in $M$**: double-counting over `Finset.powersetCard` shows that the perfect
   matching probability of $Y(n, M)$ is non-decreasing for $0 \le M \le n^2$.
3. **Minimal Hall-violation dichotomy and Erdős–Rényi limit**: combining the permutation form of
   Hall's marriage theorem with transpose symmetry and falling-factorial union bounds proves that
   when $M(n) \le n^2$ eventually and $M(n) / n - \log n \to +\infty$, the perfect-matching
   probability of $Y(n, M(n))$ tends to $1$.

## Main declarations

- `Papers.arxiv_2209_05028.binaryMatrixOfFinset`,
  `Papers.arxiv_2209_05028.HasBinaryPerfectMatching`,
  `Papers.arxiv_2209_05028.hasBinaryPerfectMatching_iff_sSup_matchingCost`: $\{0, 1\}$-matrix
  indicator, binary perfect matching predicate, and its `matchingCost` characterization.
- `Papers.arxiv_2209_05028.uniformBinaryMatrixMeasure`,
  `Papers.arxiv_2209_05028.uniformBinaryMatrixMeasure_real_apply`,
  `Papers.arxiv_2209_05028.uniformBinaryMatrixMeasure_real_singleton`: uniform law on $n \times n$
  binary matrices with total sum $M$ and its counting and singleton-mass formulas.
- `Papers.arxiv_2209_05028.uniformBinaryMatrixMeasure_hasBinaryPerfectMatching_mono`:
  monotonicity of the perfect-matching probability in $M$ for $M_1 \le M_2 \le n^2$.
- `Papers.arxiv_2209_05028.rowNeighbors`,
  `Papers.arxiv_2209_05028.hasBinaryPerfectMatching_binaryMatrixOfFinset_iff`: Hall neighborhood
  characterization of binary perfect matchings.
- `Papers.arxiv_2209_05028.tendsto_uniformBinaryMatrixMeasure_hasBinaryPerfectMatching`,
  `Papers.arxiv_2209_05028.tendsto_uniformBinaryMatrixMeasure_sSup_matchingCost`,
  `Papers.arxiv_2209_05028.tendsto_uniformBinaryMatrixMeasure_natFloor_rpow`: Erdős–Rényi random
  binary matrix perfect matching limit theorem and power-law sparsity specialization.

## Source correspondence

Corresponds to `main.tex`, proof of  (lines 764–818):

- `\eqref{ER}` $\implies$ `\eqref{ER_concl}` (Erdős–Rényi perfect matching theorem in matrix form,
  lines 765–778): `tendsto_uniformBinaryMatrixMeasure_hasBinaryPerfectMatching`,
  `tendsto_uniformBinaryMatrixMeasure_sSup_matchingCost`.
- Monotonicity in $M$ of the probability in `\eqref{ER_concl}` (lines 792–793):
  `uniformBinaryMatrixMeasure_hasBinaryPerfectMatching_mono`.
- Power-scale specialization $M = \lfloor n^\beta \rfloor$ for $\beta \in (1, 2)$ (lines 800,
  817–818): `tendsto_uniformBinaryMatrixMeasure_natFloor_rpow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_05028

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

/-! ### Subset-to-matrix carrier and uniform `{0, 1}`-matrix law -/

section BinaryMatrixAndLaw

/-- Binary $n \times n$ matrix associated with a subset
$T \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,n$, taking value $1$ on $T$ and $0$ outside $T$.
-/
def binaryMatrixOfFinset {n : ℕ} (T : Finset (Fin n × Fin n)) : Fin n → Fin n → ℕ :=
  fun i j ↦ if (i, j) ∈ T then 1 else 0

/-- Function-level definition of `binaryMatrixOfFinset`. -/
lemma binaryMatrixOfFinset_def {n : ℕ} :
    binaryMatrixOfFinset (n := n) = fun T i j ↦ if (i, j) ∈ T then 1 else 0 := rfl

/-- Entrywise evaluation of `binaryMatrixOfFinset`. -/
@[simp, grind =]
lemma binaryMatrixOfFinset_apply {n : ℕ} (T : Finset (Fin n × Fin n)) (i j : Fin n) :
    binaryMatrixOfFinset T i j = if (i, j) ∈ T then 1 else 0 := rfl

/-- Every entry of `binaryMatrixOfFinset T` is at most $1$. -/
theorem binaryMatrixOfFinset_le_one {n : ℕ} (T : Finset (Fin n × Fin n)) (i j : Fin n) :
    binaryMatrixOfFinset T i j ≤ 1 := by
  simp only [binaryMatrixOfFinset_apply]; split_ifs <;> omega

/-- The sum of all entries of `binaryMatrixOfFinset T` equals the cardinality $|T|$. -/
theorem sum_binaryMatrixOfFinset_eq_card {n : ℕ} (T : Finset (Fin n × Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, binaryMatrixOfFinset T i j) = T.card := by
  rw [← Fintype.sum_prod_type']
  simp only [binaryMatrixOfFinset_apply, Finset.sum_boole, Nat.cast_id]
  congr 1; ext ⟨i, j⟩; simp

/-- The indicator map `binaryMatrixOfFinset` from edge subsets to $n \times n$ matrices is
injective. -/
theorem binaryMatrixOfFinset_injective {n : ℕ} :
    Function.Injective (binaryMatrixOfFinset (n := n)) := fun T₁ T₂ h ↦ by
  ext ⟨i, j⟩; have hij := congr_fun (congr_fun h i) j
  by_cases h1 : (i, j) ∈ T₁ <;> by_cases h2 : (i, j) ∈ T₂ <;> simp [h1, h2] at hij ⊢

private lemma binaryMatrixOfFinset_mono {n : ℕ} {T₁ T₂ : Finset (Fin n × Fin n)}
    (h : T₁ ⊆ T₂) (i j : Fin n) :
    binaryMatrixOfFinset T₁ i j ≤ binaryMatrixOfFinset T₂ i j := by
  simp only [binaryMatrixOfFinset_apply]
  split_ifs with h1 h2 <;> [exact le_rfl; exact absurd (h h1) h2; exact Nat.zero_le 1; exact le_rfl]

private lemma measurable_binaryMatrixOfFinset {n : ℕ} :
    Measurable (binaryMatrixOfFinset (n := n)) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    Measurable.ite (measurableSet_mem_finset (i, j)) measurable_const measurable_const

private lemma measurableSet_matrixSet {n : ℕ} (S : Set (Fin n → Fin n → ℕ)) : MeasurableSet S := by
  have : Countable (Fin n → Fin n → ℕ) := inferInstance
  exact DiscreteMeasurableSpace.forall_measurableSet S

private lemma card_sdiff_subset {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

/-- Existence of a binary perfect matching in an $n \times n$ matrix
$Y : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathbb{N}$, i.e., a permutation
$\sigma \in \mathfrak{S}_n$ such that $1 \le Y_{i, \sigma(i)}$ for every $i$. -/
def HasBinaryPerfectMatching {n : ℕ} (Y : Fin n → Fin n → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, 1 ≤ Y i (σ i)

/-- Function-level definition of `HasBinaryPerfectMatching`. -/
lemma hasBinaryPerfectMatching_def {n : ℕ} :
    HasBinaryPerfectMatching (n := n) =
      fun Y ↦ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, 1 ≤ Y i (σ i) := rfl

/-- Unfolding equivalence for `HasBinaryPerfectMatching`. -/
@[simp, grind =]
lemma hasBinaryPerfectMatching_iff {n : ℕ} (Y : Fin n → Fin n → ℕ) :
    HasBinaryPerfectMatching Y ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, 1 ≤ Y i (σ i) := Iff.rfl

/-- Decidability of `HasBinaryPerfectMatching Y` on finite $n \times n$ natural-number arrays. -/
instance instDecidableHasBinaryPerfectMatching {n : ℕ} (Y : Fin n → Fin n → ℕ) :
    Decidable (HasBinaryPerfectMatching Y) := decidable_of_iff' _ (hasBinaryPerfectMatching_iff Y)

/-- Entrywise monotonicity of `HasBinaryPerfectMatching`. -/
theorem HasBinaryPerfectMatching.mono {n : ℕ} {Y₁ Y₂ : Fin n → Fin n → ℕ}
    (h : HasBinaryPerfectMatching Y₁) (hle : ∀ i j, Y₁ i j ≤ Y₂ i j) :
    HasBinaryPerfectMatching Y₂ :=
  let ⟨σ, hσ⟩ := h; ⟨σ, fun i ↦ (hσ i).trans (hle i (σ i))⟩

/-- Invariance of `HasBinaryPerfectMatching` under matrix transposition. -/
theorem hasBinaryPerfectMatching_transpose_iff {n : ℕ} (Y : Fin n → Fin n → ℕ) :
    HasBinaryPerfectMatching (fun i j ↦ Y j i) ↔ HasBinaryPerfectMatching Y := by
  suffices ∀ Z : Fin n → Fin n → ℕ,
      HasBinaryPerfectMatching Z → HasBinaryPerfectMatching (fun i j ↦ Z j i) from
    ⟨fun h ↦ this _ h, fun h ↦ this _ h⟩
  rintro Z ⟨σ, hσ⟩; exact ⟨σ.symm, fun i ↦ by simpa using hσ (σ.symm i)⟩

/-- For any $\{0, 1\}$-valued $n \times n$ matrix $Y$ ($\forall i, j,\; Y_{i, j} \le 1$),
`HasBinaryPerfectMatching Y` holds if and only if the maximum assignment weight
$\sup_{\sigma \in \mathfrak{S}_n} \sum_{i=1}^n Y_{i, \sigma(i)}$ equals $n$. -/
theorem hasBinaryPerfectMatching_iff_sSup_matchingCost {n : ℕ} {Y : Fin n → Fin n → ℕ}
    (hY : ∀ i j, Y i j ≤ 1) :
    HasBinaryPerfectMatching Y ↔
      sSup (Set.range (matchingCost (fun i j ↦ (Y i j : ℝ)))) = (n : ℝ) := by
  classical
  let f : Equiv.Perm (Fin n) → ℝ := matchingCost (fun i j ↦ (Y i j : ℝ))
  have hle_n : ∀ σ : Equiv.Perm (Fin n), f σ ≤ (n : ℝ) := fun σ ↦
    (Finset.sum_le_sum fun i _ ↦ (by exact_mod_cast hY i (σ i) : (Y i (σ i) : ℝ) ≤ 1)).trans_eq
      (by simp)
  rw [show sSup (Set.range f) = Finset.univ.sup' Finset.univ_nonempty f by
    rw [Finset.sup'_eq_csSup_image, Finset.coe_univ, Set.image_univ]]
  refine ⟨?_, fun heq ↦ ?_⟩
  · rintro ⟨σ, hσ⟩
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty f fun τ _ ↦ hle_n τ) ?_
    have heq : ∀ i : Fin n, Y i (σ i) = 1 := fun i ↦ le_antisymm (hY i (σ i)) (hσ i)
    exact (by simp [f, heq] : f σ = (n : ℝ)) ▸ Finset.le_sup' f (Finset.mem_univ σ)
  · obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    refine ⟨σ, fun i₀ ↦ ?_⟩
    by_contra hlt
    have h0 : Y i₀ (σ i₀) = 0 := by omega
    have hstrict :=
      (Finset.sum_lt_sum (fun i _ ↦ (by exact_mod_cast hY i (σ i) : (Y i (σ i) : ℝ) ≤ 1))
        ⟨i₀, Finset.mem_univ i₀, by simp [h0]⟩).trans_eq (by simp : (∑ _i : Fin n, (1 : ℝ)) = n)
    simp only [f, matchingCost_apply] at hσ; linarith [heq ▸ hσ]

/-- Uniform probability measure on $n \times n$ binary matrices with entries in $\{0, 1\}$ and
entry sum $M$ when $M \le n^2$ (defined as the pushforward of `ProbabilityTheory.uniformOn` on
$M$-element subsets of $\mathrm{Fin}\,n \times \mathrm{Fin}\,n$ under `binaryMatrixOfFinset`),
and $\delta_0$ when $n^2 < M$. -/
noncomputable def uniformBinaryMatrixMeasure (n M : ℕ) : Measure (Fin n → Fin n → ℕ) :=
  if M ≤ n ^ 2 then
    (uniformOn ((Finset.univ.powersetCard M : Finset (Finset (Fin n × Fin n))) :
      Set (Finset (Fin n × Fin n)))).map binaryMatrixOfFinset
  else Measure.dirac 0

/-- Function-level definition of `uniformBinaryMatrixMeasure`. -/
lemma uniformBinaryMatrixMeasure_def :
    uniformBinaryMatrixMeasure = fun n M ↦
      if M ≤ n ^ 2 then
        (uniformOn ((Finset.univ.powersetCard M : Finset (Finset (Fin n × Fin n))) :
          Set (Finset (Fin n × Fin n)))).map binaryMatrixOfFinset
      else Measure.dirac 0 := rfl

/-- When $M \le n^2$, `uniformBinaryMatrixMeasure n M` is the pushforward of the uniform measure
on `Finset.univ.powersetCard M` along `binaryMatrixOfFinset`. -/
@[simp]
lemma uniformBinaryMatrixMeasure_of_le {n M : ℕ} (hM : M ≤ n ^ 2) :
    uniformBinaryMatrixMeasure n M =
      (uniformOn ((Finset.univ.powersetCard M : Finset (Finset (Fin n × Fin n))) :
        Set (Finset (Fin n × Fin n)))).map binaryMatrixOfFinset := by
  rw [uniformBinaryMatrixMeasure]; split_ifs; rfl

/-- When $n^2 < M$, `uniformBinaryMatrixMeasure n M` reduces to the Dirac point mass $\delta_0$. -/
@[simp]
lemma uniformBinaryMatrixMeasure_of_gt {n M : ℕ} (hM : n ^ 2 < M) :
    uniformBinaryMatrixMeasure n M = Measure.dirac 0 := by
  rw [uniformBinaryMatrixMeasure]; split_ifs with h
  · omega
  · rfl

private lemma card_univ_fin_prod (n : ℕ) :
    (Finset.univ : Finset (Fin n × Fin n)).card = n ^ 2 := by simp [sq]

private lemma card_powersetCard_univ (n M : ℕ) :
    (Finset.univ.powersetCard M : Finset (Finset (Fin n × Fin n))).card = (n ^ 2).choose M := by
  rw [Finset.card_powersetCard, card_univ_fin_prod]

/-- For all $n, M \in \mathbb{N}$, `uniformBinaryMatrixMeasure n M` is a probability measure. -/
instance instIsProbabilityMeasureUniformBinaryMatrixMeasure (n M : ℕ) :
    IsProbabilityMeasure (uniformBinaryMatrixMeasure n M) := by
  by_cases hM : M ≤ n ^ 2
  · rw [uniformBinaryMatrixMeasure_of_le hM]
    let ΩM : Finset (Finset (Fin n × Fin n)) := Finset.univ.powersetCard M
    have hpos : 0 < ΩM.card := card_powersetCard_univ n M ▸ Nat.choose_pos hM
    have : IsProbabilityMeasure (uniformOn (ΩM : Set (Finset (Fin n × Fin n)))) :=
      isProbabilityMeasure_uniformOn ΩM.finite_toSet
        (Finset.coe_nonempty.mpr (Finset.card_pos.mp hpos))
    exact ⟨by rw [Measure.map_apply measurable_binaryMatrixOfFinset .univ,
      Set.preimage_univ, measure_univ]⟩
  · rw [uniformBinaryMatrixMeasure_of_gt (not_le.mp hM)]; infer_instance

/-- Exact `ℝ≥0∞`-valued counting formula for `uniformBinaryMatrixMeasure n M S` when
$M \le n^2$. -/
theorem uniformBinaryMatrixMeasure_apply {n M : ℕ} (hM : M ≤ n ^ 2)
    (S : Set (Fin n → Fin n → ℕ)) [DecidablePred (· ∈ S)] :
    uniformBinaryMatrixMeasure n M S =
      (((Finset.univ.powersetCard M).filter fun T ↦ binaryMatrixOfFinset T ∈ S).card : ℝ≥0∞) /
        ((n ^ 2).choose M : ℝ≥0∞) := by
  rw [uniformBinaryMatrixMeasure_of_le hM,
    Measure.map_apply measurable_binaryMatrixOfFinset (measurableSet_matrixSet S)]
  let ΩM : Finset (Finset (Fin n × Fin n)) := Finset.univ.powersetCard M
  let F : Finset (Finset (Fin n × Fin n)) := ΩM.filter fun T ↦ binaryMatrixOfFinset T ∈ S
  have hinter : (ΩM : Set (Finset (Fin n × Fin n))) ∩ binaryMatrixOfFinset ⁻¹' S =
      (F : Set (Finset (Fin n × Fin n))) := by ext T; simp [F]
  rw [← uniformOn_inter_self ΩM.finite_toSet, hinter, uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _), card_powersetCard_univ]

/-- Exact real-valued counting formula for `(uniformBinaryMatrixMeasure n M).real S` when
$M \le n^2$. -/
theorem uniformBinaryMatrixMeasure_real_apply {n M : ℕ} (hM : M ≤ n ^ 2)
    (S : Set (Fin n → Fin n → ℕ)) [DecidablePred (· ∈ S)] :
    (uniformBinaryMatrixMeasure n M).real S =
      (((Finset.univ.powersetCard M).filter fun T ↦ binaryMatrixOfFinset T ∈ S).card : ℝ) /
        ((n ^ 2).choose M : ℝ) := by
  rw [Measure.real, uniformBinaryMatrixMeasure_apply hM S, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Counting representation of the perfect-matching probability under
`uniformBinaryMatrixMeasure n M` when $M \le n^2$. -/
theorem uniformBinaryMatrixMeasure_real_hasBinaryPerfectMatching {n M : ℕ} (hM : M ≤ n ^ 2) :
    (uniformBinaryMatrixMeasure n M).real {Y | HasBinaryPerfectMatching Y} =
      (((Finset.univ.powersetCard M).filter
        fun T : Finset (Fin n × Fin n) ↦ HasBinaryPerfectMatching (binaryMatrixOfFinset T)).card :
          ℝ) / ((n ^ 2).choose M : ℝ) :=
  uniformBinaryMatrixMeasure_real_apply hM {Y | HasBinaryPerfectMatching Y}

private lemma sum_le_sq_of_le_one {n : ℕ} {Y : Fin n → Fin n → ℕ} (hY : ∀ i j, Y i j ≤ 1) :
    (∑ i : Fin n, ∑ j : Fin n, Y i j) ≤ n ^ 2 :=
  (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hY i j).trans_eq (by simp [sq])

/-- Any $\{0, 1\}$-matrix $Y$ with entry sum $M$ has `ℝ≥0∞` singleton probability
$\binom{n^2}{M}^{-1}$ under `uniformBinaryMatrixMeasure n M`. -/
theorem uniformBinaryMatrixMeasure_singleton {n M : ℕ} {Y : Fin n → Fin n → ℕ}
    (hY : ∀ i j, Y i j ≤ 1) (hsum : (∑ i : Fin n, ∑ j : Fin n, Y i j) = M) :
    uniformBinaryMatrixMeasure n M {Y} = ((n ^ 2).choose M : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformBinaryMatrixMeasure_apply (hsum ▸ sum_le_sq_of_le_one hY) {Y}]
  let T₀ : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ Y p.1 p.2 = 1
  have hT₀Y : binaryMatrixOfFinset T₀ = Y := by
    funext i j; have hij := hY i j
    simp only [T₀, binaryMatrixOfFinset_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1
    · exact h1.symm
    · omega
  have hT₀card : T₀.card = M := by rw [← sum_binaryMatrixOfFinset_eq_card T₀, hT₀Y, hsum]
  have hfilt : ((Finset.univ.powersetCard M).filter fun T ↦ binaryMatrixOfFinset T ∈ ({Y} : Set _))
      = {T₀} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, hTY⟩ ↦ binaryMatrixOfFinset_injective (hTY.trans hT₀Y.symm),
      fun h ↦ h ▸ ⟨hT₀card, hT₀Y⟩⟩
  rw [hfilt, Finset.card_singleton, Nat.cast_one, one_div]

/-- Any $\{0, 1\}$-matrix $Y$ with entry sum $M$ has real singleton probability
$\binom{n^2}{M}^{-1}$ under `uniformBinaryMatrixMeasure n M`. -/
theorem uniformBinaryMatrixMeasure_real_singleton {n M : ℕ} {Y : Fin n → Fin n → ℕ}
    (hY : ∀ i j, Y i j ≤ 1) (hsum : (∑ i : Fin n, ∑ j : Fin n, Y i j) = M) :
    (uniformBinaryMatrixMeasure n M).real {Y} = ((n ^ 2).choose M : ℝ)⁻¹ := by
  rw [Measure.real, uniformBinaryMatrixMeasure_singleton hY hsum, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- When $M \le n^2$, any $n \times n$ matrix $Y$ that either has an entry $> 1$ or does not have
entry sum $M$ receives zero singleton mass under `uniformBinaryMatrixMeasure n M`. -/
theorem uniformBinaryMatrixMeasure_singleton_of_not {n M : ℕ} (hM : M ≤ n ^ 2)
    {Y : Fin n → Fin n → ℕ}
    (hnot : ¬ ((∀ i j, Y i j ≤ 1) ∧ (∑ i : Fin n, ∑ j : Fin n, Y i j) = M)) :
    uniformBinaryMatrixMeasure n M {Y} = 0 := by
  classical
  rw [uniformBinaryMatrixMeasure_apply hM {Y}]
  have hempty : ((Finset.univ.powersetCard M).filter
      fun T ↦ binaryMatrixOfFinset T ∈ ({Y} : Set _)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun T hT hTY ↦ hnot
      ⟨fun i j ↦ Set.mem_singleton_iff.mp hTY ▸ binaryMatrixOfFinset_le_one T i j,
        by rw [← Set.mem_singleton_iff.mp hTY, sum_binaryMatrixOfFinset_eq_card,
          (Finset.mem_powersetCard.mp hT).2]⟩
  rw [hempty, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

/-- Real-valued counterpart of `uniformBinaryMatrixMeasure_singleton_of_not`. -/
theorem uniformBinaryMatrixMeasure_real_singleton_of_not {n M : ℕ} (hM : M ≤ n ^ 2)
    {Y : Fin n → Fin n → ℕ}
    (hnot : ¬ ((∀ i j, Y i j ≤ 1) ∧ (∑ i : Fin n, ∑ j : Fin n, Y i j) = M)) :
    (uniformBinaryMatrixMeasure n M).real {Y} = 0 := by
  rw [Measure.real, uniformBinaryMatrixMeasure_singleton_of_not hM hnot, ENNReal.toReal_zero]

end BinaryMatrixAndLaw

/-! ### Monotonicity in the number of ones -/

section Monotonicity

private lemma card_matching_powersetCard_step {n M : ℕ} :
    (((Finset.univ.powersetCard M : Finset (Finset (Fin n × Fin n))).filter
        fun T ↦ HasBinaryPerfectMatching (binaryMatrixOfFinset T)).card) * (n ^ 2 - M) ≤
      (((Finset.univ.powersetCard (M + 1) : Finset (Finset (Fin n × Fin n))).filter
        fun U ↦ HasBinaryPerfectMatching (binaryMatrixOfFinset U)).card) * (M + 1) := by
  let Uuniv : Finset (Fin n × Fin n) := Finset.univ
  let AM := (Uuniv.powersetCard M).filter fun T ↦ HasBinaryPerfectMatching (binaryMatrixOfFinset T)
  let AM1 := (Uuniv.powersetCard (M + 1)).filter
    fun U ↦ HasBinaryPerfectMatching (binaryMatrixOfFinset U)
  let L : Finset (Σ _ : Finset (Fin n × Fin n), Fin n × Fin n) := AM.sigma fun T ↦ Uuniv \ T
  let R : Finset (Σ _ : Finset (Fin n × Fin n), Fin n × Fin n) := AM1.sigma fun U ↦ U
  have hL : L.card = AM.card * (n ^ 2 - M) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun T hT ↦ by
      have hTp := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
      rw [card_sdiff_subset hTp.1, hTp.2, card_univ_fin_prod], Finset.sum_const, smul_eq_mul]
  have hR : R.card = AM1.card * (M + 1) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun U hU ↦
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2, Finset.sum_const, smul_eq_mul]
  rw [← hL, ← hR]
  let φ : (Σ _ : Finset (Fin n × Fin n), Fin n × Fin n) →
      (Σ _ : Finset (Fin n × Fin n), Fin n × Fin n) := fun p ↦ ⟨insert p.2 p.1, p.2⟩
  refine Finset.card_le_card_of_injOn φ (fun ⟨T, e⟩ hp ↦ ?_) (fun ⟨T₁, e₁⟩ hp₁ ⟨T₂, e₂⟩ hp₂ h ↦ ?_)
  · rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp) with ⟨hT, he⟩
    refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩, Finset.mem_insert_self e T⟩)
    · rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he).2,
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2]
    · exact (Finset.mem_filter.mp hT).2.mono (binaryMatrixOfFinset_mono (Finset.subset_insert e T))
  · have hnot1 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁)).2).2
    have hnot2 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂)).2).2
    simp only [φ, Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨hins, rfl⟩
    have h1 := congr_arg (fun s : Finset (Fin n × Fin n) ↦ s.erase e₁) hins
    rw [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at h1
    subst h1; rfl

private lemma uniformBinaryMatrixMeasure_hasBinaryPerfectMatching_step {n M : ℕ}
    (hM1 : M + 1 ≤ n ^ 2) :
    (uniformBinaryMatrixMeasure n M).real {Y | HasBinaryPerfectMatching Y} ≤
      (uniformBinaryMatrixMeasure n (M + 1)).real {Y | HasBinaryPerfectMatching Y} := by
  have hM : M ≤ n ^ 2 := by omega
  rw [uniformBinaryMatrixMeasure_real_hasBinaryPerfectMatching hM,
    uniformBinaryMatrixMeasure_real_hasBinaryPerfectMatching hM1]
  have hc1 : (0 : ℝ) < ((n ^ 2).choose M : ℝ) := by exact_mod_cast Nat.choose_pos hM
  have hc2 : (0 : ℝ) < ((n ^ 2).choose (M + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hM1
  rw [div_le_div_iff₀ hc1 hc2]
  let aM : ℝ := (((Finset.univ.powersetCard M : Finset (Finset (Fin n × Fin n))).filter
    fun T ↦ HasBinaryPerfectMatching (binaryMatrixOfFinset T)).card : ℝ)
  let aM1 : ℝ := (((Finset.univ.powersetCard (M + 1) : Finset (Finset (Fin n × Fin n))).filter
    fun U ↦ HasBinaryPerfectMatching (binaryMatrixOfFinset U)).card : ℝ)
  have hcount : aM * ((n ^ 2 - M : ℕ) : ℝ) ≤ aM1 * ((M : ℝ) + 1) := by
    have hr : ((_ : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_matching_powersetCard_step (n := n) (M := M))
    simpa [aM, aM1] using hr
  have hbinom : ((n ^ 2).choose (M + 1) : ℝ) * ((M : ℝ) + 1) =
      ((n ^ 2).choose M : ℝ) * ((n ^ 2 - M : ℕ) : ℝ) := by
    have hr : (((n ^ 2).choose (M + 1) * (M + 1) : ℕ) : ℝ) =
        (((n ^ 2).choose M * (n ^ 2 - M) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (n ^ 2) M
    simpa using hr
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (M : ℝ) + 1)
  calc aM * ((n ^ 2).choose (M + 1) : ℝ) * ((M : ℝ) + 1)
      = (aM * ((n ^ 2 - M : ℕ) : ℝ)) * ((n ^ 2).choose M : ℝ) := by rw [mul_assoc, hbinom]; ring
    _ ≤ (aM1 * ((M : ℝ) + 1)) * ((n ^ 2).choose M : ℝ) :=
        mul_le_mul_of_nonneg_right hcount hc1.le
    _ = aM1 * ((n ^ 2).choose M : ℝ) * ((M : ℝ) + 1) := by ring

/-- Monotonicity of the binary perfect-matching probability in the number of ones $M$: for
$M_1 \le M_2 \le n^2$, the probability that $Y(n, M)$ admits a perfect matching is non-decreasing
from $M_1$ to $M_2$. -/
theorem uniformBinaryMatrixMeasure_hasBinaryPerfectMatching_mono {n M₁ M₂ : ℕ}
    (h12 : M₁ ≤ M₂) (h2 : M₂ ≤ n ^ 2) :
    (uniformBinaryMatrixMeasure n M₁).real {Y | HasBinaryPerfectMatching Y} ≤
      (uniformBinaryMatrixMeasure n M₂).real {Y | HasBinaryPerfectMatching Y} := by
  induction M₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
      exact (ih (by omega)).trans (uniformBinaryMatrixMeasure_hasBinaryPerfectMatching_step h2)

end Monotonicity

/-! ### Hall minimal-violation dichotomy (`1 ≤ k ≤ (n + 1) / 2`) -/

section HallMinimalViolation

/-- Column neighborhood $\{j \in \mathrm{Fin}\,n \mid \exists i \in A,\; (i, j) \in T\}$ of a row
subset $A \subseteq \mathrm{Fin}\,n$ in a bipartite edge set
$T \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,n$. -/
def rowNeighbors {n : ℕ} (T : Finset (Fin n × Fin n)) (A : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ ∃ i ∈ A, (i, j) ∈ T

/-- Function-level definition of `rowNeighbors`. -/
lemma rowNeighbors_def {n : ℕ} :
    rowNeighbors (n := n) = fun T A ↦ Finset.univ.filter fun j ↦ ∃ i ∈ A, (i, j) ∈ T := rfl

/-- Membership criterion for `rowNeighbors T A`. -/
@[simp, grind =]
lemma mem_rowNeighbors {n : ℕ} {T : Finset (Fin n × Fin n)} {A : Finset (Fin n)} {j : Fin n} :
    j ∈ rowNeighbors T A ↔ ∃ i ∈ A, (i, j) ∈ T := by simp [rowNeighbors]

/-- Monotonicity of `rowNeighbors T` with respect to subset inclusion. -/
theorem rowNeighbors_mono {n : ℕ} (T : Finset (Fin n × Fin n)) {A₁ A₂ : Finset (Fin n)}
    (h : A₁ ⊆ A₂) : rowNeighbors T A₁ ⊆ rowNeighbors T A₂ := fun _ hj ↦
  let ⟨i, hi, hij⟩ := mem_rowNeighbors.mp hj; mem_rowNeighbors.mpr ⟨i, h hi, hij⟩

/-- Hall's marriage theorem for `binaryMatrixOfFinset T`: the binary matrix of $T$ admits a
perfect matching if and only if $|A| \le |\mathrm{rowNeighbors}(T, A)|$ for every row subset
$A \subseteq \mathrm{Fin}\,n$. -/
theorem hasBinaryPerfectMatching_binaryMatrixOfFinset_iff {n : ℕ}
    (T : Finset (Fin n × Fin n)) :
    HasBinaryPerfectMatching (binaryMatrixOfFinset T) ↔
      ∀ A : Finset (Fin n), A.card ≤ (rowNeighbors T A).card := by
  have h1 : HasBinaryPerfectMatching (binaryMatrixOfFinset T) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (i, σ i) ∈ T := by
    simp only [hasBinaryPerfectMatching_iff, binaryMatrixOfFinset_apply]
    refine exists_congr fun σ ↦ forall_congr' fun i ↦ ?_
    split_ifs with hmem <;> simp [hmem]
  rw [h1, ← Equiv.Perm.all_card_le_filter_card_iff_exists (fun i j : Fin n ↦ (i, j) ∈ T)]
  refine forall_congr' fun A ↦ ?_
  convert Iff.rfl using 3
  ext j; simp [rowNeighbors]

/-- Negated Hall criterion: `binaryMatrixOfFinset T` has no perfect matching if and only if some
row subset $A \subseteq \mathrm{Fin}\,n$ satisfies $|\mathrm{rowNeighbors}(T, A)| < |A|$. -/
theorem not_hasBinaryPerfectMatching_binaryMatrixOfFinset_iff {n : ℕ}
    (T : Finset (Fin n × Fin n)) :
    ¬ HasBinaryPerfectMatching (binaryMatrixOfFinset T) ↔
      ∃ A : Finset (Fin n), (rowNeighbors T A).card < A.card := by
  rw [hasBinaryPerfectMatching_binaryMatrixOfFinset_iff]; push Not; rfl

private def transposeFinset {n : ℕ} (T : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  T.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding

private lemma mem_transposeFinset {n : ℕ} {T : Finset (Fin n × Fin n)} {i j : Fin n} :
    (i, j) ∈ transposeFinset T ↔ (j, i) ∈ T := by simp [transposeFinset]

private lemma transposeFinset_transposeFinset {n : ℕ} (T : Finset (Fin n × Fin n)) :
    transposeFinset (transposeFinset T) = T := by ext ⟨i, j⟩; simp [mem_transposeFinset]

private lemma card_transposeFinset {n : ℕ} (T : Finset (Fin n × Fin n)) :
    (transposeFinset T).card = T.card := Finset.card_map _

private def HasSmallMinimalViolation {n : ℕ} (T : Finset (Fin n × Fin n)) : Prop :=
  (∃ i : Fin n, ∀ j : Fin n, (i, j) ∉ T) ∨
    ∃ k ∈ Finset.Icc 2 ((n + 1) / 2),
      ∃ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∃ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
          ∃ S ∈ (A ×ˢ J).powersetCard (2 * (k - 1)),
            S ⊆ T ∧ Disjoint T (A ×ˢ (Finset.univ \ J))

private lemma exists_minimal_hall_violation {n : ℕ} {T : Finset (Fin n × Fin n)}
    {B₀ : Finset (Fin n)} (hB₀ : (rowNeighbors T B₀).card < B₀.card) :
    ∃ (k : ℕ) (A : Finset (Fin n)),
      1 ≤ k ∧ k ≤ B₀.card ∧ A.card = k ∧ (rowNeighbors T A).card = k - 1 ∧
      Disjoint T (A ×ˢ (Finset.univ \ rowNeighbors T A)) ∧
      (k = 1 → ∃ i : Fin n, ∀ j : Fin n, (i, j) ∉ T) ∧
      (2 ≤ k → ∃ S ∈ (A ×ˢ rowNeighbors T A).powersetCard (2 * (k - 1)), S ⊆ T) := by
  classical
  have hex : ∃ k, ∃ A : Finset (Fin n), A.card = k ∧ (rowNeighbors T A).card < A.card :=
    ⟨B₀.card, B₀, rfl, hB₀⟩
  let k := Nat.find hex
  obtain ⟨A, hAk, hAlt⟩ := Nat.find_spec hex
  have hk_le : k ≤ B₀.card := Nat.find_min' hex ⟨B₀, rfl, hB₀⟩
  have hk_min : ∀ C : Finset (Fin n), C.card < k → C.card ≤ (rowNeighbors T C).card := by
    intro C hCk; by_contra hnot; exact Nat.find_min hex hCk ⟨C, rfl, not_le.mp hnot⟩
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hJ_ge : k - 1 ≤ (rowNeighbors T A).card := by
    have her : (A.erase a₀).card = k - 1 := by rw [Finset.card_erase_of_mem ha₀, hAk]
    exact her ▸ (hk_min (A.erase a₀) (by omega)).trans
      (Finset.card_le_card (rowNeighbors_mono T (Finset.erase_subset a₀ A)))
  have hJ_card : (rowNeighbors T A).card = k - 1 := by omega
  have hdisj : Disjoint T (A ×ˢ (Finset.univ \ rowNeighbors T A)) :=
    Finset.disjoint_left.mpr fun ⟨i, _⟩ hijT hijProd ↦
      (Finset.mem_sdiff.mp (Finset.mem_product.mp hijProd).2).2
        (mem_rowNeighbors.mpr ⟨i, (Finset.mem_product.mp hijProd).1, hijT⟩)
  refine ⟨k, A, by omega, hk_le, hAk, hJ_card, hdisj, fun hk_eq ↦ ?_, fun hk2 ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (hAk.trans hk_eq)
    have hempty : rowNeighbors T {i} = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨i, fun j hj ↦ Finset.notMem_empty j
      (hempty ▸ mem_rowNeighbors.mpr ⟨i, Finset.mem_singleton_self i, hj⟩)⟩
  · let J := rowNeighbors T A
    have hcol_two : ∀ j ∈ J, 2 ≤ (A.filter fun i ↦ (i, j) ∈ T).card := fun j hj ↦ by
      by_contra hlt
      obtain ⟨a₁, ha₁A, ha₁T⟩ := mem_rowNeighbors.mp hj
      have hj_not : j ∉ rowNeighbors T (A.erase a₁) := fun hj_er ↦ by
        obtain ⟨i, hi_er, hiT⟩ := mem_rowNeighbors.mp hj_er
        have hsub2 : ({a₁, i} : Finset (Fin n)) ⊆ A.filter fun i' ↦ (i', j) ∈ T := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_filter.mpr ⟨ha₁A, ha₁T⟩
          · exact Finset.mem_singleton.mp hx' ▸
              Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hi_er, hiT⟩
        have hle2 := (Finset.card_pair (Finset.mem_erase.mp hi_er).1.symm).symm.trans_le
          (Finset.card_le_card hsub2)
        omega
      have hsub_er : rowNeighbors T (A.erase a₁) ⊆ J.erase j := fun j' hj' ↦
        Finset.mem_erase.mpr
          ⟨fun heq ↦ hj_not (heq ▸ hj'), rowNeighbors_mono T (Finset.erase_subset a₁ A) hj'⟩
      have her_card : (A.erase a₁).card = k - 1 := by rw [Finset.card_erase_of_mem ha₁A, hAk]
      have hmin_er := hk_min (A.erase a₁) (by omega)
      have hcard_le := (Finset.card_le_card hsub_er).trans_eq
        (by rw [Finset.card_erase_of_mem hj, hJ_card])
      omega
    let TAJ : Finset (Fin n × Fin n) := (A ×ˢ J).filter fun p ↦ p ∈ T
    have hTAJ_card : 2 * (k - 1) ≤ TAJ.card := by
      rw [show TAJ.card = ∑ j ∈ J, (A.filter fun i ↦ (i, j) ∈ T).card by
        simp only [TAJ, Finset.card_filter]; rw [Finset.sum_product, Finset.sum_comm]]
      exact (by rw [Finset.sum_const, smul_eq_mul, hJ_card, mul_comm] :
        2 * (k - 1) = ∑ _j ∈ J, 2).le.trans (Finset.sum_le_sum hcol_two)
    obtain ⟨S, hSTAJ, hScard⟩ := Finset.exists_subset_card_eq hTAJ_card
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hSTAJ.trans (Finset.filter_subset _ _), hScard⟩,
      fun p hp ↦ (Finset.mem_filter.mp (hSTAJ hp)).2⟩

private lemma hasSmallMinimalViolation_of_exists_le {n : ℕ} {T : Finset (Fin n × Fin n)}
    {B₀ : Finset (Fin n)} (hB₀ : (rowNeighbors T B₀).card < B₀.card)
    (hle : B₀.card ≤ (n + 1) / 2) : HasSmallMinimalViolation T := by
  obtain ⟨k, A, hk1, hkB, hAk, hJk, hdisj, hk_one, hk_two⟩ := exists_minimal_hall_violation hB₀
  by_cases hk_eq : k = 1
  · exact Or.inl (hk_one hk_eq)
  · obtain ⟨S, hSpow, hST⟩ := hk_two (by omega)
    exact Or.inr ⟨k, Finset.mem_Icc.mpr ⟨by omega, hkB.trans hle⟩,
      A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAk⟩,
      rowNeighbors T A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJk⟩,
      S, hSpow, hST, hdisj⟩

private lemma hasSmallMinimalViolation_or_transpose {n : ℕ} {T : Finset (Fin n × Fin n)}
    (hnot : ¬ HasBinaryPerfectMatching (binaryMatrixOfFinset T)) :
    HasSmallMinimalViolation T ∨ HasSmallMinimalViolation (transposeFinset T) := by
  obtain ⟨B₀, hB₀⟩ := (not_hasBinaryPerfectMatching_binaryMatrixOfFinset_iff T).mp hnot
  obtain ⟨k, A, hk1, _, hAk, hJk, _, _, _⟩ := exists_minimal_hall_violation hB₀
  have hk_n : k ≤ n := by simpa [hAk] using A.card_le_univ
  by_cases hk_half : k ≤ (n + 1) / 2
  · exact Or.inl (hasSmallMinimalViolation_of_exists_le (by omega) (hAk ▸ hk_half))
  · let B : Finset (Fin n) := Finset.univ \ rowNeighbors T A
    have hBcard : B.card = n + 1 - k := by
      rw [card_sdiff_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hJk]; omega
    have hsub : rowNeighbors (transposeFinset T) B ⊆ Finset.univ \ A := fun i hi ↦ by
      rcases mem_rowNeighbors.mp hi with ⟨j, hjB, hji⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiA ↦
        (Finset.mem_sdiff.mp hjB).2 (mem_rowNeighbors.mpr ⟨i, hiA, mem_transposeFinset.mp hji⟩)⟩
    have hle_compl : (rowNeighbors (transposeFinset T) B).card ≤ n - k :=
      (Finset.card_le_card hsub).trans_eq (by
        rw [card_sdiff_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hAk])
    exact Or.inr (hasSmallMinimalViolation_of_exists_le (B₀ := B) (by omega) (by omega))

private lemma card_not_matching_le_two_mul_smallMinimalViolation {n m : ℕ}
    [DecidablePred (HasSmallMinimalViolation (n := n))] :
    (((Finset.univ.powersetCard m : Finset (Finset (Fin n × Fin n))).filter
        fun T ↦ ¬ HasBinaryPerfectMatching (binaryMatrixOfFinset T)).card) ≤
      2 * ((Finset.univ.powersetCard m : Finset (Finset (Fin n × Fin n))).filter
        fun T ↦ HasSmallMinimalViolation T).card := by
  let Ωm : Finset (Finset (Fin n × Fin n)) := Finset.univ.powersetCard m
  let F₁ := Ωm.filter fun T ↦ HasSmallMinimalViolation T
  let F₂ := Ωm.filter fun T ↦ HasSmallMinimalViolation (transposeFinset T)
  have hsub : (Ωm.filter fun T ↦ ¬ HasBinaryPerfectMatching (binaryMatrixOfFinset T)) ⊆
      F₁ ∪ F₂ := fun T hT ↦
    (hasSmallMinimalViolation_or_transpose (Finset.mem_filter.mp hT).2).elim
      (fun h1 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1, h1⟩))
      (fun h2 ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1, h2⟩))
  have hbij : F₂.card = F₁.card := Finset.card_bij (fun T _ ↦ transposeFinset T)
    (fun T hT ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (card_transposeFinset T).trans (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2⟩,
      (Finset.mem_filter.mp hT).2⟩)
    (fun T₁ _ T₂ _ h ↦ by rw [← transposeFinset_transposeFinset T₁,
      ← transposeFinset_transposeFinset T₂, h])
    (fun U hU ↦ ⟨transposeFinset U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (card_transposeFinset U).trans (Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp hU).1).2⟩, by simpa [transposeFinset_transposeFinset] using
          (Finset.mem_filter.mp hU).2⟩, transposeFinset_transposeFinset U⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le F₁ F₂).trans_eq (by rw [hbij, two_mul]))

end HallMinimalViolation

/-! ### Falling-factorial binomial bounds and quantitative union bound -/

section BinomialAndUnionBounds

private lemma card_filter_subset_disjoint_le_choose {n m : ℕ}
    {S F : Finset (Fin n × Fin n)} (hdisj : Disjoint S F) :
    (((Finset.univ.powersetCard m : Finset (Finset (Fin n × Fin n))).filter
        fun T ↦ S ⊆ T ∧ Disjoint T F).card) ≤
      (n ^ 2 - S.card - F.card).choose (m - S.card) := by
  let W : Finset (Fin n × Fin n) := Finset.univ \ (S ∪ F)
  have hWcard : W.card = n ^ 2 - S.card - F.card := by
    rw [card_sdiff_subset (Finset.subset_univ _), card_univ_fin_prod,
      Finset.card_union_of_disjoint hdisj, Nat.sub_sub]
  rw [← hWcard, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun T ↦ T \ S) (fun T hT ↦ ?_)
    (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    rcases hT with ⟨⟨_, hTcard⟩, hST, hTF⟩
    refine ⟨fun x hx ↦ ?_, by rw [card_sdiff_subset hST, hTcard]⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxT, hxS⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hmem ↦
      (Finset.mem_union.mp hmem).elim hxS (Finset.disjoint_left.mp hTF hxT)⟩
  · simp only [Finset.mem_coe, Finset.mem_filter] at hT₁ hT₂
    dsimp only at heq
    rw [← Finset.union_sdiff_of_subset hT₁.2.1, heq, Finset.union_sdiff_of_subset hT₂.2.1]

private lemma choose_sub_div_choose_self_le_pow :
    ∀ {k m N : ℕ}, k ≤ m → m ≤ N → 0 < N →
      (((N - k).choose (m - k) : ℝ) / (N.choose m : ℝ)) ≤ ((m : ℝ) / (N : ℝ)) ^ k
  | 0, m, N, _, hmN, _ => by
      have hpos : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmN
      simp [div_self hpos.ne']
  | k + 1, m, N, hkm, hmN, _ => by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hkm' : k ≤ m' := by omega
      have hmN' : m' ≤ N' := by omega
      simp only [Nat.add_sub_add_right]
      by_cases hN'0 : N' = 0
      · rcases (by omega : N' = 0 ∧ m' = 0 ∧ k = 0) with ⟨rfl, rfl, rfl⟩; norm_num
      · have hstep := choose_sub_div_choose_self_le_pow hkm' hmN' (Nat.pos_of_ne_zero hN'0)
        have hcN' : (0 : ℝ) < (N'.choose m' : ℝ) := by exact_mod_cast Nat.choose_pos hmN'
        have hcN : (0 : ℝ) < ((N' + 1).choose (m' + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hmN
        have hident : ((N' + 1 : ℝ) * (N'.choose m' : ℝ)) =
            (((N' + 1).choose (m' + 1) : ℝ) * (m' + 1 : ℝ)) := by
          exact_mod_cast Nat.add_one_mul_choose_eq N' m'
        have hratio_eq : (N'.choose m' : ℝ) / ((N' + 1).choose (m' + 1) : ℝ) =
            ((m' + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ) := by
          rw [div_eq_div_iff hcN.ne' (by positivity)]; push_cast; linarith [hident]
        have hfrac_le : (m' : ℝ) / (N' : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmN_real : (m' : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hmN'
          push_cast; linarith
        calc (((N' - k).choose (m' - k) : ℝ) / ((N' + 1).choose (m' + 1) : ℝ))
            = (((N' - k).choose (m' - k) : ℝ) / (N'.choose m' : ℝ)) *
                ((N'.choose m' : ℝ) / ((N' + 1).choose (m' + 1) : ℝ)) := by
              rw [div_mul_div_cancel₀ hcN'.ne']
          _ ≤ (((m' + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ)) ^ k *
                (((m' + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ)) := by
              rw [hratio_eq]
              exact mul_le_mul_of_nonneg_right
                (hstep.trans (pow_le_pow_left₀ (by positivity) hfrac_le k)) (by positivity)
          _ = (((m' + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ)) ^ (k + 1) := (pow_succ _ _).symm

private lemma choose_sub_left_div_choose_le_exp_of_add_le :
    ∀ {m F N : ℕ}, F + m ≤ N → 0 < N →
      (((N - F).choose m : ℝ) / (N.choose m : ℝ)) ≤ Real.exp (-(F : ℝ) * (m : ℝ) / (N : ℝ))
  | 0, _, _, _, _ => by simp
  | m + 1, F, N, hFmN, hNpos => by
      have hih := choose_sub_left_div_choose_le_exp_of_add_le (by omega : F + m ≤ N) hNpos
      have hc_m : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      have hc_m1 : (0 : ℝ) < (N.choose (m + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      have h1 : (((N - F).choose (m + 1) : ℝ) * (m + 1 : ℝ)) =
          (((N - F).choose m : ℝ) * ((N - F - m : ℕ) : ℝ)) := by
        exact_mod_cast Nat.choose_succ_right_eq (N - F) m
      have h2 : ((N.choose (m + 1) : ℝ) * (m + 1 : ℝ)) =
          ((N.choose m : ℝ) * ((N - m : ℕ) : ℝ)) := by
        exact_mod_cast Nat.choose_succ_right_eq N m
      have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - m)
      have hsplit : (((N - F).choose (m + 1) : ℝ) / (N.choose (m + 1) : ℝ)) =
          (((N - F).choose m : ℝ) / (N.choose m : ℝ)) *
            (((N - F - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ)) := by
        rw [div_mul_div_comm, div_eq_div_iff hc_m1.ne' (mul_pos hc_m hNm_pos).ne']
        refine mul_right_cancel₀ (by positivity : (m + 1 : ℝ) ≠ 0) ?_
        calc (((N - F).choose (m + 1) : ℝ) * ((N.choose m : ℝ) * ((N - m : ℕ) : ℝ))) * (m + 1 : ℝ)
            = (((N - F).choose (m + 1) : ℝ) * (m + 1 : ℝ)) *
                ((N.choose m : ℝ) * ((N - m : ℕ) : ℝ)) := by ring
          _ = (((N - F).choose m : ℝ) * ((N - F - m : ℕ) : ℝ)) *
                ((N.choose (m + 1) : ℝ) * (m + 1 : ℝ)) := by rw [h1, h2]
          _ = (((N - F).choose m : ℝ) * ((N - F - m : ℕ) : ℝ) * (N.choose (m + 1) : ℝ)) *
                (m + 1 : ℝ) := by ring
      have hfactor_le : (((N - F - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ)) ≤
          Real.exp (-(F : ℝ) / (N : ℝ)) := by
        rw [show N - F - m = N - m - F by omega, Nat.cast_sub (by omega : F ≤ N - m), sub_div,
          div_self hNm_pos.ne']
        have hdiv : (F : ℝ) / (N : ℝ) ≤ (F : ℝ) / ((N - m : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg F) hNm_pos (by exact_mod_cast Nat.sub_le N m)
        exact (by simp only [neg_div]; linarith :
          1 - (F : ℝ) / ((N - m : ℕ) : ℝ) ≤ -(F : ℝ) / (N : ℝ) + 1).trans (Real.add_one_le_exp _)
      rw [hsplit]
      exact (mul_le_mul hih hfactor_le (by positivity) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; push_cast; ring)

private lemma choose_sub_left_div_choose_le_exp {m F N : ℕ} (hFN : F ≤ N) (hNpos : 0 < N) :
    (((N - F).choose m : ℝ) / (N.choose m : ℝ)) ≤ Real.exp (-(F : ℝ) * (m : ℝ) / (N : ℝ)) := by
  by_cases hFm : F + m ≤ N
  · exact choose_sub_left_div_choose_le_exp_of_add_le hFm hNpos
  · rw [Nat.choose_eq_zero_of_lt (by omega : N - F < m), Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

private lemma choose_sub_sub_div_choose_le {k m F N : ℕ} (hkm : k ≤ m) (hmN : m ≤ N)
    (hkFN : k + F ≤ N) (hNpos : 0 < N) :
    (((N - k - F).choose (m - k) : ℝ) / (N.choose m : ℝ)) ≤
      ((m : ℝ) / (N : ℝ)) ^ k * Real.exp (-(F : ℝ) * ((m - k : ℕ) : ℝ) / (N : ℝ)) := by
  by_cases hNk0 : N - k = 0
  · rw [show k = N by omega, show m = N by omega, show F = 0 by omega]
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
    simp [div_self hN_ne]
  · have hNk_pos : 0 < N - k := Nat.pos_of_ne_zero hNk0
    have hcNk : (0 : ℝ) < ((N - k).choose (m - k) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m - k ≤ N - k)
    have h1 := choose_sub_div_choose_self_le_pow hkm hmN hNpos
    have h2 := choose_sub_left_div_choose_le_exp (m := m - k) (by omega : F ≤ N - k) hNk_pos
    have hexp_mono : Real.exp (-(F : ℝ) * ((m - k : ℕ) : ℝ) / ((N - k : ℕ) : ℝ)) ≤
        Real.exp (-(F : ℝ) * ((m - k : ℕ) : ℝ) / (N : ℝ)) := by
      rw [Real.exp_le_exp]
      have hdiv : (F : ℝ) * ((m - k : ℕ) : ℝ) / (N : ℝ) ≤
          (F : ℝ) * ((m - k : ℕ) : ℝ) / ((N - k : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hNk_pos)
          (by exact_mod_cast Nat.sub_le N k)
      simp only [neg_mul, neg_div]; linarith
    rw [show (((N - k - F).choose (m - k) : ℝ) / (N.choose m : ℝ)) =
        (((N - k).choose (m - k) : ℝ) / (N.choose m : ℝ)) *
          (((N - k - F).choose (m - k) : ℝ) / ((N - k).choose (m - k) : ℝ)) by
      rw [mul_comm, div_mul_div_cancel₀ hcNk.ne']]
    exact mul_le_mul h1 (h2.trans hexp_mono) (by positivity) (by positivity)

private lemma combinatorics_factor_le {n k : ℕ} (hn : 0 < n) (hk2 : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) * ((k * (k - 1)).choose (2 * (k - 1)) : ℝ) *
        (x / (n : ℝ) ^ 2) ^ (2 * (k - 1)) ≤
      (n : ℝ) * (Real.exp 4) ^ k * (x / (n : ℝ)) ^ (2 * (k - 1)) := by
  let s : ℕ := 2 * (k - 1)
  have hc1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
  have hc2 : (n.choose (k - 1) : ℝ) ≤ (n : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) :=
    Nat.choose_le_pow_div (k - 1) n
  have hc3 : ((k * (k - 1)).choose s : ℝ) ≤
      (((k * (k - 1) : ℕ) : ℝ) ^ s) / (s.factorial : ℝ) := Nat.choose_le_pow_div s (k * (k - 1))
  have hf1 : (k : ℝ) ^ (k - 1) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by omega)) (by positivity)).trans
      (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k)
  have hf2 : ((k - 1 : ℕ) : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    (Real.pow_div_factorial_le_exp ((k - 1 : ℕ) : ℝ) (Nat.cast_nonneg _) (k - 1)).trans
      (Real.exp_le_exp.mpr (by exact_mod_cast Nat.sub_le k 1))
  have hf3 : (((k * (k - 1) : ℕ) : ℝ) ^ (k - 1)) / (s.factorial : ℝ) ≤ Real.exp (2 * (k : ℝ)) := by
    have hks : ((k * (k - 1) : ℕ) : ℝ) ≤ (s : ℝ) * (s : ℝ) := by
      have hnat : k * (k - 1) ≤ s * s :=
        (Nat.mul_le_mul_right (k - 1) (by omega : k ≤ 4 * (k - 1))).trans_eq (by dsimp [s]; ring)
      exact_mod_cast hnat
    have hpow : (((k * (k - 1) : ℕ) : ℝ) ^ (k - 1)) ≤ (s : ℝ) ^ s :=
      (pow_le_pow_left₀ (by positivity) hks (k - 1)).trans_eq
        (by rw [mul_pow, ← pow_add, show (k - 1) + (k - 1) = s by omega])
    exact (div_le_div_of_nonneg_right hpow (by positivity)).trans
      ((Real.pow_div_factorial_le_exp (s : ℝ) (Nat.cast_nonneg s) s).trans
        (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : s ≤ 2 * k))))
  have hsplit_pow : (((k * (k - 1) : ℕ) : ℝ) ^ s) =
      (k : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ (k - 1) * (((k * (k - 1) : ℕ) : ℝ) ^ (k - 1)) := by
    rw [show s = (k - 1) + (k - 1) by omega, pow_add]; congr 1; rw [Nat.cast_mul, mul_pow]
  have hexp4 : Real.exp (k : ℝ) * Real.exp (k : ℝ) * Real.exp (2 * (k : ℝ)) = (Real.exp 4) ^ k := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
  have hprod_choose :
      (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) * ((k * (k - 1)).choose s : ℝ) ≤
        (n : ℝ) ^ k * (n : ℝ) ^ (k - 1) * (Real.exp 4) ^ k := by
    refine (mul_le_mul (mul_le_mul hc1 hc2 (by positivity) (by positivity)) hc3
      (by positivity) (by positivity)).trans ?_
    rw [hsplit_pow]
    calc ((n : ℝ) ^ k / (k.factorial : ℝ)) * ((n : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            (((k : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ (k - 1) *
              (((k * (k - 1) : ℕ) : ℝ) ^ (k - 1))) / (s.factorial : ℝ))
        = (n : ℝ) ^ k * (n : ℝ) ^ (k - 1) *
            (((k : ℝ) ^ (k - 1) / (k.factorial : ℝ)) *
              (((k - 1 : ℕ) : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
              ((((k * (k - 1) : ℕ) : ℝ) ^ (k - 1)) / (s.factorial : ℝ))) := by ring
      _ ≤ (n : ℝ) ^ k * (n : ℝ) ^ (k - 1) *
            (Real.exp (k : ℝ) * Real.exp (k : ℝ) * Real.exp (2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hf1 hf2 (by positivity) (Real.exp_pos _).le) hf3
              (by positivity) (by positivity)) (by positivity)
      _ = (n : ℝ) ^ k * (n : ℝ) ^ (k - 1) * (Real.exp 4) ^ k := by rw [hexp4]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hns_ne : (n : ℝ) ^ s ≠ 0 := pow_ne_zero s hn_ne
  have hnk : (n : ℝ) ^ k * (n : ℝ) ^ (k - 1) = (n : ℝ) * (n : ℝ) ^ s := by
    rw [← pow_add, show k + (k - 1) = 1 + s by omega, pow_add, pow_one]
  refine (mul_le_mul_of_nonneg_right hprod_choose (by positivity)).trans_eq ?_
  calc ((n : ℝ) ^ k * (n : ℝ) ^ (k - 1) * (Real.exp 4) ^ k) * (x / (n : ℝ) ^ 2) ^ s
      = ((n : ℝ) * (n : ℝ) ^ s * (Real.exp 4) ^ k) *
          (x ^ s / ((n : ℝ) ^ s * (n : ℝ) ^ s)) := by rw [hnk, div_pow, sq, mul_pow]
    _ = (n : ℝ) * (Real.exp 4) ^ k * (x ^ s / (n : ℝ) ^ s) := by field_simp
    _ = (n : ℝ) * (Real.exp 4) ^ k * (x / (n : ℝ)) ^ s := by rw [div_pow]

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  congr 1; ext x; simp; tauto

private lemma prob_not_matching_le {n m : ℕ} (hn8 : 8 ≤ n) (hm_sq : m ≤ n ^ 2)
    (hlog8 : (8 : ℝ) ≤ Real.log (n : ℝ))
    (hm_lo : (n : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ 2 * (n : ℝ) * Real.log (n : ℝ)) :
    1 - (uniformBinaryMatrixMeasure n m).real {Y | HasBinaryPerfectMatching Y} ≤
      2 * (Real.exp (-((m : ℝ) / (n : ℝ) - Real.log (n : ℝ))) +
        ∑ k ∈ Finset.Icc 2 ((n + 1) / 2),
          (4 * Real.exp 4 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-1 / 16 : ℝ)) ^ k) := by
  classical
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hnsq_pos : 0 < n ^ 2 := by positivity
  have h8nm : 8 * n ≤ m := by exact_mod_cast (by nlinarith : 8 * (n : ℝ) ≤ (m : ℝ))
  let Ωm : Finset (Finset (Fin n × Fin n)) := Finset.univ.powersetCard m
  have hC_pos : (0 : ℝ) < ((n ^ 2).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm_sq
  have hcompl : 1 - (uniformBinaryMatrixMeasure n m).real {Y | HasBinaryPerfectMatching Y} =
      ((Ωm.filter fun T ↦ ¬ HasBinaryPerfectMatching (binaryMatrixOfFinset T)).card : ℝ) /
        ((n ^ 2).choose m : ℝ) := by
    rw [uniformBinaryMatrixMeasure_real_hasBinaryPerfectMatching hm_sq]
    have hsum_r : ((Ωm.filter fun T ↦ HasBinaryPerfectMatching (binaryMatrixOfFinset T)).card :
        ℝ) + ((Ωm.filter fun T ↦ ¬ HasBinaryPerfectMatching (binaryMatrixOfFinset T)).card : ℝ) =
        ((n ^ 2).choose m : ℝ) := by
      exact_mod_cast (card_filter_add_card_filter_not Ωm _).trans (card_powersetCard_univ n m)
    rw [one_sub_div hC_pos.ne']; congr 1; dsimp only [Ωm] at hsum_r ⊢; linarith
  rw [hcompl]
  have htwo : ((Ωm.filter fun T ↦ ¬ HasBinaryPerfectMatching (binaryMatrixOfFinset T)).card : ℝ) /
      ((n ^ 2).choose m : ℝ) ≤
        2 * (((Ωm.filter fun T ↦ HasSmallMinimalViolation T).card : ℝ) /
          ((n ^ 2).choose m : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast card_not_matching_le_two_mul_smallMinimalViolation) hC_pos.le
  refine htwo.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let E₁ : Finset (Finset (Fin n × Fin n)) :=
    (Finset.univ : Finset (Fin n)).biUnion fun i ↦
      Ωm.filter fun T ↦ (∅ : Finset (Fin n × Fin n)) ⊆ T ∧
        Disjoint T ({i} ×ˢ (Finset.univ : Finset (Fin n)))
  let E₂ : ℕ → Finset (Finset (Fin n × Fin n)) := fun k ↦
    ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun A ↦
      ((Finset.univ : Finset (Fin n)).powersetCard (k - 1)).biUnion fun J ↦
        ((A ×ˢ J).powersetCard (2 * (k - 1))).biUnion fun S ↦
          Ωm.filter fun T ↦ S ⊆ T ∧ Disjoint T (A ×ˢ (Finset.univ \ J))
  have hsub_union : (Ωm.filter fun T ↦ HasSmallMinimalViolation T) ⊆
      E₁ ∪ (Finset.Icc 2 ((n + 1) / 2)).biUnion E₂ := fun T hT ↦ by
    rcases Finset.mem_filter.mp hT with ⟨hTΩ, ⟨i, hi⟩ | ⟨k, hk, A, hA, J, hJ, S, hS, hST, hdisj⟩⟩
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨hTΩ, Finset.empty_subset T, Finset.disjoint_left.mpr ?_⟩⟩)
      rintro ⟨i', j'⟩ hmemT hmemProd
      exact hi j' ((Finset.mem_singleton.mp (Finset.mem_product.mp hmemProd).1) ▸ hmemT)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk,
        Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_biUnion.mpr ⟨J, hJ,
          Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨hTΩ, hST, hdisj⟩⟩⟩⟩⟩)
  have hunion_card : ((Ωm.filter fun T ↦ HasSmallMinimalViolation T).card : ℝ) ≤
      (E₁.card : ℝ) + ∑ k ∈ Finset.Icc 2 ((n + 1) / 2), ((E₂ k).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_union).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hsplit_div : ((Ωm.filter fun T ↦ HasSmallMinimalViolation T).card : ℝ) /
      ((n ^ 2).choose m : ℝ) ≤
        (E₁.card : ℝ) / ((n ^ 2).choose m : ℝ) +
          ∑ k ∈ Finset.Icc 2 ((n + 1) / 2), ((E₂ k).card : ℝ) / ((n ^ 2).choose m : ℝ) := by
    rw [← Finset.sum_div, ← add_div]
    exact div_le_div_of_nonneg_right hunion_card hC_pos.le
  refine hsplit_div.trans (add_le_add ?_ (Finset.sum_le_sum fun k hk ↦ ?_))
  · have hE1_nat : E₁.card ≤ n * (n ^ 2 - n).choose m :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ ↦ by
        simpa using card_filter_subset_disjoint_le_choose (m := m)
          (Finset.disjoint_empty_left ({i} ×ˢ (Finset.univ : Finset (Fin n))))).trans_eq (by simp))
    have hE1_div : (E₁.card : ℝ) / ((n ^ 2).choose m : ℝ) ≤
        (n : ℝ) * (((n ^ 2 - n).choose m : ℝ) / ((n ^ 2).choose m : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hE1_nat) hC_pos.le
    refine (hE1_div.trans (mul_le_mul_of_nonneg_left
      (choose_sub_left_div_choose_le_exp (by nlinarith : n ≤ n ^ 2) hnsq_pos) hn_rpos.le)).trans_eq
      ?_
    have harg : -((m : ℝ) / (n : ℝ) - Real.log (n : ℝ)) =
        Real.log (n : ℝ) + (-(n : ℝ) * (m : ℝ) / ((n ^ 2 : ℕ) : ℝ)) := by
      push_cast; field_simp [hn_rpos.ne']; ring
    rw [harg, Real.exp_add, Real.exp_log hn_rpos]
  · rcases Finset.mem_Icc.mp hk with ⟨hk2, hk_half⟩
    let s : ℕ := 2 * (k - 1)
    let Fk : ℕ := k * (n - (k - 1))
    have hk_le_n : k ≤ n := by omega
    have hs_le_m : s ≤ m := by omega
    have hEk_nat : (E₂ k).card ≤
        n.choose k * n.choose (k - 1) * (k * (k - 1)).choose s *
          (n ^ 2 - s - Fk).choose (m - s) := by
      calc (E₂ k).card
          ≤ ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
                ∑ S ∈ (A ×ˢ J).powersetCard s,
                  (Ωm.filter fun T ↦ S ⊆ T ∧ Disjoint T (A ×ˢ (Finset.univ \ J))).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
        _ ≤ ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
                ∑ _S ∈ (A ×ˢ J).powersetCard s, (n ^ 2 - s - Fk).choose (m - s) := by
            refine Finset.sum_le_sum fun A hA ↦ Finset.sum_le_sum fun J hJ ↦
              Finset.sum_le_sum fun S hS ↦ ?_
            rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
            have hSF_disj : Disjoint S (A ×ˢ (Finset.univ \ J)) :=
              Disjoint.mono_left hSsub (Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
                (Finset.mem_sdiff.mp (Finset.mem_product.mp h2).2).2 (Finset.mem_product.mp h1).2)
            have hFcard : (A ×ˢ (Finset.univ \ J)).card = Fk := by
              rw [Finset.card_product, (Finset.mem_powersetCard.mp hA).2,
                card_sdiff_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin,
                (Finset.mem_powersetCard.mp hJ).2]
            simpa [hScard, hFcard] using card_filter_subset_disjoint_le_choose hSF_disj
        _ = n.choose k * n.choose (k - 1) * (k * (k - 1)).choose s *
              (n ^ 2 - s - Fk).choose (m - s) := by
            rw [Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun J hJ ↦ by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_product,
                (Finset.mem_powersetCard.mp hA).2, (Finset.mem_powersetCard.mp hJ).2]]
            simp [Finset.card_powersetCard, mul_assoc]
    have hsF_le : s + Fk ≤ n ^ 2 :=
      (Nat.add_le_add_right (Nat.mul_le_mul_right (k - 1) hk2) _).trans
        ((by rw [← Nat.mul_add, show k - 1 + (n - (k - 1)) = n by omega] :
            k * (k - 1) + Fk = k * n).le.trans
          (by rw [sq]; exact Nat.mul_le_mul_right n hk_le_n))
    have hbin_k := choose_sub_sub_div_choose_le hs_le_m hm_sq hsF_le hnsq_pos
    have hcomb := combinatorics_factor_le hn_pos hk2 (Nat.cast_nonneg m)
    have hEk_div : ((E₂ k).card : ℝ) / ((n ^ 2).choose m : ℝ) ≤
        (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) * ((k * (k - 1)).choose s : ℝ) *
          (((n ^ 2 - s - Fk).choose (m - s) : ℝ) / ((n ^ 2).choose m : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hEk_nat) hC_pos.le
    have hm_div_hi : (m : ℝ) / (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hn_rpos]; linarith
    have hlog_pow : ((m : ℝ) / (n : ℝ)) ^ s ≤ (4 * (Real.log (n : ℝ)) ^ 2) ^ k :=
      (pow_le_pow_left₀ (by positivity) hm_div_hi s).trans
        ((pow_le_pow_right₀ (by linarith) (by omega : s ≤ 2 * k)).trans_eq
          (by rw [pow_mul]; ring))
    have hFk_ge : (1 + (k : ℝ) / 16) * (8 / 7 : ℝ) * (n : ℝ) ≤ (Fk : ℝ) := by
      rcases eq_or_lt_of_le hk2 with rfl | hk3
      · have hr : 18 * (n : ℝ) ≤ 14 * ((2 * (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 18 * n ≤ 14 * (2 * (n - 1)))
        dsimp only [Fk]; push_cast at hr ⊢; linarith
      · have hnat : (16 + k) * n ≤ 14 * Fk :=
          (Nat.mul_le_mul_right n (by omega : 16 + k ≤ 7 * k)).trans
            ((Nat.mul_le_mul_left (7 * k) (by omega : n ≤ 2 * (n - (k - 1)))).trans_eq
              (by dsimp [Fk]; ring))
        have hr : ((16 + k : ℕ) : ℝ) * (n : ℝ) ≤ 14 * (Fk : ℝ) := by exact_mod_cast hnat
        push_cast at hr; linarith
    have hms_ge : (7 / 8 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) ≤ ((m - s : ℕ) : ℝ) := by
      have hr : 7 * (m : ℝ) ≤ 8 * ((m - s : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 7 * m ≤ 8 * (m - s))
      linarith
    have hdiv_k : (1 + (k : ℝ) / 16) * Real.log (n : ℝ) ≤
        (Fk : ℝ) * ((m - s : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, le_div_iff₀ (pow_pos hn_rpos 2)]
      have hprod := mul_le_mul hFk_ge hms_ge (by positivity) (Nat.cast_nonneg Fk)
      linarith
    have hexp_k : (n : ℝ) * Real.exp (-(Fk : ℝ) * ((m - s : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ)) ≤
        ((n : ℝ) ^ (-1 / 16 : ℝ)) ^ k := by
      nth_rw 1 [← Real.exp_log hn_rpos]
      rw [← Real.exp_add, Real.rpow_def_of_pos hn_rpos, ← Real.exp_nat_mul, Real.exp_le_exp]
      simp only [neg_mul, neg_div]; linarith
    calc ((E₂ k).card : ℝ) / ((n ^ 2).choose m : ℝ)
        ≤ ((n.choose k : ℝ) * (n.choose (k - 1) : ℝ) * ((k * (k - 1)).choose s : ℝ) *
            ((m : ℝ) / (n : ℝ) ^ 2) ^ s) *
            Real.exp (-(Fk : ℝ) * ((m - s : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ)) := by
          refine (hEk_div.trans (mul_le_mul_of_nonneg_left hbin_k (by positivity))).trans_eq ?_
          rw [Nat.cast_pow]; ring
      _ ≤ ((Real.exp 4) ^ k * ((m : ℝ) / (n : ℝ)) ^ s) *
            ((n : ℝ) * Real.exp (-(Fk : ℝ) * ((m - s : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ))) :=
          (mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le).trans_eq (by ring)
      _ ≤ ((Real.exp 4) ^ k * (4 * (Real.log (n : ℝ)) ^ 2) ^ k) *
            ((n : ℝ) ^ (-1 / 16 : ℝ)) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_pow (by positivity)) hexp_k
            (by positivity) (by positivity)
      _ = (4 * Real.exp 4 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-1 / 16 : ℝ)) ^ k := by
          rw [← mul_pow, ← mul_pow]; congr 1; ring

end BinomialAndUnionBounds

/-! ### Erdős–Rényi random `{0, 1}`-matrix perfect matching theorem -/

section ErdosRenyiLimit

private lemma sum_Icc_two_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (K : ℕ) :
    (∑ k ∈ Finset.Icc 2 K, r ^ k) ≤ 2 * r ^ 2 := by
  by_cases hK1 : K < 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have h1K : 1 ≤ K := not_lt.mp hK1
    clear hK1
    suffices hinv : (∑ k ∈ Finset.Icc 2 K, r ^ k) + 2 * r ^ (K + 1) ≤ 2 * r ^ 2 by
      linarith [show 0 ≤ 2 * r ^ (K + 1) by positivity]
    induction K, h1K using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
        have hins : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp : m + 1 ∉ Finset.Icc 2 m)]
        have hstep : r ^ (m + 1) + 2 * r ^ (m + 1 + 1) ≤ 2 * r ^ (m + 1) := by
          calc r ^ (m + 1) + 2 * r ^ (m + 1 + 1)
              = r ^ (m + 1) * (1 + 2 * r) := by ring
            _ ≤ r ^ (m + 1) * 2 := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0 _)
            _ = 2 * r ^ (m + 1) := by ring
        linarith

private lemma tendsto_log_sq_mul_rpow_neg {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-α)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (α / 2)) ^ 2) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop (half_pos hα)).tendsto_div_nhds_zero).pow 2
  refine (hreal.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply]
  rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (α / 2)) 2, ← Real.rpow_mul hnr.le,
    show α / 2 * (2 : ℕ) = α by push_cast; ring, Real.rpow_neg hnr.le, div_eq_mul_inv]

/-- **Erdős–Rényi random $\{0, 1\}$-matrix perfect matching theorem**: if $M(n) \le n^2$ eventually
and $M(n) / n - \log n \to +\infty$ as $n \to \infty$, then the probability under
`uniformBinaryMatrixMeasure n (M n)` that the random binary matrix admits a perfect matching tends
to $1$. -/
theorem tendsto_uniformBinaryMatrixMeasure_hasBinaryPerfectMatching {M : ℕ → ℕ}
    (hM_le : ∀ᶠ n in atTop, M n ≤ n ^ 2)
    (hER : Tendsto (fun n : ℕ ↦ (M n : ℝ) / (n : ℝ) - Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (uniformBinaryMatrixMeasure n (M n)).real {Y | HasBinaryPerfectMatching Y})
      atTop (𝓝 1) := by
  let B : ℕ → ℕ := fun n ↦ ⌊2 * (n : ℝ) * Real.log (n : ℝ)⌋₊
  let M' : ℕ → ℕ := fun n ↦ min (M n) (B n)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB_ER : Tendsto (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ) - Real.log (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1 : ℝ) hlog_top)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdiv : 2 * Real.log (n : ℝ) - 1 / (n : ℝ) ≤ (B n : ℝ) / (n : ℝ) := by
      have := div_le_div_of_nonneg_right (Nat.sub_one_lt_floor (2 * (n : ℝ) * Real.log (n : ℝ))).le
        hnr.le
      have hsplit : (2 * (n : ℝ) * Real.log (n : ℝ) - 1) / (n : ℝ) =
          2 * Real.log (n : ℝ) - 1 / (n : ℝ) := by field_simp [hnr.ne']
      linarith
    have hinv_le : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hnr.le
    linarith
  have hM'_ER : Tendsto (fun n : ℕ ↦ (M' n : ℝ) / (n : ℝ) - Real.log (n : ℝ)) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ by
      filter_upwards [tendsto_atTop.mp hER b, tendsto_atTop.mp hB_ER b] with n h1 h2
      rcases min_choice (M n) (B n) with hmin | hmin <;> simpa [M', hmin]
  let r : ℕ → ℝ := fun n ↦ 4 * Real.exp 4 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-1 / 16 : ℝ)
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 4 * Real.exp 4 * 0 by norm_num]
    simpa only [r, mul_assoc, neg_div] using
      (tendsto_log_sq_mul_rpow_neg (by norm_num : (0 : ℝ) < 1 / 16)).const_mul (4 * Real.exp 4)
  let U : ℕ → ℝ := fun n ↦
    2 * (Real.exp (-((M' n : ℝ) / (n : ℝ) - Real.log (n : ℝ))) + 2 * (r n) ^ 2)
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-((M' n : ℝ) / (n : ℝ) - Real.log (n : ℝ))))
        atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hM'_ER)
    rw [show (0 : ℝ) = 2 * (0 + 2 * 0 ^ 2) by norm_num]
    exact (hexp0.add ((hr_lim.pow 2).const_mul 2)).const_mul 2
  have hcomp_lim : Tendsto (fun n : ℕ ↦
      1 - (uniformBinaryMatrixMeasure n (M n)).real {Y | HasBinaryPerfectMatching Y})
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ sub_nonneg.mpr measureReal_le_one) ?_ hU_lim
    filter_upwards [hM_le, eventually_ge_atTop 8, hM'_ER.eventually_ge_atTop 0,
      hlog_top.eventually_ge_atTop 8,
      hr_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hMn_sq hn8 hM'_diff hlog8 hr_half
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
    have hM'_le_M : M' n ≤ M n := Nat.min_le_left _ _
    have hM'_lo : (n : ℝ) * Real.log (n : ℝ) ≤ (M' n : ℝ) := by
      have hdiv : Real.log (n : ℝ) ≤ (M' n : ℝ) / (n : ℝ) := by linarith
      rwa [le_div_iff₀ hnr_pos, mul_comm] at hdiv
    have hM'_hi : (M' n : ℝ) ≤ 2 * (n : ℝ) * Real.log (n : ℝ) :=
      (by exact_mod_cast Nat.min_le_right (M n) (B n) : (M' n : ℝ) ≤ (B n : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hmono := uniformBinaryMatrixMeasure_hasBinaryPerfectMatching_mono hM'_le_M hMn_sq
    have hprob := prob_not_matching_le hn8 (hM'_le_M.trans hMn_sq) hlog8 hM'_lo hM'_hi
    have hgeom := sum_Icc_two_pow_le (by dsimp only [r]; positivity) hr_half ((n + 1) / 2)
    dsimp only [r] at hgeom; dsimp only [U, r]; linarith
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcomp_lim

/-- Matrix-form Erdős–Rényi limit theorem via `ProbabilityTheory.matchingCost`: if $M(n) \le n^2$
eventually and $M(n) / n - \log n \to +\infty$ as $n \to \infty$, then
$\mathbb{P}(\sup_\sigma \sum_{i=1}^n Y(n, M(n))_{i, \sigma(i)} = n) \to 1$. -/
theorem tendsto_uniformBinaryMatrixMeasure_sSup_matchingCost {M : ℕ → ℕ}
    (hM_le : ∀ᶠ n in atTop, M n ≤ n ^ 2)
    (hER : Tendsto (fun n : ℕ ↦ (M n : ℝ) / (n : ℝ) - Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (uniformBinaryMatrixMeasure n (M n)).real
        {Y | sSup (Set.range (matchingCost (fun i j ↦ (Y i j : ℝ)))) = (n : ℝ)})
      atTop (𝓝 1) := by
  classical
  refine (tendsto_uniformBinaryMatrixMeasure_hasBinaryPerfectMatching hM_le hER).congr' ?_
  filter_upwards [hM_le] with n hMn
  rw [uniformBinaryMatrixMeasure_real_apply hMn {Y | HasBinaryPerfectMatching Y},
    uniformBinaryMatrixMeasure_real_apply hMn
      {Y | sSup (Set.range (matchingCost (fun i j ↦ (Y i j : ℝ)))) = (n : ℝ)}]
  congr 3
  exact Finset.filter_congr fun T _ ↦
    hasBinaryPerfectMatching_iff_sSup_matchingCost (binaryMatrixOfFinset_le_one T)

/-- Power-scale specialization of the Erdős–Rényi perfect matching theorem: for every exponent
$\beta \in (1, 2)$, setting $M(n) = \lfloor n^\beta \rfloor$ satisfies both
$M(n) \le n^2$ eventually and $M(n) / n - \log n \to +\infty$, so both the perfect-matching
probability and the maximum-assignment-weight probability tend to $1$ as $n \to \infty$. -/
theorem tendsto_uniformBinaryMatrixMeasure_natFloor_rpow {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    (∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ β⌋₊ ≤ n ^ 2) ∧
      Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) ^ β⌋₊ : ℝ) / (n : ℝ) - Real.log (n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦
        (uniformBinaryMatrixMeasure n ⌊(n : ℝ) ^ β⌋₊).real {Y | HasBinaryPerfectMatching Y})
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦
        (uniformBinaryMatrixMeasure n ⌊(n : ℝ) ^ β⌋₊).real
          {Y | sSup (Set.range (matchingCost (fun i j ↦ (Y i j : ℝ)))) = (n : ℝ)})
        atTop (𝓝 1) := by
  have hle : ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ β⌋₊ ≤ n ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Nat.floor_le_of_le
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hβ2.le).trans_eq
        (by rw [Real.rpow_two, Nat.cast_pow]))
  have hER : Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) ^ β⌋₊ : ℝ) / (n : ℝ) - Real.log (n : ℝ))
      atTop atTop := by
    have hsub_pos : 0 < β - 1 := sub_pos.mpr hβ1
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (β - 1)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hsub_pos).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1 : ℝ)
      (((tendsto_rpow_atTop hsub_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)))
    filter_upwards [eventually_ge_atTop 1,
      hlog_div.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hlog_le
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_half := (div_le_iff₀ (Real.rpow_pos_of_pos hnr_pos (β - 1))).mp hlog_le
    have h1 := div_le_div_of_nonneg_right (Nat.sub_one_lt_floor ((n : ℝ) ^ β)).le hnr_pos.le
    have h2 : ((n : ℝ) ^ β - 1) / (n : ℝ) = (n : ℝ) ^ (β - 1) - 1 / (n : ℝ) := by
      rw [sub_div, Real.rpow_sub hnr_pos, Real.rpow_one]
    have hinv_le : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hnr_pos.le
    simp only [Function.comp_apply]; linarith
  exact ⟨hle, hER, tendsto_uniformBinaryMatrixMeasure_hasBinaryPerfectMatching hle hER,
    tendsto_uniformBinaryMatrixMeasure_sSup_matchingCost hle hER⟩

/-- Concrete boundary benchmark on $2 \times 2$ binary matrices: with $M = 1$ one entry, no matrix
admits a perfect matching (`(uniformBinaryMatrixMeasure 2 1).real {Y | HasBinaryPerfectMatching Y}
= 0`), whereas with $M = 4$ ones every matrix admits a perfect matching (`= 1`). -/
theorem uniformBinaryMatrixMeasure_fin_two_benchmarks :
    (uniformBinaryMatrixMeasure 2 1).real {Y | HasBinaryPerfectMatching Y} = 0 ∧
      (uniformBinaryMatrixMeasure 2 4).real {Y | HasBinaryPerfectMatching Y} = 1 := by
  refine ⟨?_, ?_⟩
  · rw [uniformBinaryMatrixMeasure_real_hasBinaryPerfectMatching (by decide : 1 ≤ 2 ^ 2)]
    have hempty : ((Finset.univ.powersetCard 1 : Finset (Finset (Fin 2 × Fin 2))).filter
        fun T ↦ HasBinaryPerfectMatching (binaryMatrixOfFinset T)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; rintro T hT ⟨σ, hσ⟩
      have hsum : 2 ≤ (∑ i : Fin 2, ∑ j : Fin 2, binaryMatrixOfFinset T i j) :=
        (by simp : 2 = ∑ _i : Fin 2, 1).le.trans
          ((Finset.sum_le_sum fun i _ ↦ hσ i).trans (Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (σ i))))
      rw [sum_binaryMatrixOfFinset_eq_card, (Finset.mem_powersetCard.mp hT).2] at hsum; omega
    rw [hempty]; simp
  · rw [uniformBinaryMatrixMeasure_real_hasBinaryPerfectMatching (by decide : 4 ≤ 2 ^ 2)]
    have hall : ((Finset.univ.powersetCard 4 : Finset (Finset (Fin 2 × Fin 2))).filter
        fun T ↦ HasBinaryPerfectMatching (binaryMatrixOfFinset T)) = Finset.univ.powersetCard 4 :=
      Finset.filter_eq_self.mpr fun T hT ↦ by
        rw [Finset.eq_of_subset_of_card_le (Finset.subset_univ T)
          (by rw [(Finset.mem_powersetCard.mp hT).2]; decide)]
        exact ⟨Equiv.refl (Fin 2), fun _ ↦ by simp⟩
    rw [hall, card_powersetCard_univ]; norm_num

end ErdosRenyiLimit

end Papers.arxiv_2209_05028
