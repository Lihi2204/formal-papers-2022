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

public import Papers.arxiv_2209_05028.Defs
public import Papers.arxiv_2209_05028.BinaryMatrixMatching

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Logic.Equiv.Fintype

/-!
# Subcritical Zero-Minimum Regime and Very Sparse Maximum Regime

This module formalizes under standard Lean axioms Theorem 3, Remark 4, and Theorem 8 of
Mikhail Lifshits and Gilles Mordant, *Extrema of multinomial assignment process*
(`arXiv:2209.05028v1`):

1. **Empty-cell matrix, conditional uniformity, and Erdős–Rényi coupling**:
   the empty-cell indicator matrix `emptyCellMatrix`
   ($\widetilde{Y}_{ij} = \mathbf{1}_{\{X_{ij}=0\}}$), empty-cell count `emptyCellCount`
   ($S = \sum_{i,j} \widetilde{Y}_{ij}$), equivalence of $\min_\sigma \sum_i X_{i, \sigma(i)} = 0$
   with `HasBinaryPerfectMatching (emptyCellMatrix X)`, conditional uniformity of
   `emptyCellMatrix` given `emptyCellCount X = s`, and the product inequality `\eqref{product}`.
2. **Moments, negative association, and Chebyshev lower tail of empty cells**:
   exact expectation $\mathbb{E}[S] = n^2 (1 - p)^m$, negative association of the empty-cell
   indicators $(\widetilde{Y}_{ij})$, variance subadditivity $\mathrm{Var}(S) \le \mathbb{E}[S]$,
   and the Chebyshev lower-tail bound $\mathbb{P}(S < M) \le \mathbb{E}[S] / (\mathbb{E}[S] - M)^2$.
3. **Subcritical zero-minimum limit (Theorem 3 and Remark 4)**:
   when $\limsup_{n \to \infty} m_n p_n / \log n \le c < 1$, or in the boundary logarithmic regime
   $m_n p_n / \log n \le 1 - \log(b \log n) / \log n$ with $b > 1$, the probability that
   $\min_\sigma \sum_i X_{i, \sigma(i)} = 0$ tends to $1$ as $n \to \infty$.
4. **Very sparse regime (Theorem 8)**:
   coupling with i.i.d. uniform particle throws (`hasLaw_wordPairMatrix_pi_uniformOn`) and
   collision-free particle events $A_k = \{u_k \notin U_{k-1},\; v_k \notin V_{k-1}\}$ yields
   $m (1 - 2 m / n) \le \mathbb{E}[\max_\sigma \sum_i X_{i, \sigma(i)}] \le m$, so
   $\mathbb{E}[\max_\sigma \sum_i X_{i, \sigma(i)}] / m \to 1$ whenever $1 \ll m \ll n$.
5. **Concrete non-vacuity witnesses**:
   explicit parameter sequences $m_n = \lfloor \frac{1}{2} n^2 \log n \rfloor$, the $b = 2$
   boundary logarithmic sequence, and $m_n = \lfloor \sqrt{n} \rfloor$.

## Main declarations

- `Papers.arxiv_2209_05028.emptyCellMatrix`,
  `Papers.arxiv_2209_05028.emptyCellCount`,
  `Papers.arxiv_2209_05028.minAssignment_eq_zero_iff_hasBinaryPerfectMatching_emptyCellMatrix`,
  `Papers.arxiv_2209_05028.multinomialMatrixMeasure_real_emptyCellMatrix_and_emptyCellCount_eq`,
  `Papers.arxiv_2209_05028.multinomialMatrixMeasure_real_minAssignment_eq_zero_ge`.
- `Papers.arxiv_2209_05028.integral_emptyCellCount_multinomialMatrixMeasure`,
  `Papers.arxiv_2209_05028.isNegAssociated_emptyCellMatrix_multinomialMatrixMeasure`,
  `Papers.arxiv_2209_05028.variance_emptyCellCount_multinomialMatrixMeasure_le`,
  `Papers.arxiv_2209_05028.multinomialMatrixMeasure_real_emptyCellCount_lt_le`.
- `Papers.arxiv_2209_05028.tendsto_multinomialMatrixMeasure_minAssignment_eq_zero`,
  `Papers.arxiv_2209_05028.HasMultinomialMatrixLaw.tendsto_minAssignment_eq_zero`,
  `Papers.arxiv_2209_05028.tendsto_multinomialMatrixMeasure_minAssignment_eq_zero_critical_log`,
  `Papers.arxiv_2209_05028.HasMultinomialMatrixLaw.tendsto_minAssignment_eq_zero_critical_log`.
- `Papers.arxiv_2209_05028.collisionFreeCount`,
  `Papers.arxiv_2209_05028.le_integral_maxAssignment_multinomialMatrixMeasure`,
  `Papers.arxiv_2209_05028.tendsto_integral_maxAssignment_div_multinomialMatrixMeasure_verySparse`
  (and `HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_verySparse`).
- `Papers.arxiv_2209_05028.witness_subcritical_minAssignment_eq_zero`,
  `Papers.arxiv_2209_05028.witness_critical_log_minAssignment_eq_zero`,
  `Papers.arxiv_2209_05028.witness_verySparse_maxAssignment`.

## Source correspondence

- `main.tex`, Section 1.1 (, `\eqref{alpha}`, lines
  210–218) and Section 2 (lines 764–823): `emptyCellMatrix`, `emptyCellCount`,
  `minAssignment_eq_zero_iff_hasBinaryPerfectMatching_emptyCellMatrix`,
  `multinomialMatrixMeasure_real_emptyCellMatrix_and_emptyCellCount_eq`,
  `multinomialMatrixMeasure_real_minAssignment_eq_zero_ge`,
  `integral_emptyCellCount_multinomialMatrixMeasure`,
  `isNegAssociated_emptyCellMatrix_multinomialMatrixMeasure`,
  `variance_emptyCellCount_multinomialMatrixMeasure_le`,
  `multinomialMatrixMeasure_real_emptyCellCount_lt_le`,
  `tendsto_multinomialMatrixMeasure_minAssignment_eq_zero`,
  `HasMultinomialMatrixLaw.tendsto_minAssignment_eq_zero`.
- `main.tex`, Section 1.1 (Remark 4, lines 220–227):
  `tendsto_multinomialMatrixMeasure_minAssignment_eq_zero_critical_log`,
  `HasMultinomialMatrixLaw.tendsto_minAssignment_eq_zero_critical_log`.
- `main.tex`, Section 1.1 (, `\eqref{Vsparse}`,
  lines 306–320) and Section 2 (lines 1023–1057): `collisionFreeCount`,
  `le_integral_maxAssignment_multinomialMatrixMeasure`,
  `tendsto_integral_maxAssignment_div_multinomialMatrixMeasure_verySparse`,
  `HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_verySparse`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2209_05028

/-! ### Section 1: Empty-cell matrix, conditional uniformity, and Erdős–Rényi coupling -/

section EmptyCellCoupling

/-- Empty-cell indicator matrix $\widetilde{Y}_{ij} = \mathbf{1}_{\{X_{ij} = 0\}}$ of an
$n \times n$ natural-valued count matrix $X$. -/
def emptyCellMatrix {n : ℕ} (X : Fin n → Fin n → ℕ) : Fin n → Fin n → ℕ :=
  fun i j ↦ if X i j = 0 then 1 else 0

/-- Definitional formula for `emptyCellMatrix`. -/
theorem emptyCellMatrix_def {n : ℕ} (X : Fin n → Fin n → ℕ) :
    emptyCellMatrix X = fun i j ↦ if X i j = 0 then 1 else 0 := (rfl)

/-- Entrywise evaluation of `emptyCellMatrix`. -/
@[simp, grind =]
theorem emptyCellMatrix_apply {n : ℕ} (X : Fin n → Fin n → ℕ) (i j : Fin n) :
    emptyCellMatrix X i j = if X i j = 0 then 1 else 0 := (rfl)

/-- Every entry of `emptyCellMatrix X` is at most $1$. -/
theorem emptyCellMatrix_le_one {n : ℕ} (X : Fin n → Fin n → ℕ) (i j : Fin n) :
    emptyCellMatrix X i j ≤ 1 := by
  simp only [emptyCellMatrix_apply]; split_ifs <;> omega

/-- Representation of `emptyCellMatrix X` as `binaryMatrixOfFinset` of the empty-cell set. -/
theorem emptyCellMatrix_eq_binaryMatrixOfFinset {n : ℕ} (X : Fin n → Fin n → ℕ) :
    emptyCellMatrix X =
      binaryMatrixOfFinset (Finset.univ.filter fun p : Fin n × Fin n ↦ X p.1 p.2 = 0) := by
  funext i j; simp [emptyCellMatrix_apply, binaryMatrixOfFinset_apply]

/-- Total number of empty cells $S = \sum_{i, j} \widetilde{Y}_{ij}$ in an $n \times n$ matrix. -/
def emptyCellCount {n : ℕ} (X : Fin n → Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, emptyCellMatrix X i j

/-- Definitional formula for `emptyCellCount`. -/
theorem emptyCellCount_def {n : ℕ} (X : Fin n → Fin n → ℕ) :
    emptyCellCount X = ∑ i : Fin n, ∑ j : Fin n, emptyCellMatrix X i j := (rfl)

/-- `emptyCellCount X` is at most $n^2$. -/
theorem emptyCellCount_le_sq {n : ℕ} (X : Fin n → Fin n → ℕ) :
    emptyCellCount X ≤ n ^ 2 := by
  rw [emptyCellCount_def, emptyCellMatrix_eq_binaryMatrixOfFinset,
    sum_binaryMatrixOfFinset_eq_card]
  exact (Finset.card_le_univ _).trans_eq (by simp [sq])

/-- The minimum assignment cost $\min_\sigma \sum_i X_{i, \sigma(i)}$ vanishes if and only if the
empty-cell indicator matrix $\widetilde{Y}$ admits a binary perfect matching. -/
theorem minAssignment_eq_zero_iff_hasBinaryPerfectMatching_emptyCellMatrix {n : ℕ}
    (X : Fin n → Fin n → ℕ) :
    minAssignment X = 0 ↔ HasBinaryPerfectMatching (emptyCellMatrix X) := by
  rw [le_antisymm_iff, and_iff_left (minAssignment_nonneg X), minAssignment_eq_inf',
    Finset.inf'_le_iff, hasBinaryPerfectMatching_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨perm, _, hperm⟩
    refine ⟨perm, fun i ↦ ?_⟩
    have hle : (X i (perm i) : ℝ) ≤ 0 := by
      have hterm := Finset.single_le_sum
        (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦
          (Nat.cast_nonneg (X j (perm j)) : (0 : ℝ) ≤ (X j (perm j) : ℝ)))
        (Finset.mem_univ i)
      rw [assignmentSum_apply] at hperm; linarith
    have h0 : X i (perm i) = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    simp [emptyCellMatrix_apply, h0]
  · rintro ⟨perm, hperm⟩
    refine ⟨perm, Finset.mem_univ perm, ?_⟩
    rw [assignmentSum_apply]
    have h0 : ∀ i : Fin n, X i (perm i) = 0 := fun i ↦ by
      have hi := hperm i; simp only [emptyCellMatrix_apply] at hi; split_ifs at hi with h <;> omega
    simp [h0]

private lemma measurableSet_matrixSet' {n : ℕ} (S : Set (Fin n → Fin n → ℕ)) :
    MeasurableSet S := by
  have : Countable (Fin n → Fin n → ℕ) := inferInstance
  exact DiscreteMeasurableSpace.forall_measurableSet S

private lemma emptyCellSet_eq_iff {n : ℕ} (X : Fin n → Fin n → ℕ)
    (T : Finset (Fin n × Fin n)) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ X p.1 p.2 = 0) = T ↔
      ∀ p : Fin n × Fin n, X p.1 p.2 = 0 ↔ p ∈ T := by
  simp [Finset.ext_iff]

private lemma measureReal_emptyCellSet_card_eq {m n : ℕ}
    {T₁ T₂ : Finset (Fin n × Fin n)} (hcard : T₁.card = T₂.card) :
    (multinomialMatrixMeasure m n).real
        {X | (Finset.univ.filter fun p : Fin n × Fin n ↦ X p.1 p.2 = 0) = T₁} =
      (multinomialMatrixMeasure m n).real
        {X | (Finset.univ.filter fun p : Fin n × Fin n ↦ X p.1 p.2 = 0) = T₂} := by
  classical
  by_cases hn : 0 < n
  · let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    let eSub : {p : Fin n × Fin n // p ∈ T₁} ≃ {p : Fin n × Fin n // p ∈ T₂} :=
      (T₁.equivFin).trans ((finCongr hcard).trans T₂.equivFin.symm)
    let e : (Fin n × Fin n) ≃ (Fin n × Fin n) := eSub.extendSubtype
    have he_mem : ∀ p : Fin n × Fin n, e p ∈ T₂ ↔ p ∈ T₁ := fun p ↦ by
      by_cases hp : p ∈ T₁
      · exact iff_of_true (eSub.extendSubtype_mem p hp) hp
      · exact iff_of_false (eSub.extendSubtype_not_mem p hp) hp
    have hmap :
        (multinomialMatrixMeasure m n).map (fun X i j ↦ X (e (i, j)).1 (e (i, j)).2) =
          multinomialMatrixMeasure m n := by
      rw [multinomialMatrixMeasure_of_pos m hn,
        Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
      have hcomp :
          ((fun X : Fin n → Fin n → ℕ ↦ fun i j ↦ X (e (i, j)).1 (e (i, j)).2) ∘
            Function.curry) =
          Function.curry ∘ (fun k : Fin n × Fin n → ℕ ↦ fun p ↦ k (e p)) := rfl
      rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        map_comp_equiv_uniformMultinomialMeasure]
    have hpre :
        (fun X : Fin n → Fin n → ℕ ↦ fun i j ↦ X (e (i, j)).1 (e (i, j)).2) ⁻¹'
          {X | (Finset.univ.filter fun p : Fin n × Fin n ↦ X p.1 p.2 = 0) = T₁} =
        {X | (Finset.univ.filter fun p : Fin n × Fin n ↦ X p.1 p.2 = 0) = T₂} := by
      ext X
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, emptyCellSet_eq_iff]
      refine ⟨fun h q ↦ ?_, fun h p ↦ ?_⟩
      · have hq := h (e.symm q)
        rw [e.apply_symm_apply] at hq
        exact hq.trans (by simpa [e.apply_symm_apply] using (he_mem (e.symm q)).symm)
      · simpa only [he_mem p] using h (e p)
    conv_lhs =>
      rw [← hmap, map_measureReal_apply (measurable_of_countable _) (measurableSet_matrixSet' _),
        hpre]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [Finset.eq_empty_of_isEmpty T₁, Finset.eq_empty_of_isEmpty T₂]

/-- **Exchangeability / conditional uniformity of the empty-cell matrix**: for any $0 \le s \le n^2$
and any event $E$, conditioned on having $s$ empty cells (`emptyCellCount X = s`), the empty-cell
indicator matrix `emptyCellMatrix X` has the uniform binary matrix distribution
`uniformBinaryMatrixMeasure n s`. -/
theorem multinomialMatrixMeasure_real_emptyCellMatrix_and_emptyCellCount_eq (m n s : ℕ)
    (hs : s ≤ n ^ 2) (E : Set (Fin n → Fin n → ℕ)) :
    (multinomialMatrixMeasure m n).real {X | emptyCellMatrix X ∈ E ∧ emptyCellCount X = s} =
      (multinomialMatrixMeasure m n).real {X | emptyCellCount X = s} *
        (uniformBinaryMatrixMeasure n s).real E := by
  classical
  let emptySet (X : Fin n → Fin n → ℕ) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ X p.1 p.2 = 0
  let Ωs : Finset (Finset (Fin n × Fin n)) := Finset.univ.powersetCard s
  have hΩs_ne : Ωs.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ← sq]
    exact Nat.choose_pos hs
  obtain ⟨T₀, hT₀⟩ := hΩs_ne
  let c : ℝ := (multinomialMatrixMeasure m n).real {X | emptySet X = T₀}
  have hcell (T : Finset (Fin n × Fin n)) (hT : T ∈ Ωs) :
      (multinomialMatrixMeasure m n).real {X | emptySet X = T} = c :=
    measureReal_emptyCellSet_card_eq
      ((Finset.mem_powersetCard.mp hT).2.trans (Finset.mem_powersetCard.mp hT₀).2.symm)
  have hdisj : (Ωs : Set (Finset (Fin n × Fin n))).PairwiseDisjoint
      fun T ↦ {X : Fin n → Fin n → ℕ | emptySet X = T} := by
    intro T₁ _ T₂ _ hne
    change Disjoint _ _; rw [Set.disjoint_left]; intro X hX1 hX2
    exact hne (hX1.symm.trans hX2)
  have hset_all : {X : Fin n → Fin n → ℕ | emptyCellCount X = s} =
      ⋃ T ∈ Ωs, {X | emptySet X = T} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Ωs, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, emptyCellCount_def, emptyCellMatrix_eq_binaryMatrixOfFinset,
      sum_binaryMatrixOfFinset_eq_card]
    refine ⟨fun h ↦ ⟨emptySet X, h, rfl⟩, fun ⟨T, hT, hXT⟩ ↦ ?_⟩
    have hcard : (emptySet X).card = T.card := congrArg Finset.card hXT
    exact hcard.trans hT
  let ΩsE : Finset (Finset (Fin n × Fin n)) := Ωs.filter fun T ↦ binaryMatrixOfFinset T ∈ E
  have hset_E : {X : Fin n → Fin n → ℕ | emptyCellMatrix X ∈ E ∧ emptyCellCount X = s} =
      ⋃ T ∈ ΩsE, {X | emptySet X = T} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, ΩsE, Ωs, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, emptyCellCount_def,
      emptyCellMatrix_eq_binaryMatrixOfFinset, sum_binaryMatrixOfFinset_eq_card]
    refine ⟨fun ⟨hE, hcard⟩ ↦ ⟨emptySet X, ⟨hcard, hE⟩, rfl⟩, ?_⟩
    rintro ⟨T, ⟨hcard, hE⟩, rfl⟩
    exact ⟨hE, hcard⟩
  have hμ_all : (multinomialMatrixMeasure m n).real {X | emptyCellCount X = s} =
      ((n ^ 2).choose s : ℝ) * c := by
    rw [hset_all, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_matrixSet' _),
      Finset.sum_congr rfl hcell, Finset.sum_const, nsmul_eq_mul]
    congr 1; exact_mod_cast (by simp [Ωs, sq] : Ωs.card = (n ^ 2).choose s)
  have hμ_E : (multinomialMatrixMeasure m n).real
      {X | emptyCellMatrix X ∈ E ∧ emptyCellCount X = s} = (ΩsE.card : ℝ) * c := by
    rw [hset_E,
      measureReal_biUnion_finset (hdisj.subset (Finset.filter_subset _ _))
        (fun _ _ ↦ measurableSet_matrixSet' _),
      Finset.sum_congr rfl (fun T hT ↦ hcell T (Finset.mem_of_mem_filter T hT)),
      Finset.sum_const, nsmul_eq_mul]
  rw [hμ_E, hμ_all, uniformBinaryMatrixMeasure_real_apply hs E]
  have hpos : ((n ^ 2).choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs).ne'
  dsimp only [ΩsE, Ωs]
  field_simp [hpos]

/-- **Product lower bound (`\eqref{product}`)**: for every $M \le n^2$,
$\mathbb{P}(\min_\sigma \sum_i X_{i, \sigma(i)} = 0) \ge
\mathbb{P}(S \ge M)\,\mathbb{P}(Y(n, M) \text{ has a perfect matching})$. -/
theorem multinomialMatrixMeasure_real_minAssignment_eq_zero_ge (m n M : ℕ) (_hM : M ≤ n ^ 2) :
    (multinomialMatrixMeasure m n).real {X | M ≤ emptyCellCount X} *
        (uniformBinaryMatrixMeasure n M).real {Y | HasBinaryPerfectMatching Y} ≤
      (multinomialMatrixMeasure m n).real {X | minAssignment X = 0} := by
  let μ := multinomialMatrixMeasure m n
  let E : Set (Fin n → Fin n → ℕ) := {Y | HasBinaryPerfectMatching Y}
  have hrewrite : {X : Fin n → Fin n → ℕ | minAssignment X = 0} =
      {X | emptyCellMatrix X ∈ E} := by
    ext X; exact minAssignment_eq_zero_iff_hasBinaryPerfectMatching_emptyCellMatrix X
  rw [hrewrite]
  have hdisj : ((Finset.Icc M (n ^ 2) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun s ↦ {X : Fin n → Fin n → ℕ | emptyCellMatrix X ∈ E ∧ emptyCellCount X = s} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hdisj2 : ((Finset.Icc M (n ^ 2) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun s ↦ {X : Fin n → Fin n → ℕ | emptyCellCount X = s} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hunion1 : {X : Fin n → Fin n → ℕ | emptyCellMatrix X ∈ E ∧ M ≤ emptyCellCount X} =
      ⋃ s ∈ Finset.Icc M (n ^ 2), {X | emptyCellMatrix X ∈ E ∧ emptyCellCount X = s} := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_Icc]
    exact ⟨fun ⟨hE, hle⟩ ↦ ⟨emptyCellCount X, ⟨hle, emptyCellCount_le_sq X⟩, hE, rfl⟩,
      fun ⟨_, ⟨hle, _⟩, hE, hs⟩ ↦ ⟨hE, hs ▸ hle⟩⟩
  have hunion2 : {X : Fin n → Fin n → ℕ | M ≤ emptyCellCount X} =
      ⋃ s ∈ Finset.Icc M (n ^ 2), {X | emptyCellCount X = s} := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_Icc]
    exact ⟨fun hle ↦ ⟨emptyCellCount X, ⟨hle, emptyCellCount_le_sq X⟩, rfl⟩,
      fun ⟨_, ⟨hle, _⟩, hs⟩ ↦ hs ▸ hle⟩
  calc μ.real {X | M ≤ emptyCellCount X} * (uniformBinaryMatrixMeasure n M).real E
      = ∑ s ∈ Finset.Icc M (n ^ 2),
          μ.real {X | emptyCellCount X = s} * (uniformBinaryMatrixMeasure n M).real E := by
        rw [hunion2, measureReal_biUnion_finset hdisj2 (fun _ _ ↦ measurableSet_matrixSet' _),
          Finset.sum_mul]
    _ ≤ ∑ s ∈ Finset.Icc M (n ^ 2),
          μ.real {X | emptyCellCount X = s} * (uniformBinaryMatrixMeasure n s).real E := by
        refine Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        obtain ⟨hMs, hsn⟩ := Finset.mem_Icc.mp hs
        exact uniformBinaryMatrixMeasure_hasBinaryPerfectMatching_mono hMs hsn
    _ = ∑ s ∈ Finset.Icc M (n ^ 2), μ.real {X | emptyCellMatrix X ∈ E ∧ emptyCellCount X = s} :=
        Finset.sum_congr rfl fun s hs ↦
          (multinomialMatrixMeasure_real_emptyCellMatrix_and_emptyCellCount_eq m n s
            (Finset.mem_Icc.mp hs).2 E).symm
    _ = μ.real {X | emptyCellMatrix X ∈ E ∧ M ≤ emptyCellCount X} := by
        rw [hunion1, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_matrixSet' _)]
    _ ≤ μ.real {X | emptyCellMatrix X ∈ E} := measureReal_mono fun _ h ↦ h.1

end EmptyCellCoupling

/-! ### Section 2: Moments, negative association, and Chebyshev tail of empty cells -/

section EmptyCellMoments

/-- Exact expectation $\mathbb{E}[S] = n^2 (1 - p_n)^m$ of the empty-cell count under
`multinomialMatrixMeasure m n` for $1 \le n$. -/
theorem integral_emptyCellCount_multinomialMatrixMeasure (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ X, (emptyCellCount X : ℝ) ∂multinomialMatrixMeasure m n =
      (n : ℝ) ^ 2 * (1 - (matrixCellProb n : ℝ)) ^ m := by
  have hcast : ∀ X : Fin n → Fin n → ℕ,
      (emptyCellCount X : ℝ) = ∑ p : Fin n × Fin n, (emptyCellMatrix X p.1 p.2 : ℝ) := fun X ↦ by
    simp only [emptyCellCount_def, Nat.cast_sum, ← Fintype.sum_prod_type']
  have hterm (p : Fin n × Fin n) :
      ∫ X, (emptyCellMatrix X p.1 p.2 : ℝ) ∂multinomialMatrixMeasure m n =
        (1 - (matrixCellProb n : ℝ)) ^ m := by
    have hind : (fun X : Fin n → Fin n → ℕ ↦ (emptyCellMatrix X p.1 p.2 : ℝ)) =
        ({X : Fin n → Fin n → ℕ | X p.1 p.2 = 0}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext X; simp [Set.indicator, emptyCellMatrix_apply]
    rw [hind, integral_indicator (measurableSet_matrixSet' _), integral_const, smul_eq_mul,
      mul_one, measureReal_def, Measure.restrict_apply_univ]
    have hpre : {X : Fin n → Fin n → ℕ | X p.1 p.2 = 0} = (fun X ↦ X p.1 p.2) ⁻¹' {0} := rfl
    rw [hpre, ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 0),
      map_eval_multinomialMatrixMeasure m p.1 p.2, ← measureReal_def, binomial_real_zero]
  simp_rw [hcast]
  rw [integral_finsetSum Finset.univ fun p _ ↦
    integrable_multinomialMatrixMeasure m n (fun X ↦ (emptyCellMatrix X p.1 p.2 : ℝ))]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, coe_matrixCellProb_of_one_le hn]
  push_cast; ring

/-- The empty-cell indicators $(\widetilde{Y}_{ij})_{(i, j)}$ are negatively associated under
`multinomialMatrixMeasure m n`. -/
theorem isNegAssociated_emptyCellMatrix_multinomialMatrixMeasure (m n : ℕ) :
    IsNegAssociated (fun (p : Fin n × Fin n) (X : Fin n → Fin n → ℕ) ↦
      (emptyCellMatrix X p.1 p.2 : ℝ)) (multinomialMatrixMeasure m n) := by
  have hanti : Antitone (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) := fun k₁ k₂ hle ↦ by
    dsimp only; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  refine ((isNegAssociated_multinomialMatrixMeasure m n).comp_antitone_coord
    (fun _ k ↦ if k = 0 then (1 : ℝ) else 0) (fun _ ↦ hanti)
    (fun _ ↦ Measurable.of_discrete)).congr fun p ↦ Eventually.of_forall fun X ↦ ?_
  by_cases h : X p.1 p.2 = 0 <;> simp [emptyCellMatrix_apply, h]

/-- Variance subadditivity $\mathrm{Var}(S) \le \mathbb{E}[S]$ for the empty-cell count under
`multinomialMatrixMeasure m n`. -/
theorem variance_emptyCellCount_multinomialMatrixMeasure_le (m n : ℕ) :
    Var[fun X ↦ (emptyCellCount X : ℝ); multinomialMatrixMeasure m n] ≤
      ∫ X, (emptyCellCount X : ℝ) ∂multinomialMatrixMeasure m n := by
  let μ := multinomialMatrixMeasure m n
  let Y : Fin n × Fin n → (Fin n → Fin n → ℕ) → ℝ :=
    fun p X ↦ (emptyCellMatrix X p.1 p.2 : ℝ)
  have hsum_eq : (fun X : Fin n → Fin n → ℕ ↦ (emptyCellCount X : ℝ)) =
      fun X ↦ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), Y p X := by
    ext X; simp only [Y, emptyCellCount_def, Nat.cast_sum, ← Fintype.sum_prod_type']
  have hmem2 : ∀ p : Fin n × Fin n, MemLp (Y p) 2 μ := fun p ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (Eventually.of_forall fun X ↦ by
      dsimp only [Y]; rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast emptyCellMatrix_le_one X p.1 p.2)
  rw [hsum_eq]
  have hna := isNegAssociated_emptyCellMatrix_multinomialMatrixMeasure m n
  calc Var[fun X ↦ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), Y p X; μ]
      ≤ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), Var[Y p; μ] :=
        hna.variance_finsetSum_le_sum_variance fun p _ ↦ hmem2 p
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), ∫ X, Y p X ∂μ := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [variance_eq_sub (hmem2 p)]
        have hsq : Y p ^ 2 = Y p := by
          ext X; dsimp only [Y, Pi.pow_apply]; simp only [emptyCellMatrix_apply]
          split_ifs <;> norm_num
        rw [hsq]; linarith [sq_nonneg (∫ X, Y p X ∂μ)]
    _ = ∫ X, ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), Y p X ∂μ :=
        (integral_finsetSum Finset.univ fun p _ ↦ (hmem2 p).integrable one_le_two).symm

/-- Chebyshev lower-tail bound on the empty-cell count: whenever $M < \mathbb{E}[S]$,
$\mathbb{P}(S < M) \le \mathbb{E}[S] / (\mathbb{E}[S] - M)^2$. -/
theorem multinomialMatrixMeasure_real_emptyCellCount_lt_le (m n M : ℕ)
    (hM : (M : ℝ) < ∫ X, (emptyCellCount X : ℝ) ∂multinomialMatrixMeasure m n) :
    (multinomialMatrixMeasure m n).real {X | emptyCellCount X < M} ≤
      (∫ X, (emptyCellCount X : ℝ) ∂multinomialMatrixMeasure m n) /
        ((∫ X, (emptyCellCount X : ℝ) ∂multinomialMatrixMeasure m n) - (M : ℝ)) ^ 2 := by
  let μ := multinomialMatrixMeasure m n
  let μS : ℝ := ∫ X, (emptyCellCount X : ℝ) ∂μ
  let ε : ℝ := (μS - (M : ℝ)) ^ 2
  have hε_pos : 0 < ε := sq_pos_of_pos (sub_pos.mpr hM)
  have hsub : {X : Fin n → Fin n → ℕ | emptyCellCount X < M} ⊆
      {X | ε ≤ ((emptyCellCount X : ℝ) - μS) ^ 2} := by
    intro X hX
    have hX' : (emptyCellCount X : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hX
    dsimp only [Set.mem_ofPred_eq, ε]
    calc (μS - (M : ℝ)) ^ 2 ≤ (μS - (emptyCellCount X : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr hM.le) (by linarith) 2
      _ = ((emptyCellCount X : ℝ) - μS) ^ 2 := by ring
  have hmarkov : ε * μ.real {X | ε ≤ ((emptyCellCount X : ℝ) - μS) ^ 2} ≤
      ∫ X, ((emptyCellCount X : ℝ) - μS) ^ 2 ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Eventually.of_forall fun X ↦ sq_nonneg ((emptyCellCount X : ℝ) - μS))
      (integrable_multinomialMatrixMeasure m n _) ε
  have hvar_eq : ∫ X, ((emptyCellCount X : ℝ) - μS) ^ 2 ∂μ =
      Var[fun X ↦ (emptyCellCount X : ℝ); μ] :=
    (variance_eq_integral Measurable.of_discrete.aemeasurable).symm
  rw [le_div_iff₀ hε_pos, mul_comm]
  calc ε * μ.real {X | emptyCellCount X < M}
      ≤ ε * μ.real {X | ε ≤ ((emptyCellCount X : ℝ) - μS) ^ 2} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) hε_pos.le
    _ ≤ Var[fun X ↦ (emptyCellCount X : ℝ); μ] := hvar_eq ▸ hmarkov
    _ ≤ μS := variance_emptyCellCount_multinomialMatrixMeasure_le m n

end EmptyCellMoments

/-! ### Section 3: Subcritical zero-minimum limit (Theorem 3 and Remark 4) -/

section SubcriticalMinimum

private lemma exp_neg_add_sq_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 1 / 3) :
    Real.exp (-(x + x ^ 2)) ≤ 1 - x := by
  have htaylor : 1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2 ≤ Real.exp (x + x ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x + x ^ 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hpoly : 1 ≤ (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) := by
    have hx2 : x ^ 2 ≤ 1 / 9 := by nlinarith
    have hx3' : x ^ 3 ≤ 1 / 27 := by nlinarith
    have hpos : 0 ≤ 1 - x - x ^ 2 - x ^ 3 := by linarith
    have hrem : 0 ≤ x ^ 2 * (1 - x - x ^ 2 - x ^ 3) / 2 := by positivity
    linarith [show (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) =
      1 + x ^ 2 * (1 - x - x ^ 2 - x ^ 3) / 2 by ring]
  have hprod : 1 ≤ (1 - x) * Real.exp (x + x ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left htaylor (by linarith))
  calc Real.exp (-(x + x ^ 2))
      ≤ Real.exp (-(x + x ^ 2)) * ((1 - x) * Real.exp (x + x ^ 2)) :=
        le_mul_of_one_le_right (Real.exp_pos _).le hprod
    _ = (1 - x) * (Real.exp (-(x + x ^ 2)) * Real.exp (x + x ^ 2)) := by ring
    _ = 1 - x := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma integral_emptyCellCount_ge_exp_of_le_log {m n : ℕ} (hn : 2 ≤ n)
    (hmp : (m : ℝ) * (matrixCellProb n : ℝ) ≤ Real.log (n : ℝ)) :
    (n : ℝ) ^ 2 * Real.exp (-((m : ℝ) * (matrixCellProb n : ℝ)) -
        Real.log (n : ℝ) / (n : ℝ) ^ 2) ≤
      ∫ X, (emptyCellCount X : ℝ) ∂multinomialMatrixMeasure m n := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hp0 : 0 ≤ (matrixCellProb n : ℝ) := (matrixCellProb n).2.1
  have hp_eq : (matrixCellProb n : ℝ) = ((n : ℝ) ^ 2)⁻¹ := coe_matrixCellProb_of_one_le hn1
  have hp3 : (matrixCellProb n : ℝ) ≤ 1 / 3 := by
    rw [hp_eq, one_div, inv_le_inv₀ hn_sq_pos (by norm_num : (0 : ℝ) < 3)]; nlinarith
  have hmp_sq : (m : ℝ) * (matrixCellProb n : ℝ) ^ 2 ≤ Real.log (n : ℝ) / (n : ℝ) ^ 2 := by
    calc (m : ℝ) * (matrixCellProb n : ℝ) ^ 2
        = ((m : ℝ) * (matrixCellProb n : ℝ)) * (matrixCellProb n : ℝ) := by ring
      _ ≤ Real.log (n : ℝ) * (matrixCellProb n : ℝ) := mul_le_mul_of_nonneg_right hmp hp0
      _ = Real.log (n : ℝ) / (n : ℝ) ^ 2 := by rw [hp_eq, div_eq_mul_inv]
  have hexp_mon : Real.exp (-((m : ℝ) * (matrixCellProb n : ℝ)) - Real.log (n : ℝ) / (n : ℝ) ^ 2) ≤
      Real.exp (-((matrixCellProb n : ℝ) + (matrixCellProb n : ℝ) ^ 2)) ^ m := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_; ring_nf at hmp_sq ⊢; linarith
  rw [integral_emptyCellCount_multinomialMatrixMeasure m hn1]
  refine mul_le_mul_of_nonneg_left (hexp_mon.trans ?_) hn_sq_pos.le
  exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_add_sq_le_one_sub hp0 hp3) m

private lemma tendsto_exp_neg_log_div_sq :
    Tendsto (fun n : ℕ ↦ Real.exp (-Real.log (n : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
  have hneg : Tendsto (fun n : ℕ ↦ -Real.log (n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [neg_div] using hlog.neg
  exact Real.tendsto_exp_nhds_zero_nhds_one.comp hneg

private lemma tendsto_minAssignment_eq_zero_of_lower_bound {m M : ℕ → ℕ} {L : ℕ → ℝ} {θ : ℝ}
    (hθ1 : θ < 1)
    (hM_le : ∀ᶠ n in atTop, M n ≤ n ^ 2)
    (hER : Tendsto (fun n : ℕ ↦ (M n : ℝ) / (n : ℝ) - Real.log (n : ℝ)) atTop atTop)
    (hL_top : Tendsto L atTop atTop)
    (hL_le : ∀ᶠ n in atTop,
      L n ≤ ∫ X, (emptyCellCount X : ℝ) ∂multinomialMatrixMeasure (m n) n)
    (hM_le_L : ∀ᶠ n in atTop, (M n : ℝ) ≤ θ * L n) :
    Tendsto (fun n : ℕ ↦
      (multinomialMatrixMeasure (m n) n).real {X | minAssignment X = 0}) atTop (𝓝 1) := by
  let μS : ℕ → ℝ := fun n ↦ ∫ X, (emptyCellCount X : ℝ) ∂multinomialMatrixMeasure (m n) n
  have hgap : 0 < 1 - θ := sub_pos.mpr hθ1
  have hM_lt : ∀ᶠ n : ℕ in atTop, (M n : ℝ) < μS n := by
    filter_upwards [hL_top.eventually_gt_atTop 0, hL_le, hM_le_L] with n hLpos hL hM
    nlinarith
  have hS_lt_zero : Tendsto (fun n : ℕ ↦
      (multinomialMatrixMeasure (m n) n).real {X | emptyCellCount X < M n}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (((tendsto_const_nhds (x := (1 / (1 - θ) ^ 2 : ℝ))).div_atTop hL_top))
    filter_upwards [hL_top.eventually_gt_atTop 0, hL_le, hM_le_L, hM_lt] with n hLpos hL hM hlt
    have hμS_pos : 0 < μS n := lt_of_lt_of_le hLpos hL
    have hdiff : (1 - θ) * μS n ≤ μS n - (M n : ℝ) := by nlinarith
    calc (multinomialMatrixMeasure (m n) n).real {X | emptyCellCount X < M n}
        ≤ μS n / (μS n - (M n : ℝ)) ^ 2 :=
          multinomialMatrixMeasure_real_emptyCellCount_lt_le (m n) n (M n) hlt
      _ ≤ μS n / ((1 - θ) * μS n) ^ 2 :=
          div_le_div_of_nonneg_left hμS_pos.le (by positivity)
            (pow_le_pow_left₀ (by positivity) hdiff 2)
      _ = (1 / (1 - θ) ^ 2) / μS n := by
          have h1θ : 1 - θ ≠ 0 := hgap.ne'
          field_simp [hμS_pos.ne', h1θ]
      _ ≤ (1 / (1 - θ) ^ 2) / L n :=
          div_le_div_of_nonneg_left (by positivity) hLpos hL
  have hS_ge_one : Tendsto (fun n : ℕ ↦
      (multinomialMatrixMeasure (m n) n).real {X | M n ≤ emptyCellCount X}) atTop (𝓝 1) := by
    have hcompl : ∀ n : ℕ,
        (multinomialMatrixMeasure (m n) n).real {X | M n ≤ emptyCellCount X} =
          1 - (multinomialMatrixMeasure (m n) n).real {X | emptyCellCount X < M n} := fun n ↦ by
      have hset : {X : Fin n → Fin n → ℕ | M n ≤ emptyCellCount X} =
          {X | emptyCellCount X < M n}ᶜ := by ext X; simp
      rw [hset, probReal_compl_eq_one_sub (measurableSet_matrixSet' _)]
    simp_rw [hcompl]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hS_lt_zero
  have hprod_one : Tendsto (fun n : ℕ ↦
      (multinomialMatrixMeasure (m n) n).real {X | M n ≤ emptyCellCount X} *
        (uniformBinaryMatrixMeasure n (M n)).real {Y | HasBinaryPerfectMatching Y})
      atTop (𝓝 1) := by
    simpa using
      hS_ge_one.mul (tendsto_uniformBinaryMatrixMeasure_hasBinaryPerfectMatching hM_le hER)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod_one tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hM_le] with n hn
  exact multinomialMatrixMeasure_real_minAssignment_eq_zero_ge (m n) n (M n) hn

/-- **Theorem 3** for `multinomialMatrixMeasure`: if $c < 1$ and
$\limsup_{n \to \infty} m_n p_n / \log n \le c$, then
$\lim_{n \to \infty} \mathbb{P}(\min_\sigma \sum_{i=1}^n X_{i, \sigma(i)} = 0) = 1$. -/
theorem tendsto_multinomialMatrixMeasure_minAssignment_eq_zero {m : ℕ → ℕ} {c : ℝ}
    (hc : c < 1)
    (hlim : Filter.limsup (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop ≤ c)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) :=
        by isBoundedDefault) :
    Tendsto (fun n : ℕ ↦
      (multinomialMatrixMeasure (m n) n).real {X | minAssignment X = 0}) atTop (𝓝 1) := by
  let c' : ℝ := (c + 1) / 2
  have hcc' : c < c' := by dsimp [c']; linarith
  have hc'1 : c' < 1 := by dsimp [c']; linarith
  let β : ℝ := min (3 / 2) ((3 - c') / 2)
  have hβ1 : 1 < β := lt_min (by norm_num) (by linarith)
  have hβ_lt : β < 2 - c' := (min_le_right _ _).trans_lt (by linarith)
  have hβ2 : β < 2 := (min_le_left _ _).trans_lt (by norm_num)
  let M : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ β⌋₊
  have hER_spec := tendsto_uniformBinaryMatrixMeasure_natFloor_rpow hβ1 hβ2
  have hev_c' : ∀ᶠ n : ℕ in atTop,
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ) < c' :=
    Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hcc') hbdd
  let L : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ (2 - c') * Real.exp (-Real.log (n : ℝ) / (n : ℝ) ^ 2)
  have hL_ge : ∀ᶠ n : ℕ in atTop,
      L n ≤ ∫ X, (emptyCellCount X : ℝ) ∂multinomialMatrixMeasure (m n) n := by
    filter_upwards [eventually_ge_atTop 2, hev_c'] with n hn hmp_div
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmp : (m n : ℝ) * (matrixCellProb n : ℝ) ≤ c' * Real.log (n : ℝ) :=
      ((div_lt_iff₀ hlog_pos).mp hmp_div).le
    have hbase := integral_emptyCellCount_ge_exp_of_le_log hn
      (hmp.trans (mul_le_of_le_one_left hlog_pos.le hc'1.le))
    have hexp_le : Real.exp (-c' * Real.log (n : ℝ) - Real.log (n : ℝ) / (n : ℝ) ^ 2) ≤
        Real.exp (-((m n : ℝ) * (matrixCellProb n : ℝ)) - Real.log (n : ℝ) / (n : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    calc L n = ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-c')) *
          Real.exp (-Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
          dsimp only [L]; rw [sub_eq_add_neg, Real.rpow_add hnr_pos]
      _ = (n : ℝ) ^ 2 * Real.exp (-c' * Real.log (n : ℝ) - Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
          rw [Real.rpow_two, Real.rpow_def_of_pos hnr_pos, sub_eq_add_neg, Real.exp_add]; ring_nf
      _ ≤ (n : ℝ) ^ 2 * Real.exp (-((m n : ℝ) * (matrixCellProb n : ℝ)) -
            Real.log (n : ℝ) / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ ∫ X, (emptyCellCount X : ℝ) ∂multinomialMatrixMeasure (m n) n := hbase
  have hL_top : Tendsto L atTop atTop :=
    Tendsto.atTop_mul_pos zero_lt_one
      ((tendsto_rpow_atTop (by linarith : 0 < 2 - c')).comp tendsto_natCast_atTop_atTop)
      tendsto_exp_neg_log_div_sq
  have hM_div_L : Tendsto (fun n : ℕ ↦ (M n : ℝ) / L n) atTop (𝓝 0) := by
    have hrpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (β - (2 - c'))) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(β - (2 - c')))).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [sub_eq_add_neg]
    have hquot : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (β - (2 - c')) /
        Real.exp (-Real.log (n : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      convert hrpow0.div tendsto_exp_neg_log_div_sq one_ne_zero using 1; norm_num
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by dsimp [M, L]; positivity) ?_ hquot
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hratio : (M n : ℝ) / (n : ℝ) ^ (2 - c') ≤ (n : ℝ) ^ (β - (2 - c')) :=
      (div_le_div_of_nonneg_right (Nat.floor_le (by positivity))
        (Real.rpow_nonneg hnr_pos.le _)).trans_eq (Real.rpow_sub hnr_pos _ _).symm
    change (M n : ℝ) / ((n : ℝ) ^ (2 - c') * Real.exp (-Real.log (n : ℝ) / (n : ℝ) ^ 2)) ≤ _
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hratio (Real.exp_pos _).le
  have hM_le_L : ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ (1 / 2 : ℝ) * L n := by
    filter_upwards [hL_top.eventually_gt_atTop 0,
      hM_div_L.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hLpos hdiv
    linarith [(div_lt_iff₀ hLpos).mp hdiv]
  exact tendsto_minAssignment_eq_zero_of_lower_bound (by norm_num : (1 / 2 : ℝ) < 1)
    hER_spec.1 hER_spec.2.1 hL_top hL_ge hM_le_L

/-- **Theorem 3** for general random matrices `X n` satisfying
`HasMultinomialMatrixLaw (m n) n (X n) (P n)`. -/
theorem HasMultinomialMatrixLaw.tendsto_minAssignment_eq_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → Fin n → Fin n → ℕ} {m : ℕ → ℕ}
    (hX : ∀ n, HasMultinomialMatrixLaw (m n) n (X n) (P n))
    {c : ℝ} (hc : c < 1)
    (hlim : Filter.limsup (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop ≤ c)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) :=
        by isBoundedDefault) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | minAssignment (X n ω) = 0}) atTop (𝓝 1) := by
  refine (tendsto_multinomialMatrixMeasure_minAssignment_eq_zero hc hlim hbdd).congr fun n ↦ ?_
  exact ((hX n).measureReal_preimage_eq (measurableSet_matrixSet' _)).symm

/-- **Remark 4 (boundary logarithmic regime $c = 1$)**: if $b > 1$ and eventually
$m_n p_n / \log n \le 1 - \log(b \log n) / \log n$, then
$\lim_{n \to \infty} \mathbb{P}(\min_\sigma \sum_{i=1}^n X_{i, \sigma(i)} = 0) = 1$. -/
theorem tendsto_multinomialMatrixMeasure_minAssignment_eq_zero_critical_log {m : ℕ → ℕ} {b : ℝ}
    (hb : 1 < b)
    (hmp : ∀ᶠ n : ℕ in atTop,
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ) ≤
        1 - Real.log (b * Real.log (n : ℝ)) / Real.log (n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (multinomialMatrixMeasure (m n) n).real {X | minAssignment X = 0}) atTop (𝓝 1) := by
  let b' : ℝ := (1 + b) / 2
  have hb'1 : 1 < b' := by dsimp [b']; linarith
  have hb'b : b' < b := by dsimp [b']; linarith
  let M : ℕ → ℕ := fun n ↦ ⌊b' * (n : ℝ) * Real.log (n : ℝ)⌋₊
  let L : ℕ → ℝ := fun n ↦ ((b + b') / 2) * (n : ℝ) * Real.log (n : ℝ)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [Real.rpow_one]
  have hM_le : ∀ᶠ n : ℕ in atTop, M n ≤ n ^ 2 := by
    have hscaled : Tendsto (fun n : ℕ ↦ b' * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using hlog_div_n.const_mul b'
    filter_upwards [eventually_ge_atTop 1,
      hscaled.eventually (Iic_mem_nhds zero_lt_one)] with n hn hle
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 : b' * Real.log (n : ℝ) ≤ (n : ℝ) := by
      have hdiv : (b' * Real.log (n : ℝ)) / (n : ℝ) ≤ 1 := by
        linarith [mul_div_assoc b' (Real.log (n : ℝ)) (n : ℝ)]
      exact ((div_le_iff₀ hnr_pos).mp hdiv).trans_eq (one_mul _)
    exact Nat.floor_le_of_le (by
      calc b' * (n : ℝ) * Real.log (n : ℝ) = (b' * Real.log (n : ℝ)) * (n : ℝ) := by ring
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right h1 hnr_pos.le
        _ = ((n ^ 2 : ℕ) : ℝ) := by push_cast; ring)
  have hER : Tendsto (fun n : ℕ ↦ (M n : ℝ) / (n : ℝ) - Real.log (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1 : ℝ)
      (hlog_top.const_mul_atTop (sub_pos.mpr hb'1)))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hfloor := div_le_div_of_nonneg_right
      (Nat.sub_one_lt_floor (b' * (n : ℝ) * Real.log (n : ℝ))).le hnr_pos.le
    have hsplit : (b' * (n : ℝ) * Real.log (n : ℝ) - 1) / (n : ℝ) =
        b' * Real.log (n : ℝ) - 1 / (n : ℝ) := by field_simp [hnr_pos.ne']
    have hinv_le : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n))
      hnr_pos.le
    linarith
  have hL_ge : ∀ᶠ n : ℕ in atTop,
      L n ≤ ∫ X, (emptyCellCount X : ℝ) ∂multinomialMatrixMeasure (m n) n := by
    have hb_exp : Tendsto (fun n : ℕ ↦ b * Real.exp (-Real.log (n : ℝ) / (n : ℝ) ^ 2))
        atTop (𝓝 b) := by simpa using tendsto_exp_neg_log_div_sq.const_mul b
    filter_upwards [eventually_ge_atTop 2, hmp, hlog_top.eventually_ge_atTop 1,
      hb_exp.eventually (Ici_mem_nhds (by linarith : (b + b') / 2 < b))]
      with n hn hmp_n hlog1 hbe
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmp_bound : (m n : ℝ) * (matrixCellProb n : ℝ) ≤
        Real.log (n : ℝ) - Real.log (b * Real.log (n : ℝ)) := by
      have := (div_le_iff₀ hlog_pos).mp hmp_n
      have hmul : (1 - Real.log (b * Real.log (n : ℝ)) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
          Real.log (n : ℝ) - Real.log (b * Real.log (n : ℝ)) := by field_simp [hlog_pos.ne']
      linarith
    have hbase := integral_emptyCellCount_ge_exp_of_le_log hn
      (hmp_bound.trans (sub_le_self _ (Real.log_nonneg (by nlinarith : 1 ≤ b * Real.log (n : ℝ)))))
    have hexp_le : Real.exp (-(Real.log (n : ℝ) - Real.log (b * Real.log (n : ℝ))) -
        Real.log (n : ℝ) / (n : ℝ) ^ 2) ≤
        Real.exp (-((m n : ℝ) * (matrixCellProb n : ℝ)) - Real.log (n : ℝ) / (n : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsimp : (n : ℝ) ^ 2 * Real.exp (-(Real.log (n : ℝ) - Real.log (b * Real.log (n : ℝ))) -
        Real.log (n : ℝ) / (n : ℝ) ^ 2) =
        (b * Real.exp (-Real.log (n : ℝ) / (n : ℝ) ^ 2)) * (n : ℝ) * Real.log (n : ℝ) := by
      have heq_arg : -(Real.log (n : ℝ) - Real.log (b * Real.log (n : ℝ))) -
          Real.log (n : ℝ) / (n : ℝ) ^ 2 =
          (-Real.log (n : ℝ)) + Real.log (b * Real.log (n : ℝ)) +
            (-Real.log (n : ℝ) / (n : ℝ) ^ 2) := by ring
      rw [heq_arg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hnr_pos,
        Real.exp_log (by positivity : 0 < b * Real.log (n : ℝ))]
      field_simp [hnr_pos.ne']
    have hlow : L n ≤
        (b * Real.exp (-Real.log (n : ℝ) / (n : ℝ) ^ 2)) * (n : ℝ) * Real.log (n : ℝ) := by
      calc L n = ((b + b') / 2) * ((n : ℝ) * Real.log (n : ℝ)) := by dsimp [L]; ring
        _ ≤ (b * Real.exp (-Real.log (n : ℝ) / (n : ℝ) ^ 2)) * ((n : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hbe (by positivity)
        _ = (b * Real.exp (-Real.log (n : ℝ) / (n : ℝ) ^ 2)) * (n : ℝ) * Real.log (n : ℝ) := by ring
    linarith [mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ (n : ℝ) ^ 2)]
  have hL_top : Tendsto L atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog_top).const_mul_atTop
      (by linarith : 0 < (b + b') / 2)).congr fun n ↦ by dsimp [L]; ring
  let θ : ℝ := b' / ((b + b') / 2)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hM_le_L : ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ θ * L n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hbb : (b + b') / 2 ≠ 0 := by linarith
    calc (M n : ℝ) ≤ b' * (n : ℝ) * Real.log (n : ℝ) := Nat.floor_le (by positivity)
      _ = θ * L n := by dsimp only [θ, L]; field_simp [hbb]
  exact tendsto_minAssignment_eq_zero_of_lower_bound hθ1 hM_le hER hL_top hL_ge hM_le_L

/-- **Remark 4** for general random matrices `X n` satisfying
`HasMultinomialMatrixLaw (m n) n (X n) (P n)`. -/
theorem HasMultinomialMatrixLaw.tendsto_minAssignment_eq_zero_critical_log {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → Fin n → Fin n → ℕ} {m : ℕ → ℕ}
    (hX : ∀ n, HasMultinomialMatrixLaw (m n) n (X n) (P n))
    {b : ℝ} (hb : 1 < b)
    (hmp : ∀ᶠ n : ℕ in atTop,
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ) ≤
        1 - Real.log (b * Real.log (n : ℝ)) / Real.log (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | minAssignment (X n ω) = 0}) atTop (𝓝 1) := by
  refine (tendsto_multinomialMatrixMeasure_minAssignment_eq_zero_critical_log hb hmp).congr
    fun n ↦ ?_
  exact ((hX n).measureReal_preimage_eq (measurableSet_matrixSet' _)).symm

end SubcriticalMinimum

/-! ### Section 4: Very sparse regime (Theorem 8) -/

section VerySparseRegime

/-- Number of collision-free particles $\sum_{k=1}^m \mathbf{1}_{A_k}$ in a sequence of $m$
particle throws $\omega : \mathrm{Fin}\,m \to \mathrm{Fin}\,n \times \mathrm{Fin}\,n$, where
$A_k = \{u_k \notin U_{k-1},\; v_k \notin V_{k-1}\}$. -/
def collisionFreeCount {m n : ℕ} (ω : Fin m → Fin n × Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun k : Fin m ↦
    (∀ j : Fin m, j < k → (ω j).1 ≠ (ω k).1) ∧
      (∀ j : Fin m, j < k → (ω j).2 ≠ (ω k).2)).card

/-- Definitional formula for `collisionFreeCount`. -/
theorem collisionFreeCount_def {m n : ℕ} (ω : Fin m → Fin n × Fin n) :
    collisionFreeCount ω = by
      classical
      exact (Finset.univ.filter fun k : Fin m ↦
        (∀ j : Fin m, j < k → (ω j).1 ≠ (ω k).1) ∧
          (∀ j : Fin m, j < k → (ω j).2 ≠ (ω k).2)).card := (rfl)

/-- Deterministic bound (`\eqref{bound_Ak}`): the number of collision-free particles never
exceeds the maximum assignment weight $\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}$ of the empirical
count matrix `wordPairMatrix`. -/
theorem collisionFreeCount_le_maxAssignment_wordPairMatrix {m n : ℕ}
    (ω : Fin m → Fin n × Fin n) :
    (collisionFreeCount ω : ℝ) ≤
      maxAssignment (wordPairMatrix (fun k ↦ (ω k).1) (fun k ↦ (ω k).2)) := by
  classical
  let isFree (k : Fin m) : Prop :=
    (∀ j : Fin m, j < k → (ω j).1 ≠ (ω k).1) ∧ (∀ j : Fin m, j < k → (ω j).2 ≠ (ω k).2)
  let S : Finset (Fin m) := Finset.univ.filter isFree
  have hcardS : collisionFreeCount ω = S.card := by rw [collisionFreeCount_def]
  have hinj1 : Set.InjOn (fun k : Fin m ↦ (ω k).1) (S : Set (Fin m)) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd heq ((Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2.1 k₁ hlt)
    · rfl
    · exact absurd heq.symm ((Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2.1 k₂ hgt)
  have hinj2 : Set.InjOn (fun k : Fin m ↦ (ω k).2) (S : Set (Fin m)) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd heq ((Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2.2 k₁ hlt)
    · rfl
    · exact absurd heq.symm ((Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2.2 k₂ hgt)
  let U : Finset (Fin n) := S.image (fun k ↦ (ω k).1)
  let V : Finset (Fin n) := S.image (fun k ↦ (ω k).2)
  let eU : {k : Fin m // k ∈ S} ≃ {i : Fin n // i ∈ U} :=
    Equiv.ofBijective (fun k ↦ ⟨(ω k.1).1, Finset.mem_image_of_mem _ k.2⟩)
      ⟨fun k₁ k₂ h ↦ Subtype.ext (hinj1 k₁.2 k₂.2 (Subtype.mk.inj h)),
       fun ⟨i, hi⟩ ↦ let ⟨k, hk, hki⟩ := Finset.mem_image.mp hi; ⟨⟨k, hk⟩, Subtype.ext hki⟩⟩
  let eV : {k : Fin m // k ∈ S} ≃ {j : Fin n // j ∈ V} :=
    Equiv.ofBijective (fun k ↦ ⟨(ω k.1).2, Finset.mem_image_of_mem _ k.2⟩)
      ⟨fun k₁ k₂ h ↦ Subtype.ext (hinj2 k₁.2 k₂.2 (Subtype.mk.inj h)),
       fun ⟨j, hj⟩ ↦ let ⟨k, hk, hkj⟩ := Finset.mem_image.mp hj; ⟨⟨k, hk⟩, Subtype.ext hkj⟩⟩
  let perm : Equiv.Perm (Fin n) := (eU.symm.trans eV).extendSubtype
  have hperm_match : ∀ k ∈ S, perm (ω k).1 = (ω k).2 := fun k hk ↦ by
    have hi : (ω k).1 ∈ U := Finset.mem_image_of_mem _ hk
    have hsymm : eU.symm ⟨(ω k).1, hi⟩ = ⟨k, hk⟩ := eU.symm_apply_apply ⟨k, hk⟩
    dsimp only [perm]
    rw [Equiv.extendSubtype_apply_of_mem _ _ hi, Equiv.trans_apply, hsymm]
    rfl
  let X := wordPairMatrix (fun k ↦ (ω k).1) (fun k ↦ (ω k).2)
  have hU_card : U.card = collisionFreeCount ω :=
    (Finset.card_image_of_injOn hinj1).trans hcardS.symm
  calc (collisionFreeCount ω : ℝ)
      = ∑ _i ∈ U, (1 : ℝ) := by simp [hU_card]
    _ ≤ ∑ i ∈ U, (X i (perm i) : ℝ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
        have hk_mem : k ∈ Finset.univ.filter fun r : Fin m ↦ (ω r).1 = (ω k).1 ∧
            (ω r).2 = perm (ω k).1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl, (hperm_match k hk).symm⟩
        dsimp only [X]; rw [wordPairMatrix_apply]
        exact_mod_cast Finset.card_pos.mpr ⟨k, hk_mem⟩
    _ ≤ ∑ i : Fin n, (X i (perm i) : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    _ = assignmentSum X perm := (assignmentSum_apply X perm).symm
    _ ≤ maxAssignment X := assignmentSum_le_maxAssignment X perm

private lemma uniformOn_fin_prod_coord_eq {n : ℕ} (hn : 1 ≤ n) (b : Bool) (i : Fin n) :
    (uniformOn (Set.univ : Set (Fin n × Fin n))).real
      {p : Fin n × Fin n | (if b then p.1 else p.2) = i} = 1 / (n : ℝ) := by
  let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  let F : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ (if b then p.1 else p.2) = i
  have hfin : ({p : Fin n × Fin n | (if b then p.1 else p.2) = i} : Set (Fin n × Fin n)) =
      (F : Set (Fin n × Fin n)) := by ext p; simp [F]
  rw [hfin, measureReal_def, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hcard : F.card = n := by
    cases b
    · have heq : F = (Finset.univ : Finset (Fin n)).image fun a ↦ (a, i) := by
        ext ⟨a, c⟩; simp [F, eq_comm]
      rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1,
        Finset.card_univ, Fintype.card_fin]
    · have heq : F = (Finset.univ : Finset (Fin n)).image fun c ↦ (i, c) := by
        ext ⟨a, c⟩; simp [F, eq_comm]
      rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
        Finset.card_univ, Fintype.card_fin]
  rw [hcard, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  push_cast; field_simp [hn0]

private lemma pi_uniformOn_real_coord_eq {m n : ℕ} (hn : 1 ≤ n) (b : Bool)
    {j k : Fin m} (hjk : j ≠ k) :
    (Measure.pi fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin n × Fin n))).real
      {ω : Fin m → Fin n × Fin n |
        (if b then (ω j).1 else (ω j).2) = (if b then (ω k).1 else (ω k).2)} =
      1 / (n : ℝ) := by
  let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  let P := Measure.pi fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin n × Fin n))
  let _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  let coord (p : Fin n × Fin n) : Fin n := if b then p.1 else p.2
  let box (i : Fin n) : Set (Fin m → Fin n × Fin n) :=
    Set.univ.pi fun r : Fin m ↦ if r = j ∨ r = k then {p | coord p = i} else Set.univ
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint box := by
    intro i₁ _ i₂ _ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
    exact (by simpa [box] using h1 j trivial : coord (ω j) = i₁).symm.trans
      (by simpa [box] using h2 j trivial)
  have hunion : {ω : Fin m → Fin n × Fin n | coord (ω j) = coord (ω k)} =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), box i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, box,
      Set.mem_univ_pi]
    refine ⟨fun h ↦ ⟨coord (ω j), fun r ↦ ?_⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    · split_ifs with hr
      · rcases hr with rfl | rfl <;> simp [h]
      · trivial
    · have hj : coord (ω j) = i := by simpa using hi j
      exact hj.trans (by simpa using hi k : coord (ω k) = i).symm
  have hbox (i : Fin n) : P.real (box i) = (1 / (n : ℝ)) * (1 / (n : ℝ)) := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [← measureReal_def]
    have hterm (r : Fin m) :
        (uniformOn (Set.univ : Set (Fin n × Fin n))).real
          (if r = j ∨ r = k then {p | coord p = i} else Set.univ) =
        if r = j ∨ r = k then 1 / (n : ℝ) else 1 := by
      split_ifs with hr
      · exact uniformOn_fin_prod_coord_eq hn b i
      · exact probReal_univ
    simp_rw [hterm]
    have hpair : ({j, k} : Finset (Fin m)) =
        Finset.univ.filter (fun r : Fin m ↦ r = j ∨ r = k) := by ext r; simp
    rw [← Finset.prod_filter, ← hpair, Finset.prod_pair hjk]
  change P.real {ω : Fin m → Fin n × Fin n | coord (ω j) = coord (ω k)} = 1 / (n : ℝ)
  rw [hunion, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp_rw [hbox, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0]

/-- Lower bound $m (1 - 2 m / n) \le \mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}]$ on the
expected maximum assignment weight under `multinomialMatrixMeasure m n` for $1 \le n$. -/
theorem le_integral_maxAssignment_multinomialMatrixMeasure (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (m : ℝ) * (1 - 2 * (m : ℝ) / (n : ℝ)) ≤
      ∫ X, maxAssignment X ∂multinomialMatrixMeasure m n := by
  classical
  let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  let P := Measure.pi fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin n × Fin n))
  let _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  let isFree (ω : Fin m → Fin n × Fin n) (k : Fin m) : Prop :=
    (∀ j : Fin m, j < k → (ω j).1 ≠ (ω k).1) ∧ (∀ j : Fin m, j < k → (ω j).2 ≠ (ω k).2)
  let W : (Fin m → Fin n × Fin n) → Fin n → Fin n → ℕ :=
    fun ω ↦ wordPairMatrix (fun k ↦ (ω k).1) (fun k ↦ (ω k).2)
  have hlaw : HasMultinomialMatrixLaw m n W P :=
    (hasMultinomialMatrixLaw_iff m n W P).mpr (hasLaw_wordPairMatrix_pi_uniformOn m hn)
  have hP_collision (k : Fin m) :
      1 - 2 * (m : ℝ) / (n : ℝ) ≤ P.real {ω | isFree ω k} := by
    have hcompl : P.real {ω | isFree ω k} = 1 - P.real {ω | ¬ isFree ω k} := by
      have hset : {ω : Fin m → Fin n × Fin n | isFree ω k} = {ω | ¬ isFree ω k}ᶜ := by ext ω; simp
      rw [hset, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    let sLt : Finset (Fin m) := Finset.univ.filter (· < k)
    have hsub : {ω : Fin m → Fin n × Fin n | ¬ isFree ω k} ⊆
        ⋃ j ∈ sLt, ({ω | (ω j).1 = (ω k).1} ∪ {ω | (ω j).2 = (ω k).2}) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, isFree, not_and_or, not_forall, Classical.not_not,
        Set.mem_iUnion, sLt, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union,
        exists_prop] at hω ⊢
      rcases hω with ⟨j, hjk, h1⟩ | ⟨j, hjk, h2⟩
      · exact ⟨j, hjk, Or.inl h1⟩
      · exact ⟨j, hjk, Or.inr h2⟩
    have hunion_le : P.real {ω | ¬ isFree ω k} ≤ 2 * (m : ℝ) / (n : ℝ) := by
      calc P.real {ω | ¬ isFree ω k}
          ≤ P.real (⋃ j ∈ sLt,
              ({ω | (ω j).1 = (ω k).1} ∪ {ω | (ω j).2 = (ω k).2})) :=
            measureReal_mono hsub (measure_ne_top P _)
        _ ≤ ∑ j ∈ sLt,
              P.real ({ω | (ω j).1 = (ω k).1} ∪ {ω | (ω j).2 = (ω k).2}) := by
            simp only [measureReal_def]
            rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
            exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
              (measure_biUnion_finset_le sLt _)
        _ ≤ ∑ j ∈ sLt,
              (P.real {ω | (ω j).1 = (ω k).1} + P.real {ω | (ω j).2 = (ω k).2}) :=
            Finset.sum_le_sum fun _ _ ↦ measureReal_union_le _ _
        _ = ∑ _j ∈ sLt, (1 / (n : ℝ) + 1 / (n : ℝ)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjk : j ≠ k := (Finset.mem_filter.mp hj).2.ne
            have h1 : P.real {ω | (ω j).1 = (ω k).1} = 1 / (n : ℝ) :=
              pi_uniformOn_real_coord_eq (m := m) hn true hjk
            have h2 : P.real {ω | (ω j).2 = (ω k).2} = 1 / (n : ℝ) :=
              pi_uniformOn_real_coord_eq (m := m) hn false hjk
            rw [h1, h2]
        _ = (sLt.card : ℝ) * (2 / (n : ℝ)) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (m : ℝ) * (2 / (n : ℝ)) := by
            have hcard : (sLt.card : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * (m : ℝ) / (n : ℝ) := by ring
    linarith
  have hE_coll : (m : ℝ) * (1 - 2 * (m : ℝ) / (n : ℝ)) ≤
      ∫ ω, (collisionFreeCount ω : ℝ) ∂P := by
    have hcast : ∀ ω : Fin m → Fin n × Fin n,
        (collisionFreeCount ω : ℝ) =
          ∑ k : Fin m, ({ω' : Fin m → Fin n × Fin n | isFree ω' k}).indicator
            (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      rw [collisionFreeCount_def, ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : isFree ω k <;> simp [Set.indicator, hk, isFree]
    simp_rw [hcast]
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hterm (k : Fin m) :
        ∫ ω, ({ω' : Fin m → Fin n × Fin n | isFree ω' k}).indicator
          (fun _ ↦ (1 : ℝ)) ω ∂P = P.real {ω | isFree ω k} := by
      rw [integral_indicator MeasurableSet.of_discrete, integral_const, smul_eq_mul, mul_one,
        measureReal_def, measureReal_def, Measure.restrict_apply_univ]
    simp_rw [hterm]
    calc (m : ℝ) * (1 - 2 * (m : ℝ) / (n : ℝ))
        = ∑ _k : Fin m, (1 - 2 * (m : ℝ) / (n : ℝ)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ k : Fin m, P.real {ω | isFree ω k} := Finset.sum_le_sum fun k _ ↦ hP_collision k
  calc (m : ℝ) * (1 - 2 * (m : ℝ) / (n : ℝ))
      ≤ ∫ ω, (collisionFreeCount ω : ℝ) ∂P := hE_coll
    _ ≤ ∫ ω, maxAssignment (W ω) ∂P :=
        integral_mono Integrable.of_finite Integrable.of_finite
          collisionFreeCount_le_maxAssignment_wordPairMatrix
    _ = ∫ X, maxAssignment X ∂multinomialMatrixMeasure m n := hlaw.integral_eq maxAssignment

/-- **Theorem 8** for `multinomialMatrixMeasure`: in the very sparse
regime $1 \ll m_n \ll n$,
$\lim_{n \to \infty} \mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}] / m_n = 1$. -/
theorem tendsto_integral_maxAssignment_div_multinomialMatrixMeasure_verySparse {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop)
    (hm_div_n : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) / (m n : ℝ)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ ↦ 1 - 2 * ((m n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hm_div_n.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hm_top.eventually_ge_atTop 1] with n hn hm
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hm
    rw [le_div_iff₀ hm_pos, mul_comm]
    calc (m n : ℝ) * (1 - 2 * ((m n : ℝ) / (n : ℝ)))
        = (m n : ℝ) * (1 - 2 * (m n : ℝ) / (n : ℝ)) := by ring
      _ ≤ ∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n :=
          le_integral_maxAssignment_multinomialMatrixMeasure (m n) hn
  · filter_upwards [eventually_ge_atTop 1, hm_top.eventually_ge_atTop 1] with n hn hm
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hm
    rw [div_le_one hm_pos]
    exact integral_maxAssignment_multinomialMatrixMeasure_le (m n) hn

/-- **Theorem 8** for general random matrices `X n` satisfying
`HasMultinomialMatrixLaw (m n) n (X n) (P n)`. -/
theorem HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_verySparse {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → Fin n → Fin n → ℕ} {m : ℕ → ℕ}
    (hX : ∀ n, HasMultinomialMatrixLaw (m n) n (X n) (P n))
    (hm_top : Tendsto m atTop atTop)
    (hm_div_n : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∫ ω, maxAssignment (X n ω) ∂P n) / (m n : ℝ)) atTop (𝓝 1) := by
  have hbase :=
    tendsto_integral_maxAssignment_div_multinomialMatrixMeasure_verySparse hm_top hm_div_n
  refine hbase.congr fun n ↦ ?_
  rw [(hX n).integral_eq maxAssignment]

end VerySparseRegime

/-! ### Section 5: Concrete non-vacuity witnesses -/

section Witnesses

private lemma floor_mul_matrixCellProb_div_log_le {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    (⌊(n : ℝ) ^ 2 * y⌋₊ : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ) ≤
      y / Real.log (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [coe_matrixCellProb_of_one_le (by omega), div_le_div_iff_of_pos_right hlog_pos]
  calc (⌊(n : ℝ) ^ 2 * y⌋₊ : ℝ) * ((n : ℝ) ^ 2)⁻¹
      ≤ ((n : ℝ) ^ 2 * y) * ((n : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (inv_nonneg.mpr (by positivity))
    _ = y := by field_simp [hnr_pos.ne']

/-- Concrete non-vacuity witness for Theorem 3: taking
$m_n = \lfloor \frac{1}{2} n^2 \log n \rfloor$ and $c = 1/2 < 1$ satisfies the subcritical
hypothesis and yields $\mathbb{P}(\min_\sigma \sum_i X_{i, \sigma(i)} = 0) \to 1$. -/
theorem witness_subcritical_minAssignment_eq_zero :
    (1 / 2 : ℝ) < 1 ∧
      Filter.limsup (fun n : ℕ ↦
        (⌊(1 / 2 : ℝ) * (n : ℝ) ^ 2 * Real.log (n : ℝ)⌋₊ : ℝ) *
          (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop ≤ 1 / 2 ∧
      Tendsto (fun n : ℕ ↦
        (multinomialMatrixMeasure ⌊(1 / 2 : ℝ) * (n : ℝ) ^ 2 * Real.log (n : ℝ)⌋₊ n).real
          {X | minAssignment X = 0}) atTop (𝓝 1) := by
  have hc : (1 / 2 : ℝ) < 1 := by norm_num
  have hev_le : ∀ᶠ n : ℕ in atTop,
      (⌊(1 / 2 : ℝ) * (n : ℝ) ^ 2 * Real.log (n : ℝ)⌋₊ : ℝ) *
        (matrixCellProb n : ℝ) / Real.log (n : ℝ) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hrew : (1 / 2 : ℝ) * (n : ℝ) ^ 2 * Real.log (n : ℝ) =
        (n : ℝ) ^ 2 * ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by ring
    rw [hrew]
    refine (floor_mul_matrixCellProb_div_log_le hn (by positivity)).trans_eq ?_
    field_simp [hlog_pos.ne']
  have hbdd := Filter.isBoundedUnder_of_eventually_le hev_le
  have hlim : Filter.limsup (fun n : ℕ ↦
      (⌊(1 / 2 : ℝ) * (n : ℝ) ^ 2 * Real.log (n : ℝ)⌋₊ : ℝ) *
        (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop ≤ 1 / 2 := by
    refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_)
      hev_le
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (matrixCellProb n).2.1)
      (Real.log_pos (by exact_mod_cast hn)).le
  exact ⟨hc, hlim, tendsto_multinomialMatrixMeasure_minAssignment_eq_zero hc hlim hbdd⟩

/-- Concrete non-vacuity witness for Remark 4: taking $b = 2 > 1$ and
$m_n = \lfloor n^2 (\log n - \log(2 \log n)) \rfloor$ satisfies the boundary logarithmic bound and
yields $\mathbb{P}(\min_\sigma \sum_i X_{i, \sigma(i)} = 0) \to 1$. -/
theorem witness_critical_log_minAssignment_eq_zero :
    (1 : ℝ) < 2 ∧
      (∀ᶠ n : ℕ in atTop,
        (⌊(n : ℝ) ^ 2 * (Real.log (n : ℝ) - Real.log (2 * Real.log (n : ℝ)))⌋₊ : ℝ) *
            (matrixCellProb n : ℝ) / Real.log (n : ℝ) ≤
          1 - Real.log (2 * Real.log (n : ℝ)) / Real.log (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦
        (multinomialMatrixMeasure
          ⌊(n : ℝ) ^ 2 * (Real.log (n : ℝ) - Real.log (2 * Real.log (n : ℝ)))⌋₊ n).real
          {X | minAssignment X = 0}) atTop (𝓝 1) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog_div : Tendsto (fun n : ℕ ↦ 2 * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using
      ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul 2
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      (⌊(n : ℝ) ^ 2 * (Real.log (n : ℝ) - Real.log (2 * Real.log (n : ℝ)))⌋₊ : ℝ) *
          (matrixCellProb n : ℝ) / Real.log (n : ℝ) ≤
        1 - Real.log (2 * Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop 1,
      hlog_div.eventually (Iic_mem_nhds zero_lt_one)] with n hn hlog1 hdiv1
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have h2log_le_n : 2 * Real.log (n : ℝ) ≤ (n : ℝ) := by
      have hdiv : (2 * Real.log (n : ℝ)) / (n : ℝ) ≤ 1 := by
        linarith [mul_div_assoc (2 : ℝ) (Real.log (n : ℝ)) (n : ℝ)]
      exact ((div_le_iff₀ hnr_pos).mp hdiv).trans_eq (one_mul _)
    have hdiff_nonneg : 0 ≤ Real.log (n : ℝ) - Real.log (2 * Real.log (n : ℝ)) :=
      sub_nonneg.mpr (Real.log_le_log (by linarith) h2log_le_n)
    refine (floor_mul_matrixCellProb_div_log_le hn hdiff_nonneg).trans_eq ?_
    field_simp [hlog_pos.ne']
  exact ⟨hb, hev, tendsto_multinomialMatrixMeasure_minAssignment_eq_zero_critical_log hb hev⟩

/-- Concrete non-vacuity witness for Theorem 8: taking $m_n = \lfloor \sqrt{n} \rfloor$ satisfies
$1 \ll m_n \ll n$ and yields $\mathbb{E}[\max_\sigma \sum_i X_{i, \sigma(i)}] / m_n \to 1$. -/
theorem witness_verySparse_maxAssignment :
    Tendsto (fun n : ℕ ↦ ⌊Real.sqrt (n : ℝ)⌋₊) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (⌊Real.sqrt (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        (∫ X, maxAssignment X ∂multinomialMatrixMeasure ⌊Real.sqrt (n : ℝ)⌋₊ n) /
          (⌊Real.sqrt (n : ℝ)⌋₊ : ℝ)) atTop (𝓝 1) := by
  have hm_top : Tendsto (fun n : ℕ ↦ ⌊Real.sqrt (n : ℝ)⌋₊) atTop atTop := by
    rw [tendsto_atTop]; intro B
    refine (eventually_ge_atTop ((B + 1) ^ 2)).mono fun n hn ↦ ?_
    have h1 : ((B + 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_pow]; exact_mod_cast hn
    have h2 := Nat.le_floor h1; omega
  have hm_div_n : Tendsto (fun n : ℕ ↦ (⌊Real.sqrt (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnr_pos).ne'
    calc (⌊Real.sqrt (n : ℝ)⌋₊ : ℝ) / (n : ℝ)
        ≤ Real.sqrt (n : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hnr_pos.le
      _ = Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [Real.mul_self_sqrt hnr_pos.le]
      _ = (Real.sqrt (n : ℝ))⁻¹ := by field_simp [hs]
  exact ⟨hm_top, hm_div_n,
    tendsto_integral_maxAssignment_div_multinomialMatrixMeasure_verySparse hm_top hm_div_n⟩

end Witnesses

end Papers.arxiv_2209_05028
