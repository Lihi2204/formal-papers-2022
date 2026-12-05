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

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Multinomial.Moments
public import TauCeti.Probability.Distributions.Multinomial.Sampling
public import PaperLib.Probability.Independence.NegativeAssociation
public import PaperLib.Probability.RandomAssignment.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fintype
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Multinomial Assignment Process: Core Definitions, Negative Association, and Extrema Comparison

This file develops the core probabilistic and combinatorial infrastructure for the formalization
of Mikhail Lifshits and Gilles Mordant, *Extrema of multinomial assignment process*
(`arXiv:2209.05028v1`), under standard Lean axioms.

We formalize:
1. **Uniform simplex, uniform multinomial law, and multinomial matrix law**:
   the uniform probability simplex `uniformSimplex`, uniform multinomial measure
   `uniformMultinomialMeasure`, matrix cell probability `matrixCellProb`, joint multinomial matrix
   law `multinomialMatrixMeasure` ($\mathcal{M}(m, n^2)$), and random-matrix law predicate
   `HasMultinomialMatrixLaw`, together with exact binomial cell marginals, permutation invariance,
   and assignment extrema `assignmentSum`, `maxAssignment`, and `minAssignment`.
2. **Word-transmission and minimum-coding Hamming distance**:
   the word-pair count matrix `wordPairMatrix` for pairs of words $u, v \in \{0, \dots, n - 1\}^m$,
   the Hamming-distance identity $d_H(u, v) = m - \sum_i X_{ii}$, the unknown-coding identity
   $\min_\sigma d_H(\sigma \circ u, v) = m - \max_\sigma \sum_i X_{i, \sigma(i)}$, and the exact
   multinomial matrix law of `wordPairMatrix` under independent uniform words.
3. **Negative association of multinomial laws and extrema comparison bounds**:
   negative association of `TauCeti.Probability.multinomialMeasure` for arbitrary simplex weights
   (Joag-Dev and Proschan, 1983), specialization to uniform multinomial vectors and matrices, and
   orthant and expected-extrema comparison inequalities against independent binomial copies
   (Christofides and Vaggelatou, 2004).

(Random-subset equidistribution, greedy assignment bounds, and binomial exponential-moment and
tail bounds live in `Papers/arxiv_2209_05028/BinomialAndGreedy.lean`.)

## Main declarations

* `Papers.arxiv_2209_05028.uniformSimplex`,
  `Papers.arxiv_2209_05028.uniformMultinomialMeasure`,
  `Papers.arxiv_2209_05028.matrixCellProb`,
  `Papers.arxiv_2209_05028.multinomialMatrixMeasure`,
  `Papers.arxiv_2209_05028.HasMultinomialMatrixLaw`
* `Papers.arxiv_2209_05028.assignmentSum`,
  `Papers.arxiv_2209_05028.maxAssignment`,
  `Papers.arxiv_2209_05028.minAssignment`,
  `Papers.arxiv_2209_05028.integral_assignmentSum_multinomialMatrixMeasure`
* `Papers.arxiv_2209_05028.wordPairMatrix`,
  `Papers.arxiv_2209_05028.hammingDist_eq_sub_sum_diag`,
  `Papers.arxiv_2209_05028.inf_hammingDist_perm_comp_eq_sub_maxAssignment`,
  `Papers.arxiv_2209_05028.hasLaw_wordPairMatrix_pi_uniformOn`,
  `Papers.arxiv_2209_05028.hasMultinomialMatrixLaw_wordPairMatrix`
* `Papers.arxiv_2209_05028.isNegAssociated_multinomialMeasure`,
  `Papers.arxiv_2209_05028.isNegAssociated_multinomialMatrixMeasure`,
  `Papers.arxiv_2209_05028.integral_pi_sup_le_of_isNegAssociated_binomial`,
  `Papers.arxiv_2209_05028.integral_inf_le_integral_pi_of_isNegAssociated_binomial`

## Source correspondence

* `main.tex`, Section 1.1 (, lines 74–120):
  `uniformSimplex`, `uniformMultinomialMeasure`, `matrixCellProb`, `multinomialMatrixMeasure`,
  `HasMultinomialMatrixLaw`, `assignmentSum`, `maxAssignment`, `minAssignment`,
  `integral_assignmentSum_multinomialMatrixMeasure`.
* `main.tex`, Section 1.2 (lines 123–143) and Section 2
  (lines 1030–1031): `wordPairMatrix`, `hammingDist_eq_sub_sum_diag`,
  `inf_hammingDist_perm_comp_eq_sub_maxAssignment`, `hasLaw_wordPairMatrix_pi_uniformOn`,
  `hasMultinomialMatrixLaw_wordPairMatrix`.
* `main.tex`, Section 2 (, ,
  , lines 565–652): `isNegAssociated_multinomialMeasure`,
  `isNegAssociated_multinomialMatrixMeasure`,
  `integral_pi_sup_le_of_isNegAssociated_binomial`,
  `integral_inf_le_integral_pi_of_isNegAssociated_binomial`,
  `le_integral_sup_of_isNegAssociated_binomial`,
  `integral_inf_le_of_isNegAssociated_binomial`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2209_05028

/-! ### Section 1: Uniform simplex, multinomial matrix law, and assignment extrema -/

section MultinomialMatrixAndAssignment

/-- The uniform probability vector on a nonempty finite index type `ι`, assigning equal weight
`(|ι|)⁻¹` to every cell `i : ι`. -/
def uniformSimplex (ι : Type*) [Fintype ι] [Nonempty ι] : StdSimplex NNReal ι where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (Fintype.card ι : NNReal)⁻¹
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Definitional formula for the `Finsupp` weights of `uniformSimplex`. -/
theorem uniformSimplex_def (ι : Type*) [Fintype ι] [Nonempty ι] :
    (uniformSimplex ι).weights =
      Finsupp.equivFunOnFinite.symm fun _ ↦ (Fintype.card ι : NNReal)⁻¹ := (rfl)

/-- Each cell of `uniformSimplex ι` has weight `(Fintype.card ι : NNReal)⁻¹`. -/
@[simp, grind =]
theorem uniformSimplex_weights_apply (ι : Type*) [Fintype ι] [Nonempty ι] (i : ι) :
    (uniformSimplex ι).weights i = (Fintype.card ι : NNReal)⁻¹ := (rfl)

/-- Each cell of `uniformSimplex ι` has real probability `(Fintype.card ι : ℝ)⁻¹`. -/
@[grind =]
theorem coe_multinomialCellProbability_uniformSimplex (ι : Type*) [Fintype ι] [Nonempty ι]
    (i : ι) :
    ((uniformSimplex ι).multinomialCellProbability i : ℝ) = (Fintype.card ι : ℝ)⁻¹ := by
  simp

/-- Pushing `uniformSimplex ι` forward along an equivalence `e : ι ≃ κ` gives `uniformSimplex κ`. -/
@[simp]
theorem map_equiv_uniformSimplex {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (e : ι ≃ κ) :
    let _ : Nonempty κ := Nonempty.map e ‹Nonempty ι›
    (uniformSimplex ι).map e = uniformSimplex κ := by
  let _ : Nonempty κ := Nonempty.map e ‹Nonempty ι›
  ext k
  have hk := StdSimplex.weights_map_apply_of_injective e.injective (uniformSimplex ι) (e.symm k)
  rw [e.apply_symm_apply] at hk
  rw [hk]
  simp [Fintype.card_congr e]

/-- The uniform multinomial distribution $\mathcal{M}(m, |\iota|)$ on count vectors `ι → ℕ` with
`m` trials and equal cell probabilities `(|ι|)⁻¹`. -/
def uniformMultinomialMeasure (m : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι] : Measure (ι → ℕ) :=
  TauCeti.Probability.multinomialMeasure m (uniformSimplex ι)

/-- Definitional equality for `uniformMultinomialMeasure`. -/
theorem uniformMultinomialMeasure_def (m : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι] :
    uniformMultinomialMeasure m ι =
      TauCeti.Probability.multinomialMeasure m (uniformSimplex ι) := (rfl)

/-- `uniformMultinomialMeasure m ι` is a probability measure. -/
instance isProbabilityMeasure_uniformMultinomialMeasure (m : ℕ) (ι : Type*) [Fintype ι]
    [Nonempty ι] : IsProbabilityMeasure (uniformMultinomialMeasure m ι) :=
  TauCeti.Probability.isProbabilityMeasure_multinomialMeasure m (uniformSimplex ι)

/-- Every function on `ι → ℕ` is integrable under `uniformMultinomialMeasure m ι`. -/
theorem integrable_uniformMultinomialMeasure {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddGroup E] (f : (ι → ℕ) → E) (m : ℕ) :
    Integrable f (uniformMultinomialMeasure m ι) :=
  TauCeti.Probability.integrable_multinomialMeasure f m (uniformSimplex ι)

/-- Finite-sum integration formula for `uniformMultinomialMeasure m ι`. -/
theorem integral_uniformMultinomialMeasure {ι E : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : (ι → ℕ) → E) (m : ℕ) :
    ∫ k, f k ∂uniformMultinomialMeasure m ι =
      ∑ k ∈ Finset.piAntidiag Finset.univ m,
        TauCeti.Probability.multinomialWeightReal (uniformSimplex ι).weights k • f k := by
  rw [uniformMultinomialMeasure_def, TauCeti.Probability.integral_multinomialMeasure]
  congr 1; ext k; simp [Finset.mem_piAntidiag]

/-- Singleton mass of `uniformMultinomialMeasure m ι`. -/
@[simp]
theorem uniformMultinomialMeasure_singleton {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) (k : ι → ℕ) :
    uniformMultinomialMeasure m ι {k} =
      if ∑ i, k i = m then
        TauCeti.Probability.multinomialWeight (uniformSimplex ι).weights k
      else 0 :=
  TauCeti.Probability.multinomialMeasure_singleton m (uniformSimplex ι) k

/-- Real singleton mass of `uniformMultinomialMeasure m ι`. -/
theorem uniformMultinomialMeasure_real_singleton {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) (k : ι → ℕ) :
    (uniformMultinomialMeasure m ι).real {k} =
      if ∑ i, k i = m then
        TauCeti.Probability.multinomialWeightReal (uniformSimplex ι).weights k
      else 0 := by
  rw [measureReal_def, uniformMultinomialMeasure_singleton]; split_ifs <;> simp

/-- Under `uniformMultinomialMeasure m ι`, the coordinates sum to `m` almost everywhere. -/
theorem ae_sum_eq_uniformMultinomialMeasure {ι : Type*} [Fintype ι] [Nonempty ι] (m : ℕ) :
    ∀ᵐ k ∂uniformMultinomialMeasure m ι, ∑ i, k i = m := by
  rw [ae_iff]
  have hm : MeasurableSet {k : ι → ℕ | ∑ i, k i = m} :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i) (measurableSet_singleton m)
  exact prob_compl_eq_zero_iff hm |>.mpr
    (TauCeti.Probability.multinomialMeasure_sum_eq m (uniformSimplex ι))

/-- Each coordinate of `uniformMultinomialMeasure m ι` has the binomial distribution with `m`
trials and success probability `(|ι|)⁻¹`. -/
theorem map_eval_uniformMultinomialMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) (i : ι) :
    (uniformMultinomialMeasure m ι).map (fun k ↦ k i) =
      Bin(m, (uniformSimplex ι).multinomialCellProbability i) :=
  TauCeti.Probability.map_eval_multinomialMeasure m (uniformSimplex ι) i

/-- Reindexing count vectors along a bijection `e : κ ≃ ι` maps `uniformMultinomialMeasure m ι` to
`uniformMultinomialMeasure m κ`. -/
theorem map_precomp_equiv_uniformMultinomialMeasure {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] (m : ℕ) (e : κ ≃ ι) :
    let _ : Nonempty κ := ⟨e.symm (Classical.arbitrary ι)⟩
    (uniformMultinomialMeasure m ι).map (fun k j ↦ k (e j)) = uniformMultinomialMeasure m κ := by
  classical
  let _ : Nonempty κ := ⟨e.symm (Classical.arbitrary ι)⟩
  have hfun : (fun k : ι → ℕ ↦ fun j : κ ↦ k (e j)) = FunOnFinite.map (M := ℕ) e.symm := by
    ext k j
    rw [FunOnFinite.map_apply_apply]
    have hflt : (Finset.univ.filter fun i : ι ↦ e.symm i = j) = {e j} := by
      ext i; simp [Equiv.symm_apply_eq]
    rw [hflt, Finset.sum_singleton]
  rw [hfun, uniformMultinomialMeasure_def,
    TauCeti.Probability.map_funOnFinite_map_multinomialMeasure, map_equiv_uniformSimplex]; rfl

/-- Permutation invariance of `uniformMultinomialMeasure m ι` under `e : ι ≃ ι`. -/
@[simp]
theorem map_comp_equiv_uniformMultinomialMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) (e : ι ≃ ι) :
    (uniformMultinomialMeasure m ι).map (fun k i ↦ k (e i)) = uniformMultinomialMeasure m ι :=
  map_precomp_equiv_uniformMultinomialMeasure m e

/-- Cell probability $p_n = n^{-2} \in [0, 1]$ of an $n \times n$ uniform multinomial matrix
($0$ when $n = 0$). -/
def matrixCellProb (n : ℕ) : unitInterval :=
  if hn : n = 0 then 0
  else ⟨((n : ℝ) ^ 2)⁻¹, by positivity, inv_le_one_of_one_le₀ (by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    nlinarith)⟩

/-- Definitional formula for `matrixCellProb`. -/
theorem matrixCellProb_def (n : ℕ) :
    (matrixCellProb n : ℝ) = if n = 0 then 0 else ((n : ℝ) ^ 2)⁻¹ := by
  unfold matrixCellProb; split_ifs <;> rfl

/-- Real value of `matrixCellProb n` as `if n = 0 then 0 else ((n : ℝ) ^ 2)⁻¹`. -/
@[grind =]
theorem coe_matrixCellProb (n : ℕ) :
    (matrixCellProb n : ℝ) = if n = 0 then 0 else ((n : ℝ) ^ 2)⁻¹ :=
  matrixCellProb_def n

/-- At `n = 0`, `matrixCellProb 0 = 0`. -/
@[simp]
theorem matrixCellProb_zero : matrixCellProb 0 = 0 := by unfold matrixCellProb; simp

/-- For `1 ≤ n`, `(matrixCellProb n : ℝ) = ((n : ℝ) ^ 2)⁻¹`. -/
@[simp]
theorem coe_matrixCellProb_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (matrixCellProb n : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
  rw [coe_matrixCellProb, ite_eq_right_iff]; omega

/-- Positivity of `matrixCellProb n` for `1 ≤ n`. -/
theorem matrixCellProb_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (matrixCellProb n : ℝ) := by
  rw [coe_matrixCellProb_of_one_le hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- Identification of `(uniformSimplex (Fin n × Fin n)).multinomialCellProbability p` with
`matrixCellProb n`. -/
theorem multinomialCellProbability_fin_prod_eq_matrixCellProb {n : ℕ} [NeZero n]
    (p : Fin n × Fin n) :
    let _ : Nonempty (Fin n × Fin n) := ⟨(0, 0)⟩
    (uniformSimplex (Fin n × Fin n)).multinomialCellProbability p = matrixCellProb n := by
  let _ : Nonempty (Fin n × Fin n) := ⟨(0, 0)⟩
  ext
  rw [coe_multinomialCellProbability_uniformSimplex,
    coe_matrixCellProb_of_one_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
  simp [sq]

/-- Joint multinomial distribution $\mathcal{M}(m, n^2)$ on $n \times n$ natural-valued matrices
`Fin n → Fin n → ℕ` ($n > 0$), and the Dirac mass at `0` when `n = 0`. -/
def multinomialMatrixMeasure (m n : ℕ) : Measure (Fin n → Fin n → ℕ) :=
  if hn : 0 < n then
    let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    (uniformMultinomialMeasure m (Fin n × Fin n)).map Function.curry
  else
    Measure.dirac 0

/-- Definitional formula for `multinomialMatrixMeasure`. -/
theorem multinomialMatrixMeasure_def (m n : ℕ) :
    multinomialMatrixMeasure m n =
      if hn : 0 < n then
        let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
        (uniformMultinomialMeasure m (Fin n × Fin n)).map Function.curry
      else
        Measure.dirac 0 := (rfl)

/-- At `n = 0`, `multinomialMatrixMeasure m 0 = Measure.dirac 0`. -/
@[simp]
theorem multinomialMatrixMeasure_zero_right (m : ℕ) :
    multinomialMatrixMeasure m 0 = Measure.dirac 0 := by rw [multinomialMatrixMeasure_def]; simp

/-- For `0 < n`, `multinomialMatrixMeasure m n` is the pushforward of
`uniformMultinomialMeasure m (Fin n × Fin n)` under `Function.curry`. -/
theorem multinomialMatrixMeasure_of_pos (m : ℕ) {n : ℕ} (hn : 0 < n) :
    let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    multinomialMatrixMeasure m n =
      (uniformMultinomialMeasure m (Fin n × Fin n)).map Function.curry := by
  intro _; rw [multinomialMatrixMeasure_def]; simp [hn]

private lemma measurable_curry_nat {α β : Type*} :
    Measurable (Function.curry : (α × β → ℕ) → (α → β → ℕ)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)

private lemma measurable_uncurry_nat {α β : Type*} :
    Measurable (Function.uncurry : (α → β → ℕ) → (α × β → ℕ)) :=
  measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

/-- `multinomialMatrixMeasure m n` is a probability measure for all `m, n : ℕ`. -/
instance isProbabilityMeasure_multinomialMatrixMeasure (m n : ℕ) :
    IsProbabilityMeasure (multinomialMatrixMeasure m n) := by
  rw [multinomialMatrixMeasure_def]; split_ifs with hn
  · let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    exact (Measure.isProbabilityMeasure_map_iff measurable_curry_nat.aemeasurable).mpr inferInstance
  · infer_instance

/-- Every function on `Fin n → Fin n → ℕ` is integrable under `multinomialMatrixMeasure m n`. -/
theorem integrable_multinomialMatrixMeasure {E : Type*} [SeminormedAddGroup E]
    (m n : ℕ) (f : (Fin n → Fin n → ℕ) → E) :
    Integrable f (multinomialMatrixMeasure m n) := by
  rw [multinomialMatrixMeasure_def]; split_ifs with hn
  · let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    let _ : TopologicalSpace (Fin n → Fin n → ℕ) := ⊥
    have : DiscreteTopology (Fin n → Fin n → ℕ) := ⟨rfl⟩
    exact (integrable_map_measure StronglyMeasurable.of_discrete.aestronglyMeasurable
      measurable_curry_nat.aemeasurable).mpr
      (integrable_uniformMultinomialMeasure (f ∘ Function.curry) m)
  · exact integrable_dirac (by simp)

/-- Pushing `multinomialMatrixMeasure m n` forward along `Function.uncurry` for `0 < n` recovers
`uniformMultinomialMeasure m (Fin n × Fin n)`. -/
theorem map_uncurry_multinomialMatrixMeasure (m : ℕ) {n : ℕ} (hn : 0 < n) :
    let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    (multinomialMatrixMeasure m n).map Function.uncurry =
      uniformMultinomialMeasure m (Fin n × Fin n) := by
  let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  rw [multinomialMatrixMeasure_of_pos m hn,
    Measure.map_map measurable_uncurry_nat measurable_curry_nat]; exact Measure.map_id

/-- Each entry `(i, j)` of `multinomialMatrixMeasure m n` follows the binomial distribution
`Bin(m, matrixCellProb n)`. -/
@[simp]
theorem map_eval_multinomialMatrixMeasure (m : ℕ) {n : ℕ} (i j : Fin n) :
    (multinomialMatrixMeasure m n).map (fun X ↦ X i j) = Bin(m, matrixCellProb n) := by
  have hn : 0 < n := i.pos
  have : NeZero n := ⟨hn.ne'⟩
  let _ : Nonempty (Fin n × Fin n) := ⟨(i, j)⟩
  have hm_ev : Measurable (fun X : Fin n → Fin n → ℕ ↦ X i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  rw [multinomialMatrixMeasure_of_pos m hn, Measure.map_map hm_ev measurable_curry_nat]
  change (uniformMultinomialMeasure m (Fin n × Fin n)).map (fun k ↦ k (i, j)) = _
  rw [map_eval_uniformMultinomialMeasure, multinomialCellProbability_fin_prod_eq_matrixCellProb]

/-- `HasLaw` form of the binomial marginal of an entry under `multinomialMatrixMeasure m n`. -/
theorem hasLaw_eval_multinomialMatrixMeasure (m : ℕ) {n : ℕ} (i j : Fin n) :
    HasLaw (fun X : Fin n → Fin n → ℕ ↦ X i j) Bin(m, matrixCellProb n)
      (multinomialMatrixMeasure m n) :=
  ⟨((measurable_pi_apply j).comp (measurable_pi_apply i)).aemeasurable,
    map_eval_multinomialMatrixMeasure m i j⟩

/-- Almost-everywhere total entry sum `∑ i, ∑ j, X i j = m` under `multinomialMatrixMeasure m n`
for `1 ≤ n`. -/
theorem ae_sum_eq_multinomialMatrixMeasure (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ X ∂multinomialMatrixMeasure m n, ∑ i : Fin n, ∑ j : Fin n, X i j = m := by
  let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  rw [multinomialMatrixMeasure_of_pos m hn]
  have hm : MeasurableSet {X : Fin n → Fin n → ℕ | ∑ i, ∑ j, X i j = m} :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_pi_apply j).comp (measurable_pi_apply i)) (measurableSet_singleton m)
  rw [ae_map_iff measurable_curry_nat.aemeasurable hm]
  filter_upwards [ae_sum_eq_uniformMultinomialMeasure (ι := Fin n × Fin n) m] with k hk
  simpa [Fintype.sum_prod_type] using hk

/-- Row and column permutation invariance of `multinomialMatrixMeasure m n`. -/
theorem map_perm_multinomialMatrixMeasure (m n : ℕ) (e₁ e₂ : Equiv.Perm (Fin n)) :
    (multinomialMatrixMeasure m n).map (fun X i j ↦ X (e₁ i) (e₂ j)) =
      multinomialMatrixMeasure m n := by
  by_cases hn : 0 < n
  · let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    rw [multinomialMatrixMeasure_of_pos m hn]
    have hm : Measurable (fun X : Fin n → Fin n → ℕ ↦ fun i j ↦ X (e₁ i) (e₂ j)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply (e₂ j)).comp (measurable_pi_apply (e₁ i))
    rw [Measure.map_map hm measurable_curry_nat]
    have hcomp : ((fun X : Fin n → Fin n → ℕ ↦ fun i j ↦ X (e₁ i) (e₂ j)) ∘ Function.curry) =
        Function.curry ∘ (fun k : Fin n × Fin n → ℕ ↦ fun p ↦ k (e₁.prodCongr e₂ p)) := rfl
    rw [hcomp, ← Measure.map_map measurable_curry_nat
      (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply _),
      map_comp_equiv_uniformMultinomialMeasure]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [multinomialMatrixMeasure_zero_right, Measure.map_dirac' (measurable_of_countable _)]
    congr 1

/-- Specification that a random $n \times n$ natural-valued matrix $X : \Omega \to \mathrm{Fin}\,n
\to \mathrm{Fin}\,n \to \mathbb{N}$ on $(\Omega, P)$ has the joint multinomial distribution
$\mathcal{M}(m, n^2)$. -/
def HasMultinomialMatrixLaw (m n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → Fin n → Fin n → ℕ) (P : Measure Ω) : Prop :=
  HasLaw X (multinomialMatrixMeasure m n) P

/-- Definitional equality for `HasMultinomialMatrixLaw`. -/
theorem hasMultinomialMatrixLaw_def (m n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → Fin n → Fin n → ℕ) (P : Measure Ω) :
    HasMultinomialMatrixLaw m n X P = HasLaw X (multinomialMatrixMeasure m n) P := (rfl)

/-- Unfolding equivalence for `HasMultinomialMatrixLaw`. -/
@[simp, grind =]
theorem hasMultinomialMatrixLaw_iff (m n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → Fin n → Fin n → ℕ) (P : Measure Ω) :
    HasMultinomialMatrixLaw m n X P ↔ HasLaw X (multinomialMatrixMeasure m n) P :=
  (hasMultinomialMatrixLaw_def m n X P).to_iff

/-- Canonical realization of `HasMultinomialMatrixLaw m n` by the identity map on
`multinomialMatrixMeasure m n`. -/
theorem hasMultinomialMatrixLaw_id (m n : ℕ) :
    HasMultinomialMatrixLaw m n id (multinomialMatrixMeasure m n) :=
  (hasMultinomialMatrixLaw_iff m n id (multinomialMatrixMeasure m n)).mpr HasLaw.id

/-- Under `HasMultinomialMatrixLaw m n X P`, expectations of functions of `X` agree with integrals
against `multinomialMatrixMeasure m n`. -/
theorem HasMultinomialMatrixLaw.integral_eq {m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Ω → Fin n → Fin n → ℕ} {P : Measure Ω}
    (hX : HasMultinomialMatrixLaw m n X P) (f : (Fin n → Fin n → ℕ) → E) :
    ∫ ω, f (X ω) ∂P = ∫ M, f M ∂multinomialMatrixMeasure m n := by
  have hlaw : HasLaw X (multinomialMatrixMeasure m n) P :=
    (hasMultinomialMatrixLaw_iff m n X P).mp hX
  have hf : AEStronglyMeasurable f (P.map X) := by
    rw [hlaw.map_eq]
    exact (integrable_multinomialMatrixMeasure m n f).aestronglyMeasurable
  rw [← hlaw.map_eq, integral_map hlaw.aemeasurable hf]

/-- Under `HasMultinomialMatrixLaw m n X P`, probabilities of measurable matrix events agree with
`multinomialMatrixMeasure m n`. -/
theorem HasMultinomialMatrixLaw.measureReal_preimage_eq {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → Fin n → Fin n → ℕ} {P : Measure Ω}
    (hX : HasMultinomialMatrixLaw m n X P) {S : Set (Fin n → Fin n → ℕ)} (hS : MeasurableSet S) :
    P.real (X ⁻¹' S) = (multinomialMatrixMeasure m n).real S := by
  have hlaw : HasLaw X (multinomialMatrixMeasure m n) P :=
    (hasMultinomialMatrixLaw_iff m n X P).mp hX
  rw [measureReal_def, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS,
    hlaw.map_eq]

/-- Under `HasMultinomialMatrixLaw m n X P`, each entry `X · i j` has law
`Bin(m, matrixCellProb n)`. -/
theorem HasMultinomialMatrixLaw.hasLaw_entry {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → Fin n → Fin n → ℕ} {P : Measure Ω}
    (hX : HasMultinomialMatrixLaw m n X P) (i j : Fin n) :
    HasLaw (fun ω ↦ X ω i j) Bin(m, matrixCellProb n) P :=
  (hasLaw_eval_multinomialMatrixMeasure m i j).comp ((hasMultinomialMatrixLaw_iff m n X P).mp hX)

/-- Assignment sum $S(\sigma) = \sum_{i \in \mathrm{Fin}\,n} X_{i, \sigma(i)}$ (cast to
$\mathbb{R}$) for a permutation $\sigma \in \mathfrak{S}_n$. -/
def assignmentSum {n : ℕ} (X : Fin n → Fin n → ℕ) (perm : Equiv.Perm (Fin n)) : ℝ :=
  matchingCost (fun i j ↦ (X i j : ℝ)) perm

/-- Definitional formula for `assignmentSum`. -/
theorem assignmentSum_def {n : ℕ} (X : Fin n → Fin n → ℕ) :
    assignmentSum X = matchingCost (fun i j ↦ (X i j : ℝ)) := (rfl)

/-- Evaluation formula for `assignmentSum X perm`. -/
@[simp, grind =]
theorem assignmentSum_apply {n : ℕ} (X : Fin n → Fin n → ℕ) (perm : Equiv.Perm (Fin n)) :
    assignmentSum X perm = ∑ i : Fin n, (X i (perm i) : ℝ) := by
  rw [assignmentSum_def, matchingCost_apply]

/-- Assignment sum of the identity permutation equals the diagonal trace. -/
theorem assignmentSum_refl {n : ℕ} (X : Fin n → Fin n → ℕ) :
    assignmentSum X (Equiv.refl (Fin n)) = ∑ i : Fin n, (X i i : ℝ) := by simp

/-- Nonnegativity of `assignmentSum X perm`. -/
theorem assignmentSum_nonneg {n : ℕ} (X : Fin n → Fin n → ℕ) (perm : Equiv.Perm (Fin n)) :
    0 ≤ assignmentSum X perm := by
  rw [assignmentSum_apply]; exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Maximum assignment value $\max_{\sigma \in \mathfrak{S}_n} \sum_{i=1}^n X_{i, \sigma(i)}$. -/
def maxAssignment {n : ℕ} (X : Fin n → Fin n → ℕ) : ℝ :=
  sSup (Set.range (assignmentSum X))

/-- Definitional formula for `maxAssignment`. -/
theorem maxAssignment_def {n : ℕ} :
    maxAssignment (n := n) = fun X ↦ sSup (Set.range (assignmentSum X)) := (rfl)

/-- Evaluation formula for `maxAssignment X` as `sSup (Set.range (assignmentSum X))`. -/
@[simp, grind =]
theorem maxAssignment_apply {n : ℕ} (X : Fin n → Fin n → ℕ) :
    maxAssignment X = sSup (Set.range (assignmentSum X)) := (rfl)

/-- Representation of `maxAssignment X` as a finite supremum `Finset.sup'`. -/
theorem maxAssignment_eq_sup' {n : ℕ} (X : Fin n → Fin n → ℕ) :
    maxAssignment X = Finset.univ.sup' Finset.univ_nonempty (assignmentSum X) := by
  rw [maxAssignment_apply, Finset.sup'_eq_csSup_image, Finset.coe_univ, Set.image_univ]

/-- Every permutation's assignment sum is at most `maxAssignment X`. -/
theorem assignmentSum_le_maxAssignment {n : ℕ} (X : Fin n → Fin n → ℕ)
    (perm : Equiv.Perm (Fin n)) :
    assignmentSum X perm ≤ maxAssignment X := by
  rw [maxAssignment_eq_sup']; exact Finset.le_sup' (assignmentSum X) (Finset.mem_univ perm)

/-- Universal upper-bound characterization of `maxAssignment X`. -/
theorem maxAssignment_le_iff {n : ℕ} {X : Fin n → Fin n → ℕ} {c : ℝ} :
    maxAssignment X ≤ c ↔ ∀ perm : Equiv.Perm (Fin n), assignmentSum X perm ≤ c := by
  rw [maxAssignment_eq_sup', Finset.sup'_le_iff]; simp

/-- Existence of an optimal permutation attaining `maxAssignment X`. -/
theorem exists_assignmentSum_eq_maxAssignment {n : ℕ} (X : Fin n → Fin n → ℕ) :
    ∃ perm : Equiv.Perm (Fin n), assignmentSum X perm = maxAssignment X := by
  obtain ⟨perm, _, hperm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (assignmentSum X)
  exact ⟨perm, by rw [maxAssignment_eq_sup', hperm]⟩

/-- Nonnegativity of `maxAssignment X`. -/
theorem maxAssignment_nonneg {n : ℕ} (X : Fin n → Fin n → ℕ) :
    0 ≤ maxAssignment X :=
  (assignmentSum_nonneg X (Equiv.refl (Fin n))).trans
    (assignmentSum_le_maxAssignment X (Equiv.refl (Fin n)))

/-- `maxAssignment X` is at most the sum of all matrix entries. -/
theorem maxAssignment_le_sum_all {n : ℕ} (X : Fin n → Fin n → ℕ) :
    maxAssignment X ≤ ∑ i : Fin n, ∑ j : Fin n, (X i j : ℝ) := by
  rw [maxAssignment_le_iff]; intro perm; rw [assignmentSum_apply]
  exact Finset.sum_le_sum fun i _ ↦
    Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (X i j)) (Finset.mem_univ (perm i))

/-- Measurability of `maxAssignment`. -/
theorem measurable_maxAssignment {n : ℕ} : Measurable (maxAssignment (n := n)) :=
  measurable_of_countable _

/-- Minimum assignment value $\min_{\sigma \in \mathfrak{S}_n} \sum_{i=1}^n X_{i, \sigma(i)}$. -/
def minAssignment {n : ℕ} (X : Fin n → Fin n → ℕ) : ℝ :=
  minAssignmentCost (fun i j ↦ (X i j : ℝ))

/-- Definitional formula for `minAssignment`. -/
theorem minAssignment_def {n : ℕ} :
    minAssignment (n := n) = fun X ↦ minAssignmentCost (fun i j ↦ (X i j : ℝ)) := (rfl)

/-- Evaluation formula for `minAssignment X` in terms of `minAssignmentCost`. -/
@[simp, grind =]
theorem minAssignment_apply {n : ℕ} (X : Fin n → Fin n → ℕ) :
    minAssignment X = minAssignmentCost (fun i j ↦ (X i j : ℝ)) := (rfl)

/-- Representation of `minAssignment X` as `sInf (Set.range (assignmentSum X))`. -/
theorem minAssignment_eq_sInf {n : ℕ} (X : Fin n → Fin n → ℕ) :
    minAssignment X = sInf (Set.range (assignmentSum X)) := by
  rw [minAssignment_apply, minAssignmentCost_apply, assignmentSum_def]

/-- Representation of `minAssignment X` as a finite infimum `Finset.inf'`. -/
theorem minAssignment_eq_inf' {n : ℕ} (X : Fin n → Fin n → ℕ) :
    minAssignment X = Finset.univ.inf' Finset.univ_nonempty (assignmentSum X) := by
  rw [minAssignment_apply, minAssignmentCost_eq_inf', assignmentSum_def]

/-- `minAssignment X` is at most every permutation's assignment sum. -/
theorem minAssignment_le_assignmentSum {n : ℕ} (X : Fin n → Fin n → ℕ)
    (perm : Equiv.Perm (Fin n)) :
    minAssignment X ≤ assignmentSum X perm := by
  rw [minAssignment_apply, assignmentSum_def]; exact minAssignmentCost_le_matchingCost _ perm

/-- Universal lower-bound characterization of `minAssignment X`. -/
theorem le_minAssignment_iff {n : ℕ} {X : Fin n → Fin n → ℕ} {c : ℝ} :
    c ≤ minAssignment X ↔ ∀ perm : Equiv.Perm (Fin n), c ≤ assignmentSum X perm := by
  rw [minAssignment_apply, assignmentSum_def, le_minAssignmentCost_iff]

/-- Existence of an optimal permutation attaining `minAssignment X`. -/
theorem exists_assignmentSum_eq_minAssignment {n : ℕ} (X : Fin n → Fin n → ℕ) :
    ∃ perm : Equiv.Perm (Fin n), assignmentSum X perm = minAssignment X := by
  rw [minAssignment_apply, assignmentSum_def]; exact exists_matchingCost_eq_minAssignmentCost _

/-- Nonnegativity of `minAssignment X`. -/
theorem minAssignment_nonneg {n : ℕ} (X : Fin n → Fin n → ℕ) : 0 ≤ minAssignment X := by
  rw [minAssignment_apply]; exact minAssignmentCost_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `minAssignment X` never exceeds `maxAssignment X`. -/
theorem minAssignment_le_maxAssignment {n : ℕ} (X : Fin n → Fin n → ℕ) :
    minAssignment X ≤ maxAssignment X :=
  (minAssignment_le_assignmentSum X (Equiv.refl (Fin n))).trans
    (assignmentSum_le_maxAssignment X (Equiv.refl (Fin n)))

/-- Measurability of `minAssignment`. -/
theorem measurable_minAssignment {n : ℕ} : Measurable (minAssignment (n := n)) :=
  measurable_of_countable _

/-- Rowwise upper bound: `maxAssignment X` is bounded above by the sum of row maxima. -/
theorem maxAssignment_le_sum_rowMax {n : ℕ} (h : (Finset.univ : Finset (Fin n)).Nonempty)
    (X : Fin n → Fin n → ℕ) :
    maxAssignment X ≤ ∑ i : Fin n, Finset.univ.sup' h (fun j ↦ (X i j : ℝ)) := by
  rw [maxAssignment_le_iff]; intro perm; rw [assignmentSum_apply]
  exact Finset.sum_le_sum fun i _ ↦ Finset.le_sup' (fun j ↦ (X i j : ℝ)) (Finset.mem_univ (perm i))

/-- Rowwise lower bound: `minAssignment X` is bounded below by the sum of row minima. -/
theorem sum_rowMin_le_minAssignment {n : ℕ} (h : (Finset.univ : Finset (Fin n)).Nonempty)
    (X : Fin n → Fin n → ℕ) :
    ∑ i : Fin n, Finset.univ.inf' h (fun j ↦ (X i j : ℝ)) ≤ minAssignment X := by
  rw [le_minAssignment_iff]; intro perm; rw [assignmentSum_apply]
  exact Finset.sum_le_sum fun i _ ↦ Finset.inf'_le (fun j ↦ (X i j : ℝ)) (Finset.mem_univ (perm i))

/-- Exact expectation `(m : ℝ) / n` of a fixed permutation's assignment sum under
`multinomialMatrixMeasure m n` for `1 ≤ n`. -/
theorem integral_assignmentSum_multinomialMatrixMeasure (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (perm : Equiv.Perm (Fin n)) :
    ∫ X, assignmentSum X perm ∂multinomialMatrixMeasure m n = (m : ℝ) / n := by
  simp_rw [assignmentSum_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_multinomialMatrixMeasure m n (fun X ↦ (X i (perm i) : ℝ))]
  have hterm (i : Fin n) :
      ∫ X, (X i (perm i) : ℝ) ∂multinomialMatrixMeasure m n = (m : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
    have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, m, matrixCellProb n) Bin(m, matrixCellProb n) :=
      ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    rw [integral_of_hasLaw_binomial (hcast.fun_comp (hasLaw_eval_multinomialMatrixMeasure m i _)),
      coe_matrixCellProb_of_one_le hn, mul_comm]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0]

/-- Lower bound `(m : ℝ) / n ≤ ∫ X, maxAssignment X ∂multinomialMatrixMeasure m n` for `1 ≤ n`. -/
theorem div_le_integral_maxAssignment_multinomialMatrixMeasure (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (m : ℝ) / n ≤ ∫ X, maxAssignment X ∂multinomialMatrixMeasure m n := by
  rw [← integral_assignmentSum_multinomialMatrixMeasure m hn (Equiv.refl (Fin n))]
  exact integral_mono (integrable_multinomialMatrixMeasure m n _)
    (integrable_multinomialMatrixMeasure m n _)
    fun X ↦ assignmentSum_le_maxAssignment X (Equiv.refl (Fin n))

/-- Upper bound `∫ X, minAssignment X ∂multinomialMatrixMeasure m n ≤ (m : ℝ) / n` for `1 ≤ n`. -/
theorem integral_minAssignment_multinomialMatrixMeasure_le_div (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ X, minAssignment X ∂multinomialMatrixMeasure m n ≤ (m : ℝ) / n := by
  rw [← integral_assignmentSum_multinomialMatrixMeasure m hn (Equiv.refl (Fin n))]
  exact integral_mono (integrable_multinomialMatrixMeasure m n _)
    (integrable_multinomialMatrixMeasure m n _)
    fun X ↦ minAssignment_le_assignmentSum X (Equiv.refl (Fin n))

/-- Upper bound `∫ X, maxAssignment X ∂multinomialMatrixMeasure m n ≤ m` for `1 ≤ n`. -/
theorem integral_maxAssignment_multinomialMatrixMeasure_le (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ X, maxAssignment X ∂multinomialMatrixMeasure m n ≤ m := by
  have hae : ∀ᵐ X ∂multinomialMatrixMeasure m n, maxAssignment X ≤ m := by
    filter_upwards [ae_sum_eq_multinomialMatrixMeasure m hn] with X hX
    calc maxAssignment X ≤ ∑ i, ∑ j, (X i j : ℝ) := maxAssignment_le_sum_all X
      _ = ((∑ i, ∑ j, X i j : ℕ) : ℝ) := by push_cast; rfl
      _ = m := by rw [hX]
  calc ∫ X, maxAssignment X ∂multinomialMatrixMeasure m n
      ≤ ∫ _, (m : ℝ) ∂multinomialMatrixMeasure m n :=
        integral_mono_ae (integrable_multinomialMatrixMeasure m n _) (integrable_const _) hae
    _ = m := by simp

end MultinomialMatrixAndAssignment

/-! ### Section 2: Word-transmission count matrix and minimum-coding Hamming distance -/

section WordTransmission

/-- Word-pair empirical count matrix $X_{ij} = \sum_{k=1}^m \mathbf{1}_{\{u_k = i,\, v_k = j\}}$
associated with two words $u, v : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$. -/
def wordPairMatrix {m n : ℕ} (u v : Fin m → Fin n) : Fin n → Fin n → ℕ :=
  fun i j ↦ (Finset.univ.filter fun k : Fin m ↦ u k = i ∧ v k = j).card

/-- Definitional formula for `wordPairMatrix`. -/
theorem wordPairMatrix_def {m n : ℕ} (u v : Fin m → Fin n) :
    wordPairMatrix u v = fun i j ↦ (Finset.univ.filter fun k : Fin m ↦ u k = i ∧ v k = j).card :=
  (rfl)

/-- Entrywise evaluation of `wordPairMatrix u v i j`. -/
@[simp, grind =]
theorem wordPairMatrix_apply {m n : ℕ} (u v : Fin m → Fin n) (i j : Fin n) :
    wordPairMatrix u v i j = (Finset.univ.filter fun k : Fin m ↦ u k = i ∧ v k = j).card := (rfl)

/-- Total count identity $\sum_{i, j} X_{ij} = m$ for `wordPairMatrix u v`. -/
theorem sum_wordPairMatrix_eq {m n : ℕ} (u v : Fin m → Fin n) :
    ∑ i : Fin n, ∑ j : Fin n, wordPairMatrix u v i j = m := by
  simp_rw [wordPairMatrix_apply]; rw [← Fintype.sum_prod_type']
  have hpart : (∑ p : Fin n × Fin n, (Finset.univ.filter fun k : Fin m ↦
      (u k, v k) = p).card) = (Finset.univ : Finset (Fin m)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := fun k : Fin m ↦ (u k, v k)) (s := Finset.univ) (t := Finset.univ)
      (fun k _ ↦ Finset.mem_univ _)).symm
  simpa [Prod.ext_iff] using hpart

/-- Applying a coding permutation `perm` to the first word permutes the rows of
`wordPairMatrix`. -/
theorem wordPairMatrix_perm_comp {m n : ℕ} (perm : Equiv.Perm (Fin n)) (u v : Fin m → Fin n)
    (i j : Fin n) :
    wordPairMatrix (perm ∘ u) v (perm i) j = wordPairMatrix u v i j := by
  simp [Function.comp_apply, perm.apply_eq_iff_eq]

/-- Natural-number identity $d_H(u, v) = m - \sum_i X_{ii}$ relating Hamming distance to the trace
of `wordPairMatrix u v`. -/
theorem hammingDist_eq_sub_sum_diag {m n : ℕ} (u v : Fin m → Fin n) :
    hammingDist u v = m - ∑ i : Fin n, wordPairMatrix u v i i := by
  have hdiag : ∑ i : Fin n, wordPairMatrix u v i i =
      (Finset.univ.filter fun k : Fin m ↦ u k = v k).card := by
    simp_rw [wordPairMatrix_apply]
    rw [Finset.card_eq_sum_card_fiberwise (f := u)
      (s := Finset.univ.filter fun k : Fin m ↦ u k = v k) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg Finset.card ?_
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.trans h2.symm, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm.trans h2⟩⟩
  rw [hdiag, hammingDist]
  have hcompl : (Finset.univ.filter fun k : Fin m ↦ u k ≠ v k).card +
      (Finset.univ.filter fun k : Fin m ↦ ¬ u k ≠ v k).card = m := by
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun k : Fin m ↦ u k ≠ v k)
  simp only [Classical.not_not] at hcompl; omega

/-- Real-valued Hamming distance identity $(d_H(u, v) : \mathbb{R}) = m - \sum_i X_{ii}$. -/
theorem cast_hammingDist_eq_sub_sum_diag {m n : ℕ} (u v : Fin m → Fin n) :
    (hammingDist u v : ℝ) = (m : ℝ) - ∑ i : Fin n, (wordPairMatrix u v i i : ℝ) := by
  have hle : ∑ i : Fin n, wordPairMatrix u v i i ≤ m :=
    (Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq (sum_wordPairMatrix_eq u v)
  rw [hammingDist_eq_sub_sum_diag, Nat.cast_sub hle, Nat.cast_sum]

/-- Unknown-coding identity: minimizing the Hamming distance $d_H(\sigma \circ u, v)$ over all
letter permutations $\sigma \in \mathfrak{S}_n$ equals $m - \max_\sigma \sum_i X_{i, \sigma(i)}$. -/
theorem inf_hammingDist_perm_comp_eq_sub_maxAssignment {m n : ℕ} (u v : Fin m → Fin n) :
    (Finset.univ.inf' Finset.univ_nonempty
      fun perm : Equiv.Perm (Fin n) ↦ (hammingDist (perm ∘ u) v : ℝ)) =
      (m : ℝ) - maxAssignment (wordPairMatrix u v) := by
  have hterm (perm : Equiv.Perm (Fin n)) :
      (hammingDist (perm ∘ u) v : ℝ) = (m : ℝ) - assignmentSum (wordPairMatrix u v) perm := by
    rw [cast_hammingDist_eq_sub_sum_diag, assignmentSum_apply]; congr 1
    rw [← Equiv.sum_comp perm (fun i ↦ (wordPairMatrix (perm ∘ u) v i i : ℝ))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [wordPairMatrix_perm_comp]
  simp_rw [hterm]
  apply le_antisymm
  · obtain ⟨perm₀, hperm₀⟩ := exists_assignmentSum_eq_maxAssignment (wordPairMatrix u v)
    rw [← hperm₀]; exact Finset.inf'_le _ (Finset.mem_univ perm₀)
  · rw [Finset.le_inf'_iff]; intro perm _
    linarith [assignmentSum_le_maxAssignment (wordPairMatrix u v) perm]

/-- On any nonempty finite type `ι` with measurable singletons, `categoricalMeasure` of
`uniformSimplex ι` equals `ProbabilityTheory.uniformOn Set.univ`. -/
theorem categoricalMeasure_uniformSimplex_eq_uniformOn (ι : Type*) [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] :
    TauCeti.Probability.categoricalMeasure (uniformSimplex ι) = uniformOn (Set.univ : Set ι) := by
  classical
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [TauCeti.Probability.categoricalMeasure_singleton, uniformSimplex_weights_apply,
    uniformOn_univ, Measure.count_singleton, ENNReal.div_eq_inv_mul, mul_one,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]

/-- Canonical particle-throwing law: on the product space of `m` independent uniform points on
`Fin n × Fin n` (`1 ≤ n`), `wordPairMatrix` has law `multinomialMatrixMeasure m n`. -/
theorem hasLaw_wordPairMatrix_pi_uniformOn (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun ω : Fin m → Fin n × Fin n ↦ wordPairMatrix (fun k ↦ (ω k).1) (fun k ↦ (ω k).2))
      (multinomialMatrixMeasure m n)
      (Measure.pi fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin n × Fin n))) := by
  let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  have hcat : (fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin n × Fin n))) =
      fun _ : Fin m ↦ TauCeti.Probability.categoricalMeasure (uniformSimplex (Fin n × Fin n)) :=
    funext fun _ ↦ (categoricalMeasure_uniformSimplex_eq_uniformOn (Fin n × Fin n)).symm
  have hmap_count :
      (Measure.pi fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin n × Fin n))).map
        (fun ω (p : Fin n × Fin n) ↦ (Finset.univ.filter fun k : Fin m ↦ ω k = p).card) =
        uniformMultinomialMeasure m (Fin n × Fin n) := by
    rw [hcat, TauCeti.Probability.map_card_filter_pi_categoricalMeasure, Fintype.card_fin,
      uniformMultinomialMeasure_def]
  refine ⟨(measurable_of_countable _).aemeasurable, ?_⟩
  rw [multinomialMatrixMeasure_of_pos m hn, ← hmap_count,
    Measure.map_map measurable_curry_nat (measurable_of_countable _)]
  refine congrFun (congrArg Measure.map ?_) _
  funext ω i j; simp [Function.curry_apply, Prod.ext_iff]

/-- If `u, v : Ω → Fin m → Fin n` (`1 ≤ n`) are independent uniformly distributed random words on
`(Ω, P)`, then `wordPairMatrix (u ω) (v ω)` satisfies `HasMultinomialMatrixLaw m n`. -/
theorem hasMultinomialMatrixLaw_wordPairMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} (hn : 1 ≤ n)
    {u v : Ω → Fin m → Fin n} (hind : IndepFun u v P)
    (hu : HasLaw u (uniformOn (Set.univ : Set (Fin m → Fin n))) P)
    (hv : HasLaw v (uniformOn (Set.univ : Set (Fin m → Fin n))) P) :
    HasMultinomialMatrixLaw m n (fun ω ↦ wordPairMatrix (u ω) (v ω)) P := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  let Φ : (Fin m → Fin n) × (Fin m → Fin n) → (Fin m → Fin n × Fin n) :=
    fun pq k ↦ (pq.1 k, pq.2 k)
  have hprod_map :
      ((uniformOn (Set.univ : Set (Fin m → Fin n))).prod
        (uniformOn (Set.univ : Set (Fin m → Fin n)))).map Φ =
      Measure.pi fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin n × Fin n)) := by
    classical
    refine Measure.ext_of_singleton fun z ↦ ?_
    have hΦ_bij : Function.Bijective Φ :=
      ⟨fun p q h ↦ Prod.ext (funext fun k ↦ congrArg Prod.fst (congrFun h k))
        (funext fun k ↦ congrArg Prod.snd (congrFun h k)),
       fun w ↦ ⟨(fun k ↦ (w k).1, fun k ↦ (w k).2), rfl⟩⟩
    obtain ⟨pq, rfl⟩ := hΦ_bij.2 z
    have hpre : Φ ⁻¹' {Φ pq} = {pq} := by ext x; simp [hΦ_bij.1.eq_iff]
    rw [Measure.map_apply (measurable_of_countable Φ) (MeasurableSet.singleton _), hpre,
      ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton]
    simp [uniformOn_univ, Fintype.card_pi, Fintype.card_prod, Finset.prod_const, Finset.card_univ,
      mul_pow, ENNReal.mul_inv, ENNReal.inv_pow]
  have hΦ_law : HasLaw (fun ω ↦ Φ (u ω, v ω))
      (Measure.pi fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin n × Fin n))) P :=
    (⟨(measurable_of_countable Φ).aemeasurable, hprod_map⟩ :
      HasLaw Φ _ _).fun_comp (hind.hasLaw_prod hu hv)
  exact (hasMultinomialMatrixLaw_iff m n _ P).mpr
    ((hasLaw_wordPairMatrix_pi_uniformOn m hn).fun_comp hΦ_law)

end WordTransmission

/-! ### Section 3: Negative association of multinomial laws and extrema inequalities -/

section NegativeAssociationMultinomial

private lemma eq_piSingle_of_mem_piAntidiag_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → ℕ} (hk : k ∈ Finset.piAntidiag Finset.univ 1) :
    ∃ i₀ : ι, k = Pi.single i₀ 1 := by
  have hsum : ∑ i : ι, k i = 1 := (Finset.mem_piAntidiag.mp hk).1
  have hex : ∃ i₀ : ι, k i₀ ≠ 0 := by by_contra! hall; simp [hall] at hsum
  obtain ⟨i₀, hi₀⟩ := hex
  have hle : k i₀ ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  have hki₀ : k i₀ = 1 := by omega
  have hall0 : ∀ i ∈ Finset.univ.erase i₀, k i = 0 :=
    Finset.sum_eq_zero_iff.mp
      (by have := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀); omega)
  refine ⟨i₀, funext fun i ↦ ?_⟩
  by_cases h : i = i₀
  · subst h; simp [hki₀]
  · rw [hall0 i (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩), Pi.single_eq_of_ne h]

private lemma isNegAssociated_multinomialMeasure_one {ι : Type*} [Fintype ι]
    (p : StdSimplex NNReal ι) :
    IsNegAssociated (fun i (k : ι → ℕ) ↦ k i) (TauCeti.Probability.multinomialMeasure 1 p) := by
  classical
  let μ := TauCeti.Probability.multinomialMeasure 1 p
  let _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
  rw [isNegAssociated_iff]
  intro A B hAB f g hf hg _ _ hf2 hg2
  let f₀ : ((u : A) → ℕ) → ℝ := fun x ↦ f x - f 0
  let g₀ : ((v : B) → ℕ) → ℝ := fun y ↦ g y - g 0
  have hcov_shift :
      cov[fun k : ι → ℕ ↦ f (fun u ↦ k u.1), fun k : ι → ℕ ↦ g (fun v ↦ k v.1); μ] =
      cov[fun k : ι → ℕ ↦ f₀ (fun u ↦ k u.1), fun k : ι → ℕ ↦ g₀ (fun v ↦ k v.1); μ] := by
    have h1 := covariance_add_const_left (Y := fun k : ι → ℕ ↦ g (fun v ↦ k v.1))
      (hf2.integrable one_le_two) (-f 0)
    have h2 := covariance_add_const_right (X := fun k : ι → ℕ ↦ f (fun u ↦ k u.1) + -f 0)
      (hg2.integrable one_le_two) (-g 0)
    simpa only [f₀, g₀, sub_eq_add_neg] using h1.symm.trans h2.symm
  change cov[fun k : ι → ℕ ↦ f (fun u ↦ k u.1), fun k : ι → ℕ ↦ g (fun v ↦ k v.1); μ] ≤ 0
  rw [hcov_shift]
  have hf₀2 : MemLp (fun k : ι → ℕ ↦ f₀ (fun u ↦ k u.1)) 2 μ := hf2.sub (memLp_const _)
  have hg₀2 : MemLp (fun k : ι → ℕ ↦ g₀ (fun v ↦ k v.1)) 2 μ := hg2.sub (memLp_const _)
  rw [covariance_eq_sub hf₀2 hg₀2]
  have hprod_zero : ∫ k : ι → ℕ, f₀ (fun u ↦ k u.1) * g₀ (fun v ↦ k v.1) ∂μ = 0 := by
    change ∫ k : ι → ℕ, f₀ (fun u ↦ k u.1) * g₀ (fun v ↦ k v.1)
      ∂TauCeti.Probability.multinomialMeasure 1 p = 0
    rw [TauCeti.Probability.integral_multinomialMeasure]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨i₀, rfl⟩ := eq_piSingle_of_mem_piAntidiag_one hk
    rw [smul_eq_mul, mul_eq_zero]; right
    by_cases hiA : i₀ ∈ A
    · have hiB : i₀ ∉ B := Finset.disjoint_left.mp hAB hiA
      have hzB : (fun v : B ↦ (Pi.single i₀ (1 : ℕ) : ι → ℕ) v.1) = 0 := by
        ext v
        apply Pi.single_eq_of_ne
        intro hv
        apply hiB
        rw [← hv]
        exact v.2
      simp [g₀, hzB]
    · have hzA : (fun u : A ↦ (Pi.single i₀ (1 : ℕ) : ι → ℕ) u.1) = 0 := by
        ext u
        apply Pi.single_eq_of_ne
        intro hu
        apply hiA
        rw [← hu]
        exact u.2
      simp [f₀, hzA]
  have hf₀_nn : 0 ≤ ∫ k : ι → ℕ, f₀ (fun u ↦ k u.1) ∂μ :=
    integral_nonneg fun _ ↦ sub_nonneg.mpr (hf fun _ ↦ Nat.zero_le _)
  have hg₀_nn : 0 ≤ ∫ k : ι → ℕ, g₀ (fun v ↦ k v.1) ∂μ :=
    integral_nonneg fun _ ↦ sub_nonneg.mpr (hg fun _ ↦ Nat.zero_le _)
  change ∫ k : ι → ℕ, f₀ (fun u ↦ k u.1) * g₀ (fun v ↦ k v.1) ∂μ - _ ≤ 0
  rw [hprod_zero]; linarith [mul_nonneg hf₀_nn hg₀_nn]

/-- **Joag-Dev and Proschan (1983)**: every multinomial count vector `(k i)_{i : ι}` under
`TauCeti.Probability.multinomialMeasure m p` is negatively associated. -/
theorem isNegAssociated_multinomialMeasure {ι : Type*} [Fintype ι]
    (m : ℕ) (p : StdSimplex NNReal ι) :
    IsNegAssociated (fun i (k : ι → ℕ) ↦ k i) (TauCeti.Probability.multinomialMeasure m p) := by
  classical
  induction m with
  | zero =>
    let _ : IsProbabilityMeasure (Measure.dirac (0 : ι → ℕ)) := inferInstance
    rw [TauCeti.Probability.multinomialMeasure_zero]
    refine (isNegAssociated_const (α := fun _ : ι ↦ ℕ) (fun _ ↦ 0)).congr fun i ↦ ?_
    rw [EventuallyEq, ae_dirac_eq]; rfl
  | succ m ih =>
    let μm := TauCeti.Probability.multinomialMeasure m p
    let μ1 := TauCeti.Probability.multinomialMeasure 1 p
    let _ : IsProbabilityMeasure μm :=
      TauCeti.Probability.isProbabilityMeasure_multinomialMeasure m p
    let _ : IsProbabilityMeasure μ1 :=
      TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
    have hprod_raw : IsNegAssociated (α := Sum.elim (fun _ : ι ↦ ℕ) (fun _ : ι ↦ ℕ))
        (Sum.rec (fun i (q : (ι → ℕ) × (ι → ℕ)) ↦ q.1 i)
          (fun i (q : (ι → ℕ) × (ι → ℕ)) ↦ q.2 i)) (μm.prod μ1) :=
      ih.prod (isNegAssociated_multinomialMeasure_one p)
        (fun i ↦ (measurable_pi_apply i).aemeasurable)
        (fun i ↦ (measurable_pi_apply i).aemeasurable)
    have hprod : IsNegAssociated (α := fun _ : ι ⊕ ι ↦ ℕ)
        (fun s (q : (ι → ℕ) × (ι → ℕ)) ↦ match s with | Sum.inl i => q.1 i | Sum.inr i => q.2 i)
        (μm.prod μ1) :=
      (hprod_raw.comp_monotone_coord (γ := fun _ : ι ⊕ ι ↦ ℕ)
        (fun s x ↦ match s with | Sum.inl _ => x | Sum.inr _ => x)
        (fun s _ _ h ↦ by cases s <;> exact h)
        (fun s ↦ by cases s <;> exact measurable_id)).congr
        fun s ↦ Eventually.of_forall fun _ ↦ by cases s <;> rfl
    let S : ι → Finset (ι ⊕ ι) := fun i ↦ {Sum.inl i, Sum.inr i}
    have hS : Pairwise (Disjoint on S) := fun i j hij ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> cases h <;> exact hij rfl
    have hsum : IsNegAssociated (fun i (q : (ι → ℕ) × (ι → ℕ)) ↦ q.1 i + q.2 i) (μm.prod μ1) :=
      (hprod.comp_disjoint_monotone hS
        (fun i (z : (u : S i) → ℕ) ↦
          z ⟨Sum.inl i, by simp [S]⟩ + z ⟨Sum.inr i, by simp [S]⟩)
        (fun _ _ _ hxy ↦ add_le_add (hxy _) (hxy _))
        (fun _ ↦ Measurable.of_discrete)).congr fun _ ↦ Eventually.of_forall fun _ ↦ rfl
    have hconv : (μm.prod μ1).map (fun q : (ι → ℕ) × (ι → ℕ) ↦ q.1 + q.2) =
        TauCeti.Probability.multinomialMeasure (m + 1) p := by
      change (TauCeti.Probability.multinomialMeasure m p) ∗
        (TauCeti.Probability.multinomialMeasure 1 p) = _
      rw [← TauCeti.Probability.convolutionPower_multinomialMeasure_one m p,
        ← Measure.convolutionPower_succ,
        TauCeti.Probability.convolutionPower_multinomialMeasure_one (m + 1) p]
    refine hsum.of_map_eq
      (fun i ↦ ((measurable_pi_apply i).comp measurable_fst).add
        ((measurable_pi_apply i).comp measurable_snd) |>.aemeasurable)
      (fun i ↦ (measurable_pi_apply i).aemeasurable) fun T ↦ ?_
    rw [← hconv, Measure.map_map
      (measurable_pi_iff.mpr fun t : T ↦ measurable_pi_apply t.1) measurable_add]; rfl

/-- Real-cast coordinates `k ↦ (k i : ℝ)` under `TauCeti.Probability.multinomialMeasure m p` are
negatively associated. -/
theorem isNegAssociated_cast_multinomialMeasure {ι : Type*} [Fintype ι]
    (m : ℕ) (p : StdSimplex NNReal ι) :
    IsNegAssociated (fun i (k : ι → ℕ) ↦ (k i : ℝ))
      (TauCeti.Probability.multinomialMeasure m p) :=
  (isNegAssociated_multinomialMeasure m p).comp_monotone_coord
    (fun _ n ↦ (n : ℝ)) (fun _ _ _ h ↦ Nat.cast_le.mpr h) (fun _ ↦ Measurable.of_discrete)

/-- Coordinates of `uniformMultinomialMeasure m ι` are negatively associated. -/
theorem isNegAssociated_uniformMultinomialMeasure {ι : Type*} [Fintype ι] [Nonempty ι] (m : ℕ) :
    IsNegAssociated (fun i (k : ι → ℕ) ↦ k i) (uniformMultinomialMeasure m ι) := by
  rw [uniformMultinomialMeasure_def]; exact isNegAssociated_multinomialMeasure m (uniformSimplex ι)

/-- Entries `(i, j) ↦ X i j` of `multinomialMatrixMeasure m n` are negatively associated. -/
theorem isNegAssociated_multinomialMatrixMeasure (m n : ℕ) :
    IsNegAssociated (fun (p : Fin n × Fin n) (X : Fin n → Fin n → ℕ) ↦ X p.1 p.2)
      (multinomialMatrixMeasure m n) := by
  by_cases hn : 0 < n
  · let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    refine (isNegAssociated_uniformMultinomialMeasure (ι := Fin n × Fin n) m).of_map_eq
      (fun p ↦ (measurable_pi_apply p).aemeasurable)
      (fun p ↦ ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)).aemeasurable) fun T ↦ ?_
    have hmT : Measurable (fun X : Fin n → Fin n → ℕ ↦ fun t : T ↦ X t.1.1 t.1.2) :=
      measurable_of_countable _
    rw [multinomialMatrixMeasure_of_pos m hn, Measure.map_map hmT measurable_curry_nat]; rfl
  · have hn0 : n = 0 := by omega
    subst hn0; exact isNegAssociated_of_subsingleton _

/-- Entries `(j : Fin n) ↦ X i j` along any fixed row `i : Fin n` are negatively associated under
`multinomialMatrixMeasure m n`. -/
theorem isNegAssociated_row_multinomialMatrixMeasure (m : ℕ) {n : ℕ} (i : Fin n) :
    IsNegAssociated (fun (j : Fin n) (X : Fin n → Fin n → ℕ) ↦ X i j)
      (multinomialMatrixMeasure m n) :=
  IsNegAssociated.reindex (isNegAssociated_multinomialMatrixMeasure m n)
    (fun _ _ h ↦ (Prod.mk.inj h).2 : Function.Injective fun j : Fin n ↦ (i, j))

/-- Lower-orthant inequality for a negatively associated `Bin(m, p)` family:
`P(∀ j, X j ≤ t) ≤ P(Bin(m, p) ≤ t) ^ v`. -/
theorem measureReal_forall_le_of_isNegAssociated_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v m : ℕ} {p : unitInterval}
    {X : Fin v → Ω → ℕ} (hna : IsNegAssociated X P) (hX : ∀ j, HasLaw (X j) Bin(m, p) P)
    (t : ℕ) :
    P.real {ω | ∀ j : Fin v, X j ω ≤ t} ≤ (Bin(m, p).real (Set.Iic t)) ^ v := by
  have hset : {ω | ∀ j : Fin v, X j ω ≤ t} = ⋂ j ∈ (Finset.univ : Finset (Fin v)),
      {ω | X j ω ≤ t} := by ext ω; simp
  rw [hset]
  calc P.real (⋂ j ∈ (Finset.univ : Finset (Fin v)), {ω | X j ω ≤ t})
      ≤ ∏ j ∈ (Finset.univ : Finset (Fin v)), P.real {ω | X j ω ≤ t} :=
        hna.measureReal_iInter_le_le_prod (fun j ↦ (hX j).aemeasurable) Finset.univ (fun _ ↦ t)
    _ = (Bin(m, p).real (Set.Iic t)) ^ v := by
        have hterm (j : Fin v) : P.real {ω | X j ω ≤ t} = Bin(m, p).real (Set.Iic t) :=
          (hX j).measureReal_eq (p := (· ≤ t)) measurableSet_Iic
        simp [hterm]

/-- Strict upper-orthant inequality for a negatively associated `Bin(m, p)` family:
`P(∀ j, t < X j) ≤ P(t < Bin(m, p)) ^ v`. -/
theorem measureReal_forall_gt_of_isNegAssociated_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v m : ℕ} {p : unitInterval}
    {X : Fin v → Ω → ℕ} (hna : IsNegAssociated X P) (hX : ∀ j, HasLaw (X j) Bin(m, p) P)
    (t : ℕ) :
    P.real {ω | ∀ j : Fin v, t < X j ω} ≤ (Bin(m, p).real (Set.Ioi t)) ^ v := by
  have hset : {ω | ∀ j : Fin v, t < X j ω} = ⋂ j ∈ (Finset.univ : Finset (Fin v)),
      {ω | t < X j ω} := by ext ω; simp
  rw [hset]
  calc P.real (⋂ j ∈ (Finset.univ : Finset (Fin v)), {ω | t < X j ω})
      ≤ ∏ j ∈ (Finset.univ : Finset (Fin v)), P.real {ω | t < X j ω} :=
        hna.measureReal_iInter_gt_le_prod (fun j ↦ (hX j).aemeasurable) Finset.univ (fun _ ↦ t)
    _ = (Bin(m, p).real (Set.Ioi t)) ^ v := by
        have hterm (j : Fin v) : P.real {ω | t < X j ω} = Bin(m, p).real (Set.Ioi t) :=
          (hX j).measureReal_eq (p := (t < ·)) measurableSet_Ioi
        simp [hterm]

private lemma nat_eq_sum_indicator_range {m x : ℕ} (hx : x ≤ m) :
    (x : ℝ) = ∑ r ∈ Finset.range m, ({z : ℕ | r < z} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) x := by
  have hflt : (Finset.range m).filter (fun r ↦ r < x) = Finset.range x := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
  calc (x : ℝ) = ∑ _ ∈ Finset.range x, (1 : ℝ) := by simp
    _ = ∑ r ∈ (Finset.range m).filter (fun r ↦ r < x), (1 : ℝ) := by rw [hflt]
    _ = ∑ r ∈ Finset.range m, ({z : ℕ | r < z} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) x := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun r _ ↦ by by_cases h : r < x <;> simp [h]

private lemma integral_nat_eq_sum_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Z : Ω → ℕ} (hZm : AEMeasurable Z P)
    (hZle : ∀ᵐ ω ∂P, Z ω ≤ m) :
    ∫ ω, (Z ω : ℝ) ∂P = ∑ r ∈ Finset.range m, P.real {ω | r < Z ω} := by
  let Zm : Ω → ℕ := hZm.mk Z
  have h_ae : Z =ᵐ[P] Zm := hZm.ae_eq_mk
  have hZm_le : ∀ᵐ ω ∂P, Zm ω ≤ m := hZle.mp (h_ae.mono fun _ h1 h2 ↦ h1 ▸ h2)
  simp_rw [show ∀ r : ℕ, P.real {ω | r < Z ω} = P.real {ω | r < Zm ω} from fun r ↦
    measureReal_congr (h_ae.mono fun _ h ↦ by simp [h])]
  rw [integral_congr_ae (h_ae.mono fun _ h ↦ congrArg Nat.cast h)]
  have hae_sum : ∀ᵐ ω ∂P, (Zm ω : ℝ) =
      ∑ r ∈ Finset.range m, ({ω' : Ω | r < Zm ω'}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hZm_le] with ω hω
    rw [nat_eq_sum_indicator_range hω]
    exact Finset.sum_congr rfl fun r _ ↦ by by_cases hr : r < Zm ω <;> simp [hr]
  rw [integral_congr_ae hae_sum,
    integral_finsetSum (Finset.range m)
      (f := fun r ω ↦ ({ω' : Ω | r < Zm ω'}).indicator (fun _ ↦ (1 : ℝ)) ω)
      fun r _ ↦ Integrable.indicator (integrable_const _) (hZm.measurable_mk measurableSet_Ioi)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hm_r : MeasurableSet {ω' : Ω | r < Zm ω'} := hZm.measurable_mk measurableSet_Ioi
  rw [integral_indicator_const (1 : ℝ) hm_r, smul_eq_mul, mul_one]

private lemma aemeasurable_finset_sup_nat {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℕ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) :
    AEMeasurable (fun ω ↦ s.sup' hs fun i ↦ X i ω) P := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hX a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have hm_a := hX a (Finset.mem_cons_self a t)
    have hm_t := ih fun i hi ↦ hX i (Finset.mem_cons.mpr (Or.inr hi))
    have hsup : (fun ω ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) fun i ↦ X i ω) =
        fun ω ↦ max (X a ω) (t.sup' hne fun i ↦ X i ω) :=
      funext fun _ ↦ Finset.sup'_cons hne _
    rw [hsup]
    exact (Measurable.of_discrete (f := fun pq : ℕ × ℕ ↦ max pq.1 pq.2)).comp_aemeasurable
      (hm_a.prodMk hm_t)

private lemma aemeasurable_finset_inf_nat {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℕ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) :
    AEMeasurable (fun ω ↦ s.inf' hs fun i ↦ X i ω) P := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hX a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have hm_a := hX a (Finset.mem_cons_self a t)
    have hm_t := ih fun i hi ↦ hX i (Finset.mem_cons.mpr (Or.inr hi))
    have hinf : (fun ω ↦ (t.cons a hat).inf' (Finset.cons_nonempty hat) fun i ↦ X i ω) =
        fun ω ↦ min (X a ω) (t.inf' hne fun i ↦ X i ω) :=
      funext fun _ ↦ Finset.inf'_cons hne _
    rw [hinf]
    exact (Measurable.of_discrete (f := fun pq : ℕ × ℕ ↦ min pq.1 pq.2)).comp_aemeasurable
      (hm_a.prodMk hm_t)

/-- Real cast commutes with finite supremum `Finset.sup'` on `ℕ`. -/
theorem cast_finset_sup_nat {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℕ) :
    ((s.sup' hs f : ℕ) : ℝ) = s.sup' hs fun i ↦ (f i : ℝ) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat hne ih => rw [Finset.sup'_cons hne, Finset.sup'_cons hne, Nat.cast_max, ih]

/-- Real cast commutes with finite infimum `Finset.inf'` on `ℕ`. -/
theorem cast_finset_inf_nat {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℕ) :
    ((s.inf' hs f : ℕ) : ℝ) = s.inf' hs fun i ↦ (f i : ℝ) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat hne ih => rw [Finset.inf'_cons hne, Finset.inf'_cons hne, Nat.cast_min, ih]

private lemma measureReal_gt_sup_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ℕ} (h : (Finset.univ : Finset (Fin v)).Nonempty)
    {X : Fin v → Ω → ℕ} (hXm : ∀ j, AEMeasurable (X j) P) (r : ℕ) :
    P.real {ω | r < Finset.univ.sup' h (fun j ↦ X j ω)} =
      1 - P.real {ω | ∀ j : Fin v, X j ω ≤ r} := by
  let Y : Fin v → Ω → ℕ := fun j ↦ (hXm j).mk (X j)
  have hXY : ∀ᵐ ω ∂P, ∀ j : Fin v, X j ω = Y j ω := ae_all_iff.mpr fun j ↦ (hXm j).ae_eq_mk
  have h1 : P.real {ω | r < Finset.univ.sup' h (fun j ↦ X j ω)} =
      P.real {ω | r < Finset.univ.sup' h (fun j ↦ Y j ω)} :=
    measureReal_congr (hXY.mono fun ω hω ↦ by simp [hω])
  have h2 : P.real {ω | ∀ j : Fin v, X j ω ≤ r} = P.real {ω | ∀ j : Fin v, Y j ω ≤ r} :=
    measureReal_congr (hXY.mono fun ω hω ↦ by simp [hω])
  rw [h1, h2]
  have hmS : MeasurableSet {ω | ∀ j : Fin v, Y j ω ≤ r} := by
    rw [show {ω | ∀ j : Fin v, Y j ω ≤ r} = ⋂ j : Fin v, {ω | Y j ω ≤ r} by ext; simp]
    exact MeasurableSet.iInter fun j ↦ (hXm j).measurable_mk measurableSet_Iic
  have hcompl : {ω | r < Finset.univ.sup' h (fun j ↦ Y j ω)} =
      {ω | ∀ j : Fin v, Y j ω ≤ r}ᶜ := by ext ω; simp [Finset.lt_sup'_iff]
  rw [hcompl, probReal_compl_eq_one_sub hmS]

/-- **Christofides–Vaggelatou (2004) maximum comparison**: for a negatively associated `Bin(m, p)`
family `X : Fin v → Ω → ℕ`, the expected maximum of `X` is at least the expected maximum of `v`
independent `Bin(m, p)` variables. -/
theorem integral_pi_sup_le_of_isNegAssociated_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v m : ℕ} (h : (Finset.univ : Finset (Fin v)).Nonempty)
    {p : unitInterval} {X : Fin v → Ω → ℕ}
    (hna : IsNegAssociated X P) (hX : ∀ j, HasLaw (X j) Bin(m, p) P) :
    ∫ x, Finset.univ.sup' h (fun j ↦ (x j : ℝ)) ∂Measure.pi (fun _ : Fin v ↦ Bin(m, p)) ≤
      ∫ ω, Finset.univ.sup' h (fun j ↦ (X j ω : ℝ)) ∂P := by
  let Q := Measure.pi (fun _ : Fin v ↦ Bin(m, p))
  have hQ_law (j : Fin v) : HasLaw (fun x : Fin v → ℕ ↦ x j) Bin(m, p) Q :=
    (measurePreserving_eval (fun _ : Fin v ↦ Bin(m, p)) j).hasLaw
  have hZ_P_le : ∀ᵐ ω ∂P, Finset.univ.sup' h (fun j ↦ X j ω) ≤ m := by
    filter_upwards [ae_all_iff.mpr fun j ↦ ae_le_of_hasLaw_binomial (hX j)] with ω hω
    exact (Finset.sup'_le_iff h _).mpr fun j _ ↦ hω j
  have hZ_Q_le : ∀ᵐ x ∂Q, Finset.univ.sup' h (fun j ↦ x j) ≤ m := by
    filter_upwards [ae_all_iff.mpr fun j ↦ ae_le_of_hasLaw_binomial (hQ_law j)] with x hx
    exact (Finset.sup'_le_iff h _).mpr fun j _ ↦ hx j
  simp_rw [← cast_finset_sup_nat]
  rw [integral_nat_eq_sum_tail (aemeasurable_finset_sup_nat h fun j _ ↦ (hQ_law j).aemeasurable)
      hZ_Q_le,
    integral_nat_eq_sum_tail (aemeasurable_finset_sup_nat h fun j _ ↦ (hX j).aemeasurable) hZ_P_le]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [measureReal_gt_sup_eq_one_sub h (fun j ↦ (hQ_law j).aemeasurable) r,
    measureReal_gt_sup_eq_one_sub h (fun j ↦ (hX j).aemeasurable) r]
  have hQ_prod : Q.real {x : Fin v → ℕ | ∀ j : Fin v, x j ≤ r} =
      (Bin(m, p).real (Set.Iic r)) ^ v := by
    rw [show {x : Fin v → ℕ | ∀ j : Fin v, x j ≤ r} = Set.univ.pi (fun _ ↦ Set.Iic r) by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic]]
    change ((Measure.pi fun _ : Fin v ↦ Bin(m, p)) (Set.univ.pi fun _ ↦ Set.Iic r)).toReal = _
    rw [Measure.pi_pi, ENNReal.toReal_prod]; simp [measureReal_def]
  rw [hQ_prod]; linarith [measureReal_forall_le_of_isNegAssociated_binomial hna hX r]

/-- **Christofides–Vaggelatou (2004) minimum comparison**: for a negatively associated `Bin(m, p)`
family `X : Fin v → Ω → ℕ`, the expected minimum of `X` is at most the expected minimum of `v`
independent `Bin(m, p)` variables. -/
theorem integral_inf_le_integral_pi_of_isNegAssociated_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v m : ℕ} (h : (Finset.univ : Finset (Fin v)).Nonempty)
    {p : unitInterval} {X : Fin v → Ω → ℕ}
    (hna : IsNegAssociated X P) (hX : ∀ j, HasLaw (X j) Bin(m, p) P) :
    ∫ ω, Finset.univ.inf' h (fun j ↦ (X j ω : ℝ)) ∂P ≤
      ∫ x, Finset.univ.inf' h (fun j ↦ (x j : ℝ)) ∂Measure.pi (fun _ : Fin v ↦ Bin(m, p)) := by
  let Q := Measure.pi (fun _ : Fin v ↦ Bin(m, p))
  have hQ_law (j : Fin v) : HasLaw (fun x : Fin v → ℕ ↦ x j) Bin(m, p) Q :=
    (measurePreserving_eval (fun _ : Fin v ↦ Bin(m, p)) j).hasLaw
  obtain ⟨j₀, hj₀⟩ := id h
  have hZ_P_le : ∀ᵐ ω ∂P, Finset.univ.inf' h (fun j ↦ X j ω) ≤ m := by
    filter_upwards [ae_le_of_hasLaw_binomial (hX j₀)] with ω hω
    exact (Finset.inf'_le (fun j ↦ X j ω) hj₀).trans hω
  have hZ_Q_le : ∀ᵐ x ∂Q, Finset.univ.inf' h (fun j ↦ x j) ≤ m := by
    filter_upwards [ae_le_of_hasLaw_binomial (hQ_law j₀)] with x hx
    exact (Finset.inf'_le (fun j ↦ x j) hj₀).trans hx
  simp_rw [← cast_finset_inf_nat]
  rw [integral_nat_eq_sum_tail (aemeasurable_finset_inf_nat h fun j _ ↦ (hX j).aemeasurable)
      hZ_P_le,
    integral_nat_eq_sum_tail (aemeasurable_finset_inf_nat h fun j _ ↦ (hQ_law j).aemeasurable)
      hZ_Q_le]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hinf_P : {ω | r < Finset.univ.inf' h (fun j ↦ X j ω)} = {ω | ∀ j : Fin v, r < X j ω} := by
    ext ω; simp
  have hinf_Q : Q.real {x : Fin v → ℕ | r < Finset.univ.inf' h (fun j ↦ x j)} =
      (Bin(m, p).real (Set.Ioi r)) ^ v := by
    rw [show {x : Fin v → ℕ | r < Finset.univ.inf' h (fun j ↦ x j)} =
        Set.univ.pi (fun _ ↦ Set.Ioi r) by
      ext x; simp only [Set.mem_ofPred_eq, Finset.lt_inf'_iff, Finset.mem_univ, forall_const,
        Set.mem_univ_pi, Set.mem_Ioi]]
    change ((Measure.pi fun _ : Fin v ↦ Bin(m, p)) (Set.univ.pi fun _ ↦ Set.Ioi r)).toReal = _
    rw [Measure.pi_pi, ENNReal.toReal_prod]; simp [measureReal_def]
  rw [hinf_P, hinf_Q]
  exact measureReal_forall_gt_of_isNegAssociated_binomial hna hX r

/-- Tail-to-expectation lower bound on the maximum of `v` negatively associated `Bin(m, p)`
variables: for `0 ≤ t ≤ k`,
`t * (1 - exp (-v * P(Bin(m, p) ≥ k))) ≤ E[max_j X_j]`. -/
theorem le_integral_sup_of_isNegAssociated_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v m k : ℕ}
    (h : (Finset.univ : Finset (Fin v)).Nonempty) {p : unitInterval}
    {X : Fin v → Ω → ℕ} (hna : IsNegAssociated X P) (hX : ∀ j, HasLaw (X j) Bin(m, p) P)
    {t : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ k) :
    t * (1 - Real.exp (-(v : ℝ) * Bin(m, p).real (Set.Ici k))) ≤
      ∫ ω, Finset.univ.sup' h (fun j ↦ (X j ω : ℝ)) ∂P := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [le_antisymm (by simpa using htk) ht0, zero_mul]
    exact integral_nonneg fun ω ↦ by rw [← cast_finset_sup_nat]; exact Nat.cast_nonneg _
  · let Q := Measure.pi (fun _ : Fin v ↦ Bin(m, p))
    refine le_trans ?_ (integral_pi_sup_le_of_isNegAssociated_binomial h hna hX)
    let E : Set (Fin v → ℕ) := {x | k ≤ Finset.univ.sup' h (fun j ↦ x j)}
    have hmE : MeasurableSet E :=
      (measurable_of_countable _ : Measurable (fun x : Fin v → ℕ ↦
        Finset.univ.sup' h (fun j ↦ x j))) measurableSet_Ici
    have h_ind_le (x : Fin v → ℕ) :
        E.indicator (fun _ ↦ t) x ≤ Finset.univ.sup' h (fun j ↦ (x j : ℝ)) := by
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, ← cast_finset_sup_nat]; exact htk.trans (by exact_mod_cast hx)
      · rw [Set.indicator_of_notMem hx, ← cast_finset_sup_nat]; exact Nat.cast_nonneg _
    have hint_sup : Integrable (fun x : Fin v → ℕ ↦ Finset.univ.sup' h (fun j ↦ (x j : ℝ))) Q := by
      refine Integrable.of_bound
        (measurable_of_countable _ : Measurable (fun x : Fin v → ℕ ↦
          Finset.univ.sup' h (fun j ↦ (x j : ℝ)))).aestronglyMeasurable m ?_
      have hQ_law (j : Fin v) : HasLaw (fun x : Fin v → ℕ ↦ x j) Bin(m, p) Q :=
        (measurePreserving_eval (fun _ : Fin v ↦ Bin(m, p)) j).hasLaw
      filter_upwards [ae_all_iff.mpr fun j ↦ ae_le_of_hasLaw_binomial (hQ_law j)] with x hx
      rw [← cast_finset_sup_nat, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Finset.sup'_le_iff h _).mpr fun j _ ↦ hx j
    have hmarkov : t * Q.real E ≤ ∫ x, Finset.univ.sup' h (fun j ↦ (x j : ℝ)) ∂Q := by
      calc t * Q.real E = ∫ x, E.indicator (fun _ ↦ t) x ∂Q := by
            rw [integral_indicator_const t hmE, smul_eq_mul, mul_comm]
        _ ≤ ∫ x, Finset.univ.sup' h (fun j ↦ (x j : ℝ)) ∂Q :=
            integral_mono (Integrable.indicator (integrable_const t) hmE) hint_sup h_ind_le
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ht0) hmarkov
    have hE_compl : E = (Set.univ.pi fun _ : Fin v ↦ Set.Iic (k - 1))ᶜ := by
      ext x
      simp only [E, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_Iic, not_forall]
      refine ⟨fun hk_le ↦ ?_, fun ⟨j, hj⟩ ↦
        le_trans (by omega : k ≤ x j) (Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ j))⟩
      obtain ⟨j, _, hj⟩ := (Finset.le_sup'_iff h (f := fun j ↦ x j)).mp hk_le
      exact ⟨j, by omega⟩
    have hm_pi : MeasurableSet (Set.univ.pi fun _ : Fin v ↦ Set.Iic (k - 1)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
    have hQ_pi : Q.real (Set.univ.pi fun _ : Fin v ↦ Set.Iic (k - 1)) =
        (Bin(m, p).real (Set.Iic (k - 1))) ^ v := by
      change ((Measure.pi fun _ : Fin v ↦ Bin(m, p))
        (Set.univ.pi fun _ ↦ Set.Iic (k - 1))).toReal = _
      rw [Measure.pi_pi, ENNReal.toReal_prod]; simp [measureReal_def]
    rw [hE_compl, probReal_compl_eq_one_sub hm_pi, hQ_pi,
      show (Set.Iic (k - 1) : Set ℕ) = (Set.Ici k)ᶜ by ext r; simp; omega,
      probReal_compl_eq_one_sub measurableSet_Ici]
    have hpow : (1 - Bin(m, p).real (Set.Ici k)) ^ v ≤
        Real.exp (-(v : ℝ) * Bin(m, p).real (Set.Ici k)) := by
      calc (1 - Bin(m, p).real (Set.Ici k)) ^ v
          ≤ (Real.exp (-Bin(m, p).real (Set.Ici k))) ^ v :=
            pow_le_pow_left₀ (by linarith [measureReal_le_one (μ := Bin(m, p)) (s := Set.Ici k)])
              (by linarith [Real.add_one_le_exp (-Bin(m, p).real (Set.Ici k))]) v
        _ = Real.exp (-(v : ℝ) * Bin(m, p).real (Set.Ici k)) := by
            rw [← Real.exp_nat_mul]; ring_nf
    linarith

/-- Tail-to-expectation upper bound on the minimum of `v` negatively associated `Bin(m, p)`
variables: for every `k : ℕ`,
`E[min_j X_j] ≤ k + m * exp (-v * P(Bin(m, p) ≤ k))`. -/
theorem integral_inf_le_of_isNegAssociated_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v m : ℕ}
    (h : (Finset.univ : Finset (Fin v)).Nonempty) {p : unitInterval}
    {X : Fin v → Ω → ℕ} (hna : IsNegAssociated X P) (hX : ∀ j, HasLaw (X j) Bin(m, p) P)
    (k : ℕ) :
    ∫ ω, Finset.univ.inf' h (fun j ↦ (X j ω : ℝ)) ∂P ≤
      (k : ℝ) + (m : ℝ) * Real.exp (-(v : ℝ) * Bin(m, p).real (Set.Iic k)) := by
  obtain ⟨j₀, hj₀⟩ := id h
  have hZ_le : ∀ᵐ ω ∂P, Finset.univ.inf' h (fun j ↦ X j ω) ≤ m := by
    filter_upwards [ae_le_of_hasLaw_binomial (hX j₀)] with ω hω
    exact (Finset.inf'_le (fun j ↦ X j ω) hj₀).trans hω
  simp_rw [← cast_finset_inf_nat]
  rw [integral_nat_eq_sum_tail (aemeasurable_finset_inf_nat h fun j _ ↦ (hX j).aemeasurable) hZ_le]
  have hterm_le (r : ℕ) :
      P.real {ω | r < Finset.univ.inf' h (fun j ↦ X j ω)} ≤
        if r < k then 1 else Real.exp (-(v : ℝ) * Bin(m, p).real (Set.Iic k)) := by
    split_ifs with hrk
    · exact measureReal_le_one
    · have hkr : k ≤ r := Nat.le_of_not_lt hrk
      have hsub : {ω | r < Finset.univ.inf' h (fun j ↦ X j ω)} ⊆ {ω | ∀ j : Fin v, k < X j ω} :=
        fun ω hω j ↦ lt_of_le_of_lt hkr
          ((Finset.lt_inf'_iff h (f := fun j ↦ X j ω)).mp hω j (Finset.mem_univ j))
      calc P.real {ω | r < Finset.univ.inf' h (fun j ↦ X j ω)}
          ≤ P.real {ω | ∀ j : Fin v, k < X j ω} := measureReal_mono hsub
        _ ≤ (Bin(m, p).real (Set.Ioi k)) ^ v :=
            measureReal_forall_gt_of_isNegAssociated_binomial hna hX k
        _ = (1 - Bin(m, p).real (Set.Iic k)) ^ v := by
            rw [show (Set.Ioi k : Set ℕ) = (Set.Iic k)ᶜ by ext z; simp,
              probReal_compl_eq_one_sub measurableSet_Iic]
        _ ≤ (Real.exp (-Bin(m, p).real (Set.Iic k))) ^ v :=
            pow_le_pow_left₀ (by linarith [measureReal_le_one (μ := Bin(m, p)) (s := Set.Iic k)])
              (by linarith [Real.add_one_le_exp (-Bin(m, p).real (Set.Iic k))]) v
        _ = Real.exp (-(v : ℝ) * Bin(m, p).real (Set.Iic k)) := by
            rw [← Real.exp_nat_mul]; ring_nf
  calc ∑ r ∈ Finset.range m, P.real {ω | r < Finset.univ.inf' h (fun j ↦ X j ω)}
      ≤ ∑ r ∈ Finset.range m,
          ((if r < k then (1 : ℝ) else 0) +
            Real.exp (-(v : ℝ) * Bin(m, p).real (Set.Iic k))) :=
        Finset.sum_le_sum fun r _ ↦ (hterm_le r).trans (by
          split_ifs
          · linarith [Real.exp_pos (-(v : ℝ) * Bin(m, p).real (Set.Iic k))]
          · linarith)
    _ = ∑ r ∈ Finset.range m, (if r < k then (1 : ℝ) else 0) +
          (m : ℝ) * Real.exp (-(v : ℝ) * Bin(m, p).real (Set.Iic k)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (k : ℝ) + (m : ℝ) * Real.exp (-(v : ℝ) * Bin(m, p).real (Set.Iic k)) := by
        rw [← Finset.sum_filter]
        have hcard : ((Finset.range m).filter (· < k)).card ≤ k := by
          simpa using Finset.card_le_card (s := (Finset.range m).filter (· < k))
            (t := Finset.range k) fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; gcongr

end NegativeAssociationMultinomial

end Papers.arxiv_2209_05028
