module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12874.PairStructures
public import Papers.arxiv_2207_12874.SmallDegreeProb

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Degree Control from Pair-Stars and Pair-Matchings

This module formalizes the bounded degree-difference window sets $A_{\mathcal{P}}^W$ and the
random-subset degree-control lemmas (`\ref{lemma-good-star}` and `\ref{lemma-good-matching}`) from
Section 3.2 ("Degree control from pair-stars and pair-matchings") of Eoin Long and Laurențiu
Ploscaru (`main.tex`, `arXiv:2207.12874v2`).

All results are proved under standard Lean axioms. Both window lower-bound lemmas share a unified
probabilistic and extremal-graph-theoretic argument (`prob_distinct_window_values_le`):
1. Chebyshev's inequality bounds the probability that an individual degree difference leaves the
   window $[-3\sqrt{|V_2|}, 3\sqrt{|V_2|}]$ by at most $1/16$.
2. Markov's inequality ensures that at least half of the $\lceil \sqrt{|V_2|} \rceil$ sampled
   indices fall inside the window with probability at least $7/8$.
3. Pairwise Littlewood–Offord anti-concentration (`small_prob_same_degree_pair` and
   `small_prob_same_degree_orderedPair`) together with Markov's inequality bounds the edge count of
   the equality collision graph with probability at least $7/8$.
4. A union bound and Turán's independent-set bound (`exists_indepSet_turan`) on the induced
   subgraph of good indices yield $\Omega_\varepsilon(\sqrt{|V_2|})$ pairwise distinct degree
   differences in $[-3\sqrt{|V_2|}, 3\sqrt{|V_2|}]$ with probability at least $3/4$.

## Main declarations

- **Window sets**: `pairStarWindow`, `pairStarWindow_def`, `mem_pairStarWindow`,
  `pairStarWindow_take_subset`, `card_pairStarWindow_take_le`, `pairMatchingWindow`,
  `pairMatchingWindow_def`, `mem_pairMatchingWindow`, `pairMatchingWindow_take_subset`,
  `card_pairMatchingWindow_take_le`.
- **Shared probabilistic-Turán estimate**: `prob_distinct_window_values_le`.
- **Random degree-control bounds**: `lemma_good_star`, `lemma_good_matching`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.12874v2`), Section 3.2,
lines 530–562 (`\ref{lemma-good-star}` and `\ref{lemma-good-matching}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_12874

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

/-! ### 1. Windowed Degree-Difference Sets ($A_{\mathcal{P}}^W$) -/

section Windows

/-- The windowed degree-difference set $A_{\mathcal{P}}^W$ of a pair-star `P` with respect to
`W : Finset V₂`, consisting of all differences `d_G^W(x) - d_G^W(P.root)` (`x ∈ P.leaves`) lying
in `[-3 * √|V₂|, 3 * √|V₂|]`. -/
@[expose] noncomputable def pairStarWindow {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) {ε : ℝ} {k : ℕ} (P : PairStar G ε k) (W : Finset V₂) :
    Finset ℤ :=
  (P.leaves.image fun x ↦ (bipDeg G W x : ℤ) - (bipDeg G W P.root : ℤ)).filter
    fun a : ℤ ↦ -3 * Real.sqrt (Fintype.card V₂) ≤ (a : ℝ) ∧
      (a : ℝ) ≤ 3 * Real.sqrt (Fintype.card V₂)

/-- Definitional unfolding of `pairStarWindow`. -/
theorem pairStarWindow_def {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    {ε : ℝ} {k : ℕ} (P : PairStar G ε k) (W : Finset V₂) :
    pairStarWindow G P W =
      (P.leaves.image fun x ↦ (bipDeg G W x : ℤ) - (bipDeg G W P.root : ℤ)).filter
        fun a : ℤ ↦ -3 * Real.sqrt (Fintype.card V₂) ≤ (a : ℝ) ∧
          (a : ℝ) ≤ 3 * Real.sqrt (Fintype.card V₂) :=
  rfl

/-- Membership characterization for `pairStarWindow`. -/
@[simp, grind =]
theorem mem_pairStarWindow {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    {ε : ℝ} {k : ℕ} (P : PairStar G ε k) (W : Finset V₂) (a : ℤ) :
    a ∈ pairStarWindow G P W ↔
      (∃ x ∈ P.leaves, (bipDeg G W x : ℤ) - (bipDeg G W P.root : ℤ) = a) ∧
        -3 * Real.sqrt (Fintype.card V₂) ≤ (a : ℝ) ∧
        (a : ℝ) ≤ 3 * Real.sqrt (Fintype.card V₂) := by
  rw [pairStarWindow_def, Finset.mem_filter, Finset.mem_image]

/-- Restricting a `PairStar` via `PairStar.take` shrinks `pairStarWindow`. -/
theorem pairStarWindow_take_subset {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    {ε : ℝ} {k k' : ℕ} (P : PairStar G ε k) (hk' : k' ≤ k) (W : Finset V₂) :
    pairStarWindow G (P.take hk') W ⊆ pairStarWindow G P W := by
  intro a ha; rw [mem_pairStarWindow] at ha ⊢
  obtain ⟨⟨x, hx, hxa⟩, hlo, hhi⟩ := ha; rw [P.take_root hk'] at hxa
  exact ⟨⟨x, P.take_leaves_subset hk' hx, hxa⟩, hlo, hhi⟩

/-- Monotonicity of the cardinality of `pairStarWindow` under `PairStar.take`. -/
theorem card_pairStarWindow_take_le {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    {ε : ℝ} {k k' : ℕ} (P : PairStar G ε k) (hk' : k' ≤ k) (W : Finset V₂) :
    (pairStarWindow G (P.take hk') W).card ≤ (pairStarWindow G P W).card :=
  Finset.card_le_card (pairStarWindow_take_subset G P hk' W)

/-- The windowed degree-difference set $A_{\mathcal{P}}^W$ of a pair-matching `P` with respect to
`W : Finset V₂`, consisting of all pair degree differences
`bipDegDiff G W (P.pairs i).1 (P.pairs i).2` lying in `[-3 * √|V₂|, 3 * √|V₂|]`. -/
@[expose] noncomputable def pairMatchingWindow {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) {ε : ℝ} {k : ℕ} (P : PairMatching G ε k) (W : Finset V₂) :
    Finset ℤ :=
  ((Finset.univ : Finset (Fin k)).image fun i ↦
      bipDegDiff G W (P.pairs i).1 (P.pairs i).2).filter
    fun a : ℤ ↦ -3 * Real.sqrt (Fintype.card V₂) ≤ (a : ℝ) ∧
      (a : ℝ) ≤ 3 * Real.sqrt (Fintype.card V₂)

/-- Definitional unfolding of `pairMatchingWindow`. -/
theorem pairMatchingWindow_def {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    {ε : ℝ} {k : ℕ} (P : PairMatching G ε k) (W : Finset V₂) :
    pairMatchingWindow G P W =
      ((Finset.univ : Finset (Fin k)).image fun i ↦
          bipDegDiff G W (P.pairs i).1 (P.pairs i).2).filter
        fun a : ℤ ↦ -3 * Real.sqrt (Fintype.card V₂) ≤ (a : ℝ) ∧
          (a : ℝ) ≤ 3 * Real.sqrt (Fintype.card V₂) :=
  rfl

/-- Membership characterization for `pairMatchingWindow`. -/
@[simp, grind =]
theorem mem_pairMatchingWindow {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    {ε : ℝ} {k : ℕ} (P : PairMatching G ε k) (W : Finset V₂) (a : ℤ) :
    a ∈ pairMatchingWindow G P W ↔
      (∃ i : Fin k, bipDegDiff G W (P.pairs i).1 (P.pairs i).2 = a) ∧
        -3 * Real.sqrt (Fintype.card V₂) ≤ (a : ℝ) ∧
        (a : ℝ) ≤ 3 * Real.sqrt (Fintype.card V₂) := by
  rw [pairMatchingWindow_def, Finset.mem_filter, Finset.mem_image]; simp

/-- Restricting a `PairMatching` via `PairMatching.take` shrinks `pairMatchingWindow`. -/
theorem pairMatchingWindow_take_subset {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    {ε : ℝ} {k k' : ℕ} (P : PairMatching G ε k) (hk' : k' ≤ k) (W : Finset V₂) :
    pairMatchingWindow G (P.take hk') W ⊆ pairMatchingWindow G P W := by
  intro a ha; rw [mem_pairMatchingWindow] at ha ⊢
  obtain ⟨⟨i, hia⟩, hlo, hhi⟩ := ha; rw [P.take_pairs hk' i] at hia
  exact ⟨⟨Fin.castLE hk' i, hia⟩, hlo, hhi⟩

/-- Monotonicity of the cardinality of `pairMatchingWindow` under `PairMatching.take`. -/
theorem card_pairMatchingWindow_take_le {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    {ε : ℝ} {k k' : ℕ} (P : PairMatching G ε k) (hk' : k' ≤ k) (W : Finset V₂) :
    (pairMatchingWindow G (P.take hk') W).card ≤ (pairMatchingWindow G P W).card :=
  Finset.card_le_card (pairMatchingWindow_take_subset G P hk' W)

end Windows

/-! ### 2. Shared Probabilistic and Turán Window Estimate -/

section SharedProbabilisticTuran

private lemma boolLinearForm_expectation_and_variance {V₂ : Type*} [Fintype V₂]
    (c : V₂ → ℤ) (hc : ∀ v : V₂, |c v| ≤ 1) :
    let X : (V₂ → Bool) → ℝ := fun b ↦ ∑ v : V₂, if b v then (c v : ℝ) else 0
    MemLp X 2 (uniformBoolCubeMeasure V₂) ∧
      (uniformBoolCubeMeasure V₂)[X] = (∑ v : V₂, (c v : ℝ)) / 2 ∧
      Var[X; uniformBoolCubeMeasure V₂] ≤ (Fintype.card V₂ : ℝ) / 4 := by
  intro X
  let μ := uniformBoolCubeMeasure V₂
  let Y : V₂ → (V₂ → Bool) → ℝ := fun v b ↦ if b v then (c v : ℝ) else 0
  have hY_mem : ∀ v : V₂, MemLp (Y v) 2 μ := fun v ↦
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
      (integrable_uniformBoolCubeMeasure _)
  have hX_eq : X = ∑ v : V₂, Y v := by ext b; simp [X, Y]
  have hX_mem : MemLp X 2 μ := by rw [hX_eq]; simp
  have hY_int : ∀ v : V₂, μ[Y v] = (c v : ℝ) / 2 := fun v ↦ by
    change ∫ b, (if b v then (c v : ℝ) else 0) ∂μ = (c v : ℝ) / 2
    rw [integral_ite_eval_uniformBoolCubeMeasure]
    change (2 : ℝ)⁻¹ * ((c v : ℝ) + 0) = (c v : ℝ) / 2
    ring
  have hX_int : μ[X] = (∑ v : V₂, (c v : ℝ)) / 2 := by
    change ∫ b, ∑ v : V₂, Y v b ∂μ = _
    rw [integral_finsetSum Finset.univ (fun v _ ↦ (hY_mem v).integrable one_le_two)]
    simp_rw [hY_int, ← Finset.sum_div]
  have hY_var : ∀ v : V₂, Var[Y v; μ] ≤ 1 / 4 := fun v ↦ by
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hY_int v]
    have hconst : ∀ b : V₂ → Bool, (Y v b - (c v : ℝ) / 2) ^ 2 = (c v : ℝ) ^ 2 / 4 := fun b ↦ by
      rcases Bool.dichotomy (b v) with hb | hb <;> simp [Y, hb] <;> ring
    simp_rw [hconst]
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    have hcv : |(c v : ℝ)| ≤ 1 := by exact_mod_cast hc v
    obtain ⟨hlo, hhi⟩ := abs_le.mp hcv
    nlinarith
  have hY_ind : Set.Pairwise ((Finset.univ : Finset V₂) : Set V₂) (fun u v ↦ Y u ⟂ᵢ[μ] Y v) := by
    have hind : iIndepFun Y μ :=
      (iIndepFun_eval_uniformBoolCubeMeasure V₂).comp
        (fun v (t : Bool) ↦ if t then (c v : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
    exact fun u _ v _ huv ↦ hind.indepFun huv
  have hX_var : Var[X; μ] ≤ (Fintype.card V₂ : ℝ) / 4 := by
    rw [hX_eq, IndepFun.variance_sum (fun v _ ↦ hY_mem v) hY_ind]
    calc ∑ v : V₂, Var[Y v; μ]
        ≤ ∑ _v : V₂, (1 / 4 : ℝ) := Finset.sum_le_sum fun v _ ↦ hY_var v
      _ = (Fintype.card V₂ : ℝ) / 4 := by simp [div_eq_mul_inv]
  exact ⟨hX_mem, hX_int, hX_var⟩

private lemma prob_outside_window_le_one_sixteenth {V₂ : Type*} [Fintype V₂] [Nonempty V₂]
    (c : V₂ → ℤ) (hc : ∀ v : V₂, |c v| ≤ 1)
    (hsum : |∑ v : V₂, (c v : ℝ)| ≤ Real.sqrt (Fintype.card V₂))
    (Z : (V₂ → Bool) → ℤ) (hZ : ∀ b, Z b = ∑ v : V₂, if b v then c v else 0) :
    (uniformBoolCubeMeasure V₂).real
        {b : V₂ → Bool | ¬ (-3 * Real.sqrt (Fintype.card V₂) ≤ (Z b : ℝ) ∧
          (Z b : ℝ) ≤ 3 * Real.sqrt (Fintype.card V₂))} ≤ 1 / 16 := by
  let μ := uniformBoolCubeMeasure V₂
  let s : ℝ := Real.sqrt (Fintype.card V₂)
  let X : (V₂ → Bool) → ℝ := fun b ↦ ∑ v : V₂, if b v then (c v : ℝ) else 0
  obtain ⟨hX_mem, hX_int, hX_var⟩ := boolLinearForm_expectation_and_variance c hc
  have hn_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have h2s_pos : 0 < 2 * s := by positivity
  have hmean_abs : |μ[X]| ≤ s / 2 := by
    rw [hX_int, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hsum (by positivity)
  have hX_eq_Z : ∀ b : V₂ → Bool, X b = (Z b : ℝ) := fun b ↦ by
    rw [hZ b]
    push_cast
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases b v <;> simp
  have hsub : {b : V₂ → Bool | ¬ (-3 * s ≤ (Z b : ℝ) ∧ (Z b : ℝ) ≤ 3 * s)} ⊆
      {b : V₂ → Bool | 2 * s ≤ |X b - μ[X]|} := by
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    rw [hX_eq_Z b]
    have hmean_bounds := abs_le.mp hmean_abs
    rcases not_and_or.mp hb with hlo | hhi
    · push Not at hlo
      rw [abs_of_neg (by linarith)]
      linarith
    · push Not at hhi
      rw [abs_of_pos (by linarith)]
      linarith
  have hcheb := meas_ge_le_variance_div_sq hX_mem h2s_pos
  have hle_real : μ.real {b : V₂ → Bool | ¬ (-3 * s ≤ (Z b : ℝ) ∧ (Z b : ℝ) ≤ 3 * s)} ≤
      Var[X; μ] / (2 * s) ^ 2 :=
    (measureReal_mono hsub).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X μ) (sq_nonneg _))))
  refine hle_real.trans ?_
  have hs_sq : (2 * s) ^ 2 = 4 * (Fintype.card V₂ : ℝ) := by
    calc (2 * s) ^ 2 = 4 * s ^ 2 := by ring
      _ = 4 * (Fintype.card V₂ : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
  rw [hs_sq]
  calc Var[X; μ] / (4 * (Fintype.card V₂ : ℝ))
      ≤ ((Fintype.card V₂ : ℝ) / 4) / (4 * (Fintype.card V₂ : ℝ)) :=
        div_le_div_of_nonneg_right hX_var (by positivity)
    _ = 1 / 16 := by
        have hne : (Fintype.card V₂ : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
        norm_num

private lemma prob_card_good_lt_half_le_one_eighth {V₂ : Type*} [Fintype V₂]
    {m : ℕ} (hm : 1 ≤ m) (Bad : Fin m → Set (V₂ → Bool))
    (goodSet : (V₂ → Bool) → Finset (Fin m))
    (hgood : ∀ (b : V₂ → Bool) (j : Fin m), j ∈ goodSet b ↔ b ∉ Bad j)
    (hBad : ∀ j : Fin m, (uniformBoolCubeMeasure V₂).real (Bad j) ≤ 1 / 16) :
    (uniformBoolCubeMeasure V₂).real
        {b : V₂ → Bool | ((goodSet b).card : ℝ) < (m : ℝ) / 2} ≤
      1 / 8 := by
  classical
  let μ := uniformBoolCubeMeasure V₂
  let B : (V₂ → Bool) → Finset (Fin m) := fun b ↦ Finset.univ.filter fun j ↦ b ∈ Bad j
  let f : (V₂ → Bool) → ℝ := fun b ↦ ((B b).card : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_card : ∀ b : V₂ → Bool, (B b).card + (goodSet b).card = m := fun b ↦ by
    have hge : goodSet b = Finset.univ.filter fun j ↦ b ∉ Bad j := by
      ext j; simp [hgood]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun j ↦ b ∈ Bad j)
    simpa [B, hge] using this
  have hsub : {b : V₂ → Bool | ((goodSet b).card : ℝ) < (m : ℝ) / 2} ⊆
      {b : V₂ → Bool | (m : ℝ) / 2 ≤ f b} := by
    intro b hb
    simp only [Set.mem_ofPred_eq, f] at hb ⊢
    have htot : ((B b).card : ℝ) + ((goodSet b).card : ℝ) = (m : ℝ) := by
      exact_mod_cast hsum_card b
    linarith
  have hf_eq : ∀ b : V₂ → Bool, f b = ∑ j : Fin m, (Bad j).indicator (fun _ ↦ (1 : ℝ)) b := by
    intro b
    simp only [f, B, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : b ∈ Bad j <;> simp [Set.indicator, hj]
  have hf_int_le : ∫ b, f b ∂μ ≤ (m : ℝ) / 16 := by
    simp_rw [hf_eq]
    rw [integral_finsetSum Finset.univ
      (fun j _ ↦ integrable_uniformBoolCubeMeasure _)]
    calc ∑ j : Fin m, ∫ b, (Bad j).indicator (fun _ ↦ (1 : ℝ)) b ∂μ
        = ∑ j : Fin m, μ.real (Bad j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_indicator_const (1 : ℝ) .of_discrete, smul_eq_mul, mul_one]
      _ ≤ ∑ _j : Fin m, (1 / 16 : ℝ) := Finset.sum_le_sum fun j _ ↦ hBad j
      _ = (m : ℝ) / 16 := by simp [div_eq_mul_inv]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun b ↦ (Nat.cast_nonneg _ : 0 ≤ f b))
    (integrable_uniformBoolCubeMeasure f) ((m : ℝ) / 2)
  have hmeas_le : μ.real {b : V₂ → Bool | (m : ℝ) / 2 ≤ f b} ≤ 1 / 8 := by
    have h1 : ((m : ℝ) / 2) * μ.real {b : V₂ → Bool | (m : ℝ) / 2 ≤ f b} ≤ (m : ℝ) / 16 :=
      hmarkov.trans hf_int_le
    nlinarith
  exact (measureReal_mono hsub).trans hmeas_le

private def collisionGraph {V₂ : Type*} {m : ℕ} (Z : Fin m → (V₂ → Bool) → ℤ)
    (b : V₂ → Bool) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ Z i b = Z j b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma twice_card_edgeFinset_collisionGraph {V₂ : Type*} {m : ℕ}
    (Z : Fin m → (V₂ → Bool) → ℤ) (b : V₂ → Bool)
    [DecidableRel (collisionGraph Z b).Adj] :
    2 * ((collisionGraph Z b).edgeFinset.card : ℝ) =
      ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
        if Z p.1 b = Z p.2 b then (1 : ℝ) else 0 := by
  have hdeg : ∀ i : Fin m, (collisionGraph Z b).degree i =
      ∑ j : Fin m, if i ≠ j ∧ Z i b = Z j b then 1 else 0 := fun i ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hnb : (collisionGraph Z b).neighborFinset i =
        (Finset.univ : Finset (Fin m)).filter (fun j ↦ i ≠ j ∧ Z i b = Z j b) := by
      ext j
      rw [mem_neighborFinset, Finset.mem_filter]
      simp [collisionGraph]
    rw [hnb, Finset.card_filter]
  have hoff : (Finset.univ : Finset (Fin m)).offDiag =
      ((Finset.univ : Finset (Fin m)) ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2 := by
    ext p
    simp [Finset.mem_offDiag]
  have hnat : 2 * (collisionGraph Z b).edgeFinset.card =
      ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, if Z p.1 b = Z p.2 b then 1 else 0 := by
    rw [← sum_degrees_eq_twice_card_edges, hoff, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdeg i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i ≠ j <;> simp [hij]
  exact_mod_cast hnat

private lemma card_edgeFinset_induce_le {α : Type*} [Fintype α]
    (H : SimpleGraph α) (U : Finset α) [DecidableRel H.Adj]
    [DecidableRel (H.induce (U : Set α)).Adj] :
    (H.induce (U : Set α)).edgeFinset.card ≤ H.edgeFinset.card := by
  rw [edgeFinset_card, edgeFinset_card]
  exact Fintype.card_le_of_embedding (Embedding.induce (U : Set α)).mapEdgeSet

private lemma prob_twice_edges_collisionGraph_gt_le_one_eighth {V₂ : Type*}
    [Fintype V₂] [Nonempty V₂] {m : ℕ} (hm : m = ⌈Real.sqrt (Fintype.card V₂)⌉₊)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (Z : Fin m → (V₂ → Bool) → ℤ)
    [∀ b, DecidableRel (collisionGraph Z b).Adj]
    (hpair : ∀ i j : Fin m, i ≠ j →
      (uniformBoolCubeMeasure V₂).real {b : V₂ → Bool | Z i b = Z j b} ≤
        C₀ * (Fintype.card V₂ : ℝ) ^ (-(1 / 2 : ℝ))) :
    (uniformBoolCubeMeasure V₂).real
        {b : V₂ → Bool |
          16 * C₀ * (m : ℝ) < 2 * ((collisionGraph Z b).edgeFinset.card : ℝ)} ≤
      1 / 8 := by
  let μ := uniformBoolCubeMeasure V₂
  let s : ℝ := Real.sqrt (Fintype.card V₂)
  have hn_one : 1 ≤ Fintype.card V₂ := Fintype.card_pos
  have hs_one : 1 ≤ s := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ s := Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn_one)
  have hs_pos : 0 < s := by positivity
  have hm_pos : 1 ≤ m := by
    rw [hm]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs_pos).ne'
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_le_two_s : (m : ℝ) ≤ 2 * s := by
    have hlt : (m : ℝ) < s + 1 := by
      rw [hm]
      exact Nat.ceil_lt_add_one hs_pos.le
    linarith
  have hrpow : (Fintype.card V₂ : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / s := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, one_div]
  let Y : (V₂ → Bool) → ℝ := fun b ↦ 2 * ((collisionGraph Z b).edgeFinset.card : ℝ)
  have hY_int_le : ∫ b, Y b ∂μ ≤ 2 * C₀ * (m : ℝ) := by
    simp_rw [Y, twice_card_edgeFinset_collisionGraph]
    rw [integral_finsetSum _ (fun _ _ ↦ integrable_uniformBoolCubeMeasure _)]
    have hterm : ∀ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
        ∫ b, (if Z p.1 b = Z p.2 b then (1 : ℝ) else 0) ∂μ ≤ C₀ / s := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hind : (fun b : V₂ → Bool ↦ if Z p.1 b = Z p.2 b then (1 : ℝ) else 0) =
          {b : V₂ → Bool | Z p.1 b = Z p.2 b}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext b
        by_cases h : Z p.1 b = Z p.2 b <;> simp [Set.indicator, h]
      rw [hind, integral_indicator_const (1 : ℝ) .of_discrete, smul_eq_mul, mul_one]
      calc (uniformBoolCubeMeasure V₂).real {b : V₂ → Bool | Z p.1 b = Z p.2 b}
          ≤ C₀ * (Fintype.card V₂ : ℝ) ^ (-(1 / 2 : ℝ)) := hpair p.1 p.2 hne
        _ = C₀ / s := by rw [hrpow]; ring
    have hcard_off : (((Finset.univ : Finset (Fin m)).offDiag.card : ℝ)) ≤ (m : ℝ) ^ 2 := by
      have hsub_prod : (Finset.univ : Finset (Fin m)).offDiag ⊆ Finset.univ ×ˢ Finset.univ :=
        fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      have hnat : (Finset.univ : Finset (Fin m)).offDiag.card ≤ m * m := by
        calc (Finset.univ : Finset (Fin m)).offDiag.card
            ≤ ((Finset.univ : Finset (Fin m)) ×ˢ Finset.univ).card :=
              Finset.card_le_card hsub_prod
          _ = m * m := by simp
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hnat
    calc ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
            ∫ b, (if Z p.1 b = Z p.2 b then (1 : ℝ) else 0) ∂μ
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin m)).offDiag, (C₀ / s) := Finset.sum_le_sum hterm
      _ = ((Finset.univ : Finset (Fin m)).offDiag.card : ℝ) * (C₀ / s) := by simp
      _ ≤ (m : ℝ) ^ 2 * (C₀ / s) := mul_le_mul_of_nonneg_right hcard_off (by positivity)
      _ = C₀ * (m : ℝ) * ((m : ℝ) / s) := by ring
      _ ≤ C₀ * (m : ℝ) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rwa [div_le_iff₀ hs_pos]
      _ = 2 * C₀ * (m : ℝ) := by ring
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun b ↦ (by positivity : 0 ≤ Y b))
    (integrable_uniformBoolCubeMeasure Y) (16 * C₀ * (m : ℝ))
  have hsub : {b : V₂ → Bool | 16 * C₀ * (m : ℝ) < Y b} ⊆
      {b : V₂ → Bool | 16 * C₀ * (m : ℝ) ≤ Y b} := by
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    exact le_of_lt hb
  refine (measureReal_mono hsub).trans ?_
  have h1 : (16 * C₀ * (m : ℝ)) * μ.real {b : V₂ → Bool | 16 * C₀ * (m : ℝ) ≤ Y b} ≤
      2 * C₀ * (m : ℝ) := hmarkov.trans hY_int_le
  have hcm_pos : 0 < C₀ * (m : ℝ) := by positivity
  nlinarith

/-- Shared probabilistic and Turán bound for integer Boolean linear forms on the uniform Boolean
hypercube: given `m = ⌈√|V₂|⌉₊` linear forms `Z j b = ∑ v, (if b v then c j v else 0)` with
`|c j v| ≤ 1`, `|∑ v, c j v| ≤ √|V₂|`, and pairwise equality probabilities bounded by
`C₀ * |V₂| ^ (-1/2)`, any family of integer sets `A b` containing all in-window values
`Z j b ∈ [-3 * √|V₂|, 3 * √|V₂|]` has cardinality at least
`(1 / (2 * (32 * C₀ + 1))) * √|V₂|` with probability at least `3 / 4`. -/
theorem prob_distinct_window_values_le {V₂ : Type*} [Fintype V₂] [Nonempty V₂]
    {m : ℕ} (hm : m = ⌈Real.sqrt (Fintype.card V₂)⌉₊)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (c : Fin m → V₂ → ℤ) (hc : ∀ j v, |c j v| ≤ 1)
    (hsum : ∀ j, |∑ v : V₂, (c j v : ℝ)| ≤ Real.sqrt (Fintype.card V₂))
    (Z : Fin m → (V₂ → Bool) → ℤ)
    (hZ : ∀ j b, Z j b = ∑ v : V₂, if b v then c j v else 0)
    (hpair : ∀ i j : Fin m, i ≠ j →
      (uniformBoolCubeMeasure V₂).real {b : V₂ → Bool | Z i b = Z j b} ≤
        C₀ * (Fintype.card V₂ : ℝ) ^ (-(1 / 2 : ℝ)))
    (A : (V₂ → Bool) → Finset ℤ)
    (hA : ∀ (b : V₂ → Bool) (j : Fin m),
      -3 * Real.sqrt (Fintype.card V₂) ≤ (Z j b : ℝ) →
      (Z j b : ℝ) ≤ 3 * Real.sqrt (Fintype.card V₂) → Z j b ∈ A b) :
    (3 / 4 : ℝ) ≤ (uniformBoolCubeMeasure V₂).real
      {b : V₂ → Bool |
        (1 / (2 * (32 * C₀ + 1))) * Real.sqrt (Fintype.card V₂) ≤ ((A b).card : ℝ)} := by
  classical
  let s : ℝ := Real.sqrt (Fintype.card V₂)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hs_le_m : s ≤ (m : ℝ) := by rw [hm]; exact Nat.le_ceil s
  have hm_pos : 1 ≤ m := by
    rw [hm]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs_pos).ne'
  let Bad : Fin m → Set (V₂ → Bool) := fun j ↦
    {b : V₂ → Bool | ¬ (-3 * s ≤ (Z j b : ℝ) ∧ (Z j b : ℝ) ≤ 3 * s)}
  let goodSet : (V₂ → Bool) → Finset (Fin m) := fun b ↦
    Finset.univ.filter fun j ↦ b ∉ Bad j
  let E₁c : Set (V₂ → Bool) := {b : V₂ → Bool | ((goodSet b).card : ℝ) < (m : ℝ) / 2}
  let E₂c : Set (V₂ → Bool) :=
    {b : V₂ → Bool | 16 * C₀ * (m : ℝ) < 2 * ((collisionGraph Z b).edgeFinset.card : ℝ)}
  have hE₁c : (uniformBoolCubeMeasure V₂).real E₁c ≤ 1 / 8 :=
    prob_card_good_lt_half_le_one_eighth hm_pos Bad goodSet (fun b j ↦ by simp [goodSet])
      (fun j ↦ prob_outside_window_le_one_sixteenth (c j) (hc j) (hsum j) (Z j) (hZ j))
  have hE₂c : (uniformBoolCubeMeasure V₂).real E₂c ≤ 1 / 8 :=
    prob_twice_edges_collisionGraph_gt_le_one_eighth hm hC₀ Z hpair
  let Target : Set (V₂ → Bool) :=
    {b : V₂ → Bool | (1 / (2 * (32 * C₀ + 1))) * s ≤ ((A b).card : ℝ)}
  have hgood_sub : (E₁c ∪ E₂c)ᶜ ⊆ Target := by
    intro b hb
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, E₁c, E₂c, Set.mem_ofPred_eq,
      not_lt] at hb
    rcases hb with ⟨hU_card, hedges_le⟩
    let U : Finset (Fin m) := goodSet b
    let HU : SimpleGraph U := (collisionGraph Z b).induce (U : Set (Fin m))
    obtain ⟨I, hI_indep, hI_turan⟩ := exists_indepSet_turan HU
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
      have : (0 : ℝ) < (m : ℝ) / 2 := by
        have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        linarith
      exact this.trans_le hU_card
    have hHU_edges : 2 * (HU.edgeFinset.card : ℝ) ≤ 32 * C₀ * (U.card : ℝ) := by
      have hle : (HU.edgeFinset.card : ℝ) ≤ ((collisionGraph Z b).edgeFinset.card : ℝ) := by
        exact_mod_cast card_edgeFinset_induce_le (collisionGraph Z b) U
      have hm_le_two_U : (m : ℝ) ≤ 2 * (U.card : ℝ) := by linarith
      calc 2 * (HU.edgeFinset.card : ℝ)
          ≤ 2 * ((collisionGraph Z b).edgeFinset.card : ℝ) := by linarith
        _ ≤ 16 * C₀ * (m : ℝ) := hedges_le
        _ ≤ 16 * C₀ * (2 * (U.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_le_two_U (by positivity)
        _ = 32 * C₀ * (U.card : ℝ) := by ring
    have hturan_real :
        (U.card : ℝ) ^ 2 ≤ (2 * (HU.edgeFinset.card : ℝ) + (U.card : ℝ)) * (I.card : ℝ) := by
      have hcardU : Fintype.card U = U.card := Fintype.card_coe U
      have ht := hI_turan
      rw [hcardU] at ht
      exact_mod_cast ht
    have hU_le_I : (U.card : ℝ) ≤ (32 * C₀ + 1) * (I.card : ℝ) := by
      have hmul : (U.card : ℝ) * (U.card : ℝ) ≤
          ((32 * C₀ + 1) * (I.card : ℝ)) * (U.card : ℝ) := by
        calc (U.card : ℝ) * (U.card : ℝ)
            = (U.card : ℝ) ^ 2 := (sq _).symm
          _ ≤ (2 * (HU.edgeFinset.card : ℝ) + (U.card : ℝ)) * (I.card : ℝ) := hturan_real
          _ ≤ ((32 * C₀ + 1) * (U.card : ℝ)) * (I.card : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              linarith
          _ = ((32 * C₀ + 1) * (I.card : ℝ)) * (U.card : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul hU_pos
    have hinj : Set.InjOn (fun u : U ↦ Z u.1 b) (I : Set U) := by
      intro u hu v hv hZeq
      by_contra huv
      have hadj : HU.Adj u v := by
        change (collisionGraph Z b).Adj u.1 v.1
        exact ⟨Subtype.val_injective.ne huv, hZeq⟩
      exact hI_indep hu hv huv hadj
    have himg_sub : I.image (fun u : U ↦ Z u.1 b) ⊆ A b := by
      intro z hz
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
      have hu_good : b ∉ Bad u.1 := (Finset.mem_filter.mp u.2).2
      simp only [Bad, Set.mem_ofPred_eq, not_not] at hu_good
      exact hA b u.1 hu_good.1 hu_good.2
    have hI_le_A : I.card ≤ (A b).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg_sub
    have hI_le_A_real : (I.card : ℝ) ≤ ((A b).card : ℝ) := Nat.cast_le.mpr hI_le_A
    change (1 / (2 * (32 * C₀ + 1))) * s ≤ ((A b).card : ℝ)
    have hdenom_pos : 0 < 2 * (32 * C₀ + 1) := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hdenom_pos]
    calc s ≤ 2 * (U.card : ℝ) := by linarith
      _ ≤ 2 * ((32 * C₀ + 1) * (I.card : ℝ)) := by linarith
      _ ≤ 2 * ((32 * C₀ + 1) * ((A b).card : ℝ)) := by
          nlinarith
      _ = ((A b).card : ℝ) * (2 * (32 * C₀ + 1)) := by ring
  have hunion_le : (uniformBoolCubeMeasure V₂).real (E₁c ∪ E₂c) ≤ 1 / 4 := by
    calc (uniformBoolCubeMeasure V₂).real (E₁c ∪ E₂c)
        ≤ (uniformBoolCubeMeasure V₂).real E₁c +
            (uniformBoolCubeMeasure V₂).real E₂c := measureReal_union_le E₁c E₂c
      _ ≤ 1 / 8 + 1 / 8 := add_le_add hE₁c hE₂c
      _ = 1 / 4 := by norm_num
  have hcompl : 3 / 4 ≤ (uniformBoolCubeMeasure V₂).real (E₁c ∪ E₂c)ᶜ := by
    rw [probReal_compl_eq_one_sub .of_discrete]
    linarith
  exact hcompl.trans (measureReal_mono hgood_sub)

end SharedProbabilisticTuran

/-! ### 3. Degree Control for Pair-Stars and Pair-Matchings
(`\ref{lemma-good-star}` and `\ref{lemma-good-matching}`) -/

section MainLemmas

private noncomputable def degDiffCoeff {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (u w : V₁) (v : V₂) : ℤ := by
  classical
  exact (if G.Adj (Sum.inl u) (Sum.inr v) then 1 else 0) -
    (if G.Adj (Sum.inl w) (Sum.inr v) then 1 else 0)

private lemma abs_degDiffCoeff_le_one {V₁ V₂ : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (u w : V₁) (v : V₂) : |degDiffCoeff G u w v| ≤ 1 := by
  classical
  dsimp [degDiffCoeff]
  split_ifs <;> norm_num

private lemma bipDegDiff_boolToFinset_eq_int_sum {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (b : V₂ → Bool) (u w : V₁) :
    bipDegDiff G (boolToFinset b) u w =
      ∑ v : V₂, if b v then degDiffCoeff G u w v else 0 := by
  classical
  rw [← @Int.cast_inj ℝ, bipDegDiff_boolToFinset_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases b v <;> simp [degDiffCoeff]

private lemma sum_degDiffCoeff_eq {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (u w : V₁) :
    (∑ v : V₂, (degDiffCoeff G u w v : ℝ)) =
      (bipDeg G Finset.univ u : ℝ) - (bipDeg G Finset.univ w : ℝ) := by
  classical
  have huniv : boolToFinset (fun _ : V₂ ↦ true) = Finset.univ := by ext v; simp
  have h := bipDegDiff_boolToFinset_eq_sum G (fun _ : V₂ ↦ true) u w
  rw [huniv, bipDegDiff_def] at h
  push_cast at h
  rw [h]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [degDiffCoeff]

/-- For every `ε > 0`, there exists `δ > 0` such that for any finite bipartite vertex types
`V₁` and `V₂`, graph `G` on `V₁ ⊕ V₂`, and `ε`-pair-star `P` of size `k ≥ √|V₂|`, a uniformly
random subset `W = boolToFinset b ⊆ V₂` yields at least `δ * √|V₂|` distinct degree differences
in `pairStarWindow G P W` with probability at least `3 / 4`. -/
theorem lemma_good_star {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
      (G : SimpleGraph (V₁ ⊕ V₂)) {k : ℕ},
      Real.sqrt (Fintype.card V₂) ≤ (k : ℝ) →
      ∀ P : PairStar G ε k,
      (3 / 4 : ℝ) ≤ (uniformBoolCubeMeasure V₂).real
        {b : V₂ → Bool |
          δ * Real.sqrt (Fintype.card V₂) ≤
            ((pairStarWindow G P (boolToFinset b)).card : ℝ)} := by
  obtain ⟨C₀, hC₀, hprob⟩ := small_prob_same_degree_pair hε
  refine ⟨1 / (2 * (32 * C₀ + 1)), by positivity, fun {V₁ V₂} _ _ G {k} hk P ↦ ?_⟩
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V₂) with hn0 | hn_pos
  · have huniv :
        {b : V₂ → Bool |
          (1 / (2 * (32 * C₀ + 1))) * Real.sqrt (Fintype.card V₂) ≤
            ((pairStarWindow G P (boolToFinset b)).card : ℝ)} = Set.univ := by
      ext b; simp [hn0]
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
    norm_num
  · have : Nonempty V₂ := Fintype.card_pos_iff.mp hn_pos
    let m : ℕ := ⌈Real.sqrt (Fintype.card V₂)⌉₊
    have hm_le_k : m ≤ k := Nat.ceil_le.mpr hk
    let P' : PairStar G ε m := P.take hm_le_k
    have hcard_leaves : Fintype.card (Fin m) = Fintype.card P'.leaves := by
      rw [Fintype.card_fin, Fintype.card_coe, P'.card_leaves]
    let e : Fin m ≃ P'.leaves := Fintype.equivOfCardEq hcard_leaves
    let c : Fin m → V₂ → ℤ := fun j v ↦ degDiffCoeff G (e j).1 P'.root v
    let Z : Fin m → (V₂ → Bool) → ℤ := fun j b ↦
      (bipDeg G (boolToFinset b) (e j).1 : ℤ) - (bipDeg G (boolToFinset b) P'.root : ℤ)
    refine prob_distinct_window_values_le rfl hC₀ c
      (fun j v ↦ abs_degDiffCoeff_le_one G (e j).1 P'.root v)
      (fun j ↦ ?_) Z (fun j b ↦ ?_) (fun i j hij ↦ ?_)
      (fun b ↦ pairStarWindow G P (boolToFinset b)) (fun b j hlo hhi ↦ ?_)
    · rw [sum_degDiffCoeff_eq]; exact P'.deg_diff_le (e j).1 (e j).2
    · dsimp only [Z, c]; rw [← bipDegDiff_def]
      exact bipDegDiff_boolToFinset_eq_int_sum G b (e j).1 P'.root
    · have hne : (e i).1 ≠ (e j).1 := Subtype.val_injective.ne (e.injective.ne hij)
      have hdiv := P'.div_ge (e i).1 (e j).1 (Or.inr (e i).2) (Or.inr (e j).2) hne
      have hev : {b : V₂ → Bool | Z i b = Z j b} =
          {b : V₂ → Bool |
            bipDeg G (boolToFinset b) (e i).1 = bipDeg G (boolToFinset b) (e j).1} := by
        ext b; simp [Z]
      rw [hev]
      exact hprob G (e i).1 (e j).1 hdiv
    · refine pairStarWindow_take_subset G P hm_le_k (boolToFinset b) ?_
      rw [mem_pairStarWindow]
      exact ⟨⟨(e j).1, (e j).2, rfl⟩, hlo, hhi⟩

/-- For every `ε > 0`, there exists `δ > 0` such that for any finite bipartite vertex types
`V₁` and `V₂`, graph `G` on `V₁ ⊕ V₂`, and `ε`-pair-matching `P` of size `k ≥ √|V₂|`, a uniformly
random subset `W = boolToFinset b ⊆ V₂` yields at least `δ * √|V₂|` distinct pair degree
differences in `pairMatchingWindow G P W` with probability at least `3 / 4`. -/
theorem lemma_good_matching {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
      (G : SimpleGraph (V₁ ⊕ V₂)) {k : ℕ},
      Real.sqrt (Fintype.card V₂) ≤ (k : ℝ) →
      ∀ P : PairMatching G ε k,
      (3 / 4 : ℝ) ≤ (uniformBoolCubeMeasure V₂).real
        {b : V₂ → Bool |
          δ * Real.sqrt (Fintype.card V₂) ≤
            ((pairMatchingWindow G P (boolToFinset b)).card : ℝ)} := by
  obtain ⟨C₀, hC₀, hprob⟩ := small_prob_same_degree_orderedPair hε
  refine ⟨1 / (2 * (32 * C₀ + 1)), by positivity, fun {V₁ V₂} _ _ G {k} hk P ↦ ?_⟩
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V₂) with hn0 | hn_pos
  · have huniv :
        {b : V₂ → Bool |
          (1 / (2 * (32 * C₀ + 1))) * Real.sqrt (Fintype.card V₂) ≤
            ((pairMatchingWindow G P (boolToFinset b)).card : ℝ)} = Set.univ := by
      ext b; simp [hn0]
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
    norm_num
  · have : Nonempty V₂ := Fintype.card_pos_iff.mp hn_pos
    let m : ℕ := ⌈Real.sqrt (Fintype.card V₂)⌉₊
    have hm_le_k : m ≤ k := Nat.ceil_le.mpr hk
    let P' : PairMatching G ε m := P.take hm_le_k
    let c : Fin m → V₂ → ℤ := fun j v ↦ degDiffCoeff G (P'.pairs j).1 (P'.pairs j).2 v
    let Z : Fin m → (V₂ → Bool) → ℤ := fun j b ↦
      bipDegDiff G (boolToFinset b) (P'.pairs j).1 (P'.pairs j).2
    refine prob_distinct_window_values_le rfl hC₀ c
      (fun j v ↦ abs_degDiffCoeff_le_one G (P'.pairs j).1 (P'.pairs j).2 v)
      (fun j ↦ ?_) Z
      (fun j b ↦ bipDegDiff_boolToFinset_eq_int_sum G b (P'.pairs j).1 (P'.pairs j).2)
      (fun i j hij ↦ ?_)
      (fun b ↦ pairMatchingWindow G P (boolToFinset b)) (fun b j hlo hhi ↦ ?_)
    · rw [sum_degDiffCoeff_eq]
      have hdiff_eq : (bipDeg G Finset.univ (P'.pairs j).1 : ℝ) -
          (bipDeg G Finset.univ (P'.pairs j).2 : ℝ) =
          (bipDegDiff G Finset.univ (P'.pairs j).1 (P'.pairs j).2 : ℝ) := by
        rw [bipDegDiff_def]; push_cast; rfl
      have hnn : (0 : ℝ) ≤ (bipDegDiff G Finset.univ (P'.pairs j).1 (P'.pairs j).2 : ℝ) := by
        exact_mod_cast bipDegDiff_nonneg_of_isOrderedPair (P'.ordered j)
      rw [hdiff_eq, abs_of_nonneg hnn]
      exact P'.degDiff_le j
    · obtain ⟨h1, h2⟩ := P'.divb_sdiff_card_ge hij
      exact hprob G (P'.pairs i).1 (P'.pairs i).2 (P'.pairs j).1 (P'.pairs j).2
        (P'.ordered i) h1 h2
    · refine pairMatchingWindow_take_subset G P hm_le_k (boolToFinset b) ?_
      rw [mem_pairMatchingWindow]
      exact ⟨⟨j, rfl⟩, hlo, hhi⟩

end MainLemmas

end Papers.arxiv_2207_12874
