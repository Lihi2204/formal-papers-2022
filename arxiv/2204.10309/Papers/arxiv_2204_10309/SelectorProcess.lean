module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyoung Park, Huy Tuan Pham, "On a
   conjecture of Talagrand on selector processes and a consequence on positive empirical
   processes", arXiv:2204.10309, https://arxiv.org/abs/2204.10309. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10309.SelectorCovering
public import Papers.arxiv_2204_10309.UniformSubsampling

/-!
# Positive Selector Processes and Talagrand's Selector Process Conjecture

This module completes the proof of Talagrand's selector process conjecture and its weighted
non-$p$-small reformulation for Sections 1 and 2.1 of Jinyoung Park and Huy Tuan Pham, *On a
conjecture of Talagrand on selector processes and a consequence on positive empirical processes*
(`main.tex`), inside `namespace Papers.arxiv_2204_10309` without
`[DecidableEq X]` assumptions in public signatures:

1. **Weighted non-$p$-small selector expectation lower bounds**: chaining
   `Papers.arxiv_2204_10309.selector_clamped_uniformSubset_expectation_ge` with
   `Papers.arxiv_2204_10309`.
   `one_div_four_mul_integral_uniformSubsetMeasure_min_le_integral_setBernoulli` yields
   `Papers.arxiv_2204_10309.selector_setBernoulli_inter_expectation_ge_of_not_isPSmall`,
   `Papers.arxiv_2204_10309.selector_setBernoulli_expectation_ge_of_not_isPSmall`, and
   `Papers.arxiv_2204_10309.exists_const_selector_setBernoulli_expectation_ge` with
   $L' = 16 \cdot 10^{26}$ across all $0 < p \le 1$.
2. **Positivity characterization**: `Papers.arxiv_2204_10309.integral_selector_sSup_pos_iff`
   characterizes strict positivity of the expected selector supremum under `setBer(Set.univ, p)`
   ($p > 0$) by $\exists \boldsymbol{\lambda} \in \Lambda,\; \exists i \in X,\; 0 < \lambda_i$.
3. **Talagrand's selector process theorem (`<` and `≤` excursion sets)**: quantitative constant
   reductions `Papers.arxiv_2204_10309.isPSmall_selector_strict_excursion_of_expectation_ge` and
   `Papers.arxiv_2204_10309.isPSmall_selector_excursion_of_expectation_ge`, instantiated to the
   unconditional strict bound `Papers.arxiv_2204_10309.isPSmall_selector_strict_excursion`
   ($L \ge 16 \cdot 10^{26}$), the repaired real weak bound
   `Papers.arxiv_2204_10309.isPSmall_selector_excursion` ($L \ge 33 \cdot 10^{26}$ under $0 < E$),
   the finite-index specialization
   `Papers.arxiv_2204_10309.isPSmall_selector_excursion_of_finite`,
   the extended-real `ℝ≥0∞` `lintegral` `iSup` bound
   `Papers.arxiv_2204_10309.isPSmall_selector_excursion_ennreal` ($0 < E < \top$), and existential
   constant theorems `Papers.arxiv_2204_10309.exists_const_isPSmall_selector_strict_excursion`,
   `Papers.arxiv_2204_10309.exists_const_isPSmall_selector_excursion`, and
   `Papers.arxiv_2204_10309.exists_const_isPSmall_selector_excursion_ennreal`.
4. **Talagrand's equivalence and `[Nontrivial]` witnesses**: reverse reductions
   `Papers.arxiv_2204_10309.selector_setBernoulli_inter_expectation_ge_of_isPSmall_excursion` and
   `Papers.arxiv_2204_10309.selector_setBernoulli_expectation_ge_of_isPSmall_excursion` with
   identical constant $L$, the bidirectional equivalence
   `Papers.arxiv_2204_10309.exists_const_isPSmall_selector_excursion_iff`, and concrete
   `[Nontrivial]` witnesses on `Fin 2`.

## Main results

- `Papers.arxiv_2204_10309.selector_setBernoulli_inter_expectation_ge_of_not_isPSmall`,
  `Papers.arxiv_2204_10309.selector_setBernoulli_expectation_ge_of_not_isPSmall`,
  `Papers.arxiv_2204_10309.exists_const_selector_setBernoulli_expectation_ge`.
- `Papers.arxiv_2204_10309.integral_selector_sSup_pos_iff`.
- `Papers.arxiv_2204_10309.isPSmall_selector_strict_excursion_of_expectation_ge`,
  `Papers.arxiv_2204_10309.isPSmall_selector_excursion_of_expectation_ge`,
  `Papers.arxiv_2204_10309.isPSmall_selector_strict_excursion`,
  `Papers.arxiv_2204_10309.exists_const_isPSmall_selector_strict_excursion`,
  `Papers.arxiv_2204_10309.isPSmall_selector_excursion`,
  `Papers.arxiv_2204_10309.isPSmall_selector_excursion_of_finite`,
  `Papers.arxiv_2204_10309.exists_const_isPSmall_selector_excursion`,
  `Papers.arxiv_2204_10309.isPSmall_selector_excursion_ennreal`,
  `Papers.arxiv_2204_10309.exists_const_isPSmall_selector_excursion_ennreal`.
- `Papers.arxiv_2204_10309.selector_setBernoulli_inter_expectation_ge_of_isPSmall_excursion`,
  `Papers.arxiv_2204_10309.selector_setBernoulli_expectation_ge_of_isPSmall_excursion`,
  `Papers.arxiv_2204_10309.exists_const_isPSmall_selector_excursion_iff`.
- `Papers.arxiv_2204_10309.selector_setBernoulli_expectation_ge_pair_singletons_fin_two`,
  `Papers.arxiv_2204_10309.isPSmall_selector_excursion_pair_basis_fin_two`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`lines 260–266`):
  `Papers.arxiv_2204_10309.integral_selector_sSup_pos_iff`,
  `Papers.arxiv_2204_10309.isPSmall_selector_strict_excursion`,
  `Papers.arxiv_2204_10309.exists_const_isPSmall_selector_strict_excursion`,
  `Papers.arxiv_2204_10309.isPSmall_selector_excursion`,
  `Papers.arxiv_2204_10309.isPSmall_selector_excursion_of_finite`,
  `Papers.arxiv_2204_10309.exists_const_isPSmall_selector_excursion`,
  `Papers.arxiv_2204_10309.isPSmall_selector_excursion_ennreal`,
  `Papers.arxiv_2204_10309.exists_const_isPSmall_selector_excursion_ennreal`.
- Section 1 & Section 2.1 (`lines 314–319, 372–386`, `\eqref{wt.lb'}`,
  `\eqref{aim'}`):
  `Papers.arxiv_2204_10309.selector_setBernoulli_inter_expectation_ge_of_not_isPSmall`,
  `Papers.arxiv_2204_10309.selector_setBernoulli_expectation_ge_of_not_isPSmall`,
  `Papers.arxiv_2204_10309.exists_const_selector_setBernoulli_expectation_ge`.
- Section 1 & Section 2.1 (`lines 312, 351–370`, `\eqref{6.9}`, `\eqref{6.10}`):
  `Papers.arxiv_2204_10309.isPSmall_selector_strict_excursion_of_expectation_ge`,
  `Papers.arxiv_2204_10309.isPSmall_selector_excursion_of_expectation_ge`,
  `Papers.arxiv_2204_10309.selector_setBernoulli_inter_expectation_ge_of_isPSmall_excursion`,
  `Papers.arxiv_2204_10309.selector_setBernoulli_expectation_ge_of_isPSmall_excursion`,
  `Papers.arxiv_2204_10309.exists_const_isPSmall_selector_excursion_iff`.

## Formalization notes

- In Theorem 1.2 (`main.tex:260–266`), the weak-inequality excursion set omits
  $0 < \mathbb{E} \sup_{\boldsymbol{\lambda} \in \Lambda} \sum_{i \in X_p} \lambda_i < \infty$
  (refuted without these guards in `Papers.arxiv_2204_10309.Counterexamples`). We prove both the
  repaired `≤` bounds (`Papers.arxiv_2204_10309.isPSmall_selector_excursion` under pointwise
  `BddAbove` and $0 < E$, and `Papers.arxiv_2204_10309.isPSmall_selector_excursion_ennreal` in
  `ℝ≥0∞` under $0 < E < \top$), and the unconditional `<` bound
  `Papers.arxiv_2204_10309.isPSmall_selector_strict_excursion` under pointwise `BddAbove` alone,
  across all $0 < p \le 1$.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_10309

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal ProbabilityTheory unitInterval

/-! ### 1. Weighted Non-$p$-Small Selector Expectation Lower Bounds -/

section WeightedNonPSmall

private lemma integral_sSup_inter_le_integral_sSup {X : Type*} [Fintype X] (p : unitInterval)
    {ℱ : Set (Set X)} {lam : Set X → X → ℝ} (hℱ_ne : ℱ.Nonempty)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i) :
    ∫ A, sSup ((fun S ↦ ∑ i : X, (S ∩ A).indicator (lam S) i) '' ℱ) ∂setBer(Set.univ, p) ≤
      ∫ A, sSup ((fun S ↦ ∑ i : X, A.indicator (lam S) i) '' ℱ) ∂setBer(Set.univ, p) := by
  refine integral_mono Integrable.of_finite Integrable.of_finite fun A ↦ csSup_le (hℱ_ne.image _) ?_
  rintro _ ⟨S, hS, rfl⟩
  have hle : ∑ i : X, (S ∩ A).indicator (lam S) i ≤ ∑ i : X, A.indicator (lam S) i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ S ∩ A
    · simp [hi, hi.2]
    · rw [Set.indicator_of_notMem hi]; exact Set.indicator_nonneg (fun j _ ↦ hlam_nn S hS j) i
  exact hle.trans (le_csSup (Set.toFinite _).bddAbove ⟨S, hS, rfl⟩)

/-- For any finite type $X$, parameter $p \in (0, 1]$, constant $L' \ge 16 \cdot 10^{26}$, and
non-$p$-small family $\mathcal{F} \subseteq \mathcal{P}(X)$ equipped with weights
$\lambda^S : X \to \mathbb{R}$ nonnegative on $S$ ($\lambda^S(i) \ge 0$ for all $i \in S$)
satisfying $\sum_{i \in S} \lambda^S(i) \ge 1$ for every $S \in \mathcal{F}$, the expected supremum
of $\sum_{i \in S \cap A} \lambda^S(i)$ under `setBer(Set.univ, p)` is at least $1 / L'$. -/
theorem selector_setBernoulli_inter_expectation_ge_of_not_isPSmall {X : Type*} [Fintype X]
    {p : unitInterval} {L' : ℝ} {ℱ : Set (Set X)} {lam : Set X → X → ℝ}
    (hL' : 16 * (10 : ℝ) ^ 26 ≤ L') (hp : 0 < (p : ℝ)) (hnot_small : ¬ IsPSmall (p : ℝ) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) :
    1 / L' ≤
      ∫ A, sSup ((fun S ↦ ∑ i : X, (S ∩ A).indicator (lam S) i) '' ℱ) ∂setBer(Set.univ, p) := by
  have hempty : ∅ ∉ ℱ := fun h0 ↦ by have h := hlam_lb ∅ h0; simp at h; linarith
  have hnp := one_half_lt_card_mul_of_not_isPSmall hempty hnot_small
  let K : ℝ := 2 * (10 : ℝ) ^ 16
  have hunif := selector_clamped_uniformSubset_expectation_ge
    (le_rfl : 2 * (10 : ℝ) ^ 16 ≤ K) hp hnot_small hlam_nn hlam_lb
  rw [min_comm] at hunif
  calc 1 / L'
      ≤ 1 / (16 * (10 : ℝ) ^ 26) := one_div_le_one_div_of_le (by positivity) hL'
    _ = (1 / (4 * K)) * ((1 / 2 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)) := by norm_num [K]
    _ ≤ (1 / (4 * K)) *
          ∫ W, sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ)
            ∂uniformSubsetMeasure X (min ⌊K * (Fintype.card X : ℝ) * (p : ℝ)⌋₊ (Fintype.card X)) :=
        mul_le_mul_of_nonneg_left hunif (by positivity)
    _ ≤ ∫ A, sSup ((fun S ↦ ∑ i : X, (S ∩ A).indicator (lam S) i) '' ℱ) ∂setBer(Set.univ, p) :=
        one_div_four_mul_integral_uniformSubsetMeasure_min_le_integral_setBernoulli
          (by norm_num [K]) hlam_nn hnp

/-- For any finite type $X$, parameter $p \in (0, 1]$, constant $L' \ge 16 \cdot 10^{26}$, and
non-$p$-small family $\mathcal{F} \subseteq \mathcal{P}(X)$ equipped with nonnegative weights
$\lambda^S : X \to \mathbb{R}$ satisfying $\sum_{i \in S} \lambda^S(i) \ge 1$ for every
$S \in \mathcal{F}$, the expected supremum of $\sum_{i \in A} \lambda^S(i)$ under
`setBer(Set.univ, p)` is at least $1 / L'$. -/
theorem selector_setBernoulli_expectation_ge_of_not_isPSmall {X : Type*} [Fintype X]
    {p : unitInterval} {L' : ℝ} {ℱ : Set (Set X)} {lam : Set X → X → ℝ}
    (hL' : 16 * (10 : ℝ) ^ 26 ≤ L') (hp : 0 < (p : ℝ)) (hnot_small : ¬ IsPSmall (p : ℝ) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) :
    1 / L' ≤ ∫ A, sSup ((fun S ↦ ∑ i : X, A.indicator (lam S) i) '' ℱ) ∂setBer(Set.univ, p) := by
  have hℱ_ne : ℱ.Nonempty := by
    by_contra hne; exact hnot_small (Set.not_nonempty_iff_eq_empty.mp hne ▸ isPSmall_empty (p : ℝ))
  exact (selector_setBernoulli_inter_expectation_ge_of_not_isPSmall
    hL' hp hnot_small (fun S hS i _ ↦ hlam_nn S hS i) hlam_lb).trans
    (integral_sSup_inter_le_integral_sSup p hℱ_ne hlam_nn)

/-- Universal-constant lower bound for weighted non-$p$-small set families: there exists $L' > 0$
such that for every finite type $X$, parameter $p \in (0, 1]$, and non-$p$-small family
$\mathcal{F} \subseteq \mathcal{P}(X)$ carrying nonnegative weights of sum at least $1$ on each
$S \in \mathcal{F}$, the expected supremum of $\sum_{i \in A} \lambda^S(i)$ under
`setBer(Set.univ, p)` is at least $1 / L'$. -/
theorem exists_const_selector_setBernoulli_expectation_ge :
    ∃ L' > (0 : ℝ), ∀ (X : Type*) [Fintype X] (p : unitInterval)
      (ℱ : Set (Set X)) (lam : Set X → X → ℝ),
      0 < (p : ℝ) → ¬ IsPSmall (p : ℝ) ℱ → (∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i) →
      (∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) →
      1 / L' ≤ ∫ A, sSup ((fun S ↦ ∑ i : X, A.indicator (lam S) i) '' ℱ) ∂setBer(Set.univ, p) :=
  ⟨16 * (10 : ℝ) ^ 26, by positivity, fun _ _ _ _ _ hp hns hnn hlb ↦
    selector_setBernoulli_expectation_ge_of_not_isPSmall le_rfl hp hns hnn hlb⟩

end WeightedNonPSmall

/-! ### 2. Positivity Characterization for Selector Process Expectations -/

section SelectorPositivity

private lemma selector_sSup_nonneg {X : Type*} [Fintype X] {Λ : Set (X → ℝ)}
    (hΛ : Λ.Nonempty) (hnn : ∀ lam ∈ Λ, ∀ i, 0 ≤ lam i)
    (hbdd : ∀ S : Set X, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ))
    (S : Set X) :
    0 ≤ sSup ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ) := by
  obtain ⟨lam₀, hlam₀⟩ := hΛ
  exact (Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun j _ ↦ hnn lam₀ hlam₀ j) i).trans
    (le_csSup (hbdd S) ⟨lam₀, hlam₀, rfl⟩)

private lemma mul_selector_sSup_univ_le_integral {X : Type*} [Fintype X] (p : unitInterval)
    {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty) (hnn : ∀ lam ∈ Λ, ∀ i, 0 ≤ lam i)
    (hbdd : ∀ S : Set X, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)) :
    (p : ℝ) ^ Fintype.card X *
        sSup ((fun lam : X → ℝ ↦ ∑ i : X, (Set.univ : Set X).indicator lam i) '' Λ) ≤
      ∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ) ∂setBer(Set.univ, p) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  have hsingle := Finset.single_le_sum
    (f := fun A : Set X ↦ (setBer((Set.univ : Set X), p)).real {A} *
      sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ))
    (fun A _ ↦ mul_nonneg measureReal_nonneg (selector_sSup_nonneg hΛ hnn hbdd A))
    (Finset.mem_univ (Set.univ : Set X))
  have huniv : (setBer((Set.univ : Set X), p)).real {(Set.univ : Set X)} =
      (p : ℝ) ^ Fintype.card X := by
    rw [setBernoulli_univ_real_singleton]; simp [Set.ncard_univ, Nat.card_eq_fintype_card]
  rwa [huniv] at hsingle

/-- For any finite type $X$, parameter $p \in (0, 1]$, and nonempty pointwise-bounded collection
$\Lambda \subseteq (X \to \mathbb{R})$ of nonnegative weight vectors, the expected selector
supremum under `setBer(Set.univ, p)` is strictly positive if and only if some vector in $\Lambda$
has at least one strictly positive coordinate. -/
theorem integral_selector_sSup_pos_iff {X : Type*} [Fintype X] {p : unitInterval}
    {Λ : Set (X → ℝ)} (hp : 0 < (p : ℝ)) (hΛ : Λ.Nonempty) (hnn : ∀ lam ∈ Λ, ∀ i, 0 ≤ lam i)
    (hbdd : ∀ S : Set X, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)) :
    0 < (∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ) ∂setBer(Set.univ, p)) ↔
      ∃ lam ∈ Λ, ∃ i : X, 0 < lam i := by
  refine ⟨fun hpos ↦ ?_, fun ⟨lam₀, hlam₀, i₀, hi₀⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    obtain ⟨lam₁, hlam₁⟩ := hΛ
    have hzero : ∀ lam ∈ Λ, ∀ i : X, lam i = 0 :=
      fun lam hlam i ↦ le_antisymm (hno lam hlam i) (hnn lam hlam i)
    have hsSup : ∀ A : Set X,
        sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ) = 0 := fun A ↦ by
      have himg : ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ) = {0} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨lam, hlam, hy⟩ ↦ hy ▸ Finset.sum_eq_zero fun i _ ↦ by simp [hzero lam hlam i],
          fun hy ↦ ⟨lam₁, hlam₁, hy ▸ Finset.sum_eq_zero fun i _ ↦ by simp [hzero lam₁ hlam₁ i]⟩⟩
      rw [himg, csSup_singleton]
    simp_rw [hsSup] at hpos
    simp at hpos
  · have hsum_pos : 0 < ∑ i : X, (Set.univ : Set X).indicator lam₀ i := by
      simpa using lt_of_lt_of_le hi₀
        (Finset.single_le_sum (f := lam₀) (fun i _ ↦ hnn lam₀ hlam₀ i) (Finset.mem_univ i₀))
    have hsSup_pos := lt_of_lt_of_le hsum_pos (le_csSup (hbdd Set.univ) ⟨lam₀, hlam₀, rfl⟩)
    exact lt_of_lt_of_le (mul_pos (pow_pos hp (Fintype.card X)) hsSup_pos)
      (mul_selector_sSup_univ_le_integral p hΛ hnn hbdd)

end SelectorPositivity

/-! ### 3. Talagrand's Selector Process Theorem (`<` and `≤` Excursion Bounds) -/

section SelectorExcursion

/-- Quantitative reduction from weighted non-$p$-small lower bounds to strict selector excursion
$p$-smallness: if on $(X, p)$ every non-$p$-small family carrying nonnegative weights of sum at
least $1$ has expected selector supremum at least $1 / L'$ ($L' > 0$), then for every $L \ge L'$
and every nonempty pointwise-bounded nonnegative family $\Lambda \subseteq (X \to \mathbb{R})$, the
strict excursion family $\{S \subseteq X \mid L E < \sup_{\boldsymbol{\lambda} \in \Lambda}
\sum_{i \in S} \lambda_i\}$ is $p$-small. -/
theorem isPSmall_selector_strict_excursion_of_expectation_ge {X : Type*} [Fintype X]
    {p : unitInterval} {L' L : ℝ} (hL'_pos : 0 < L') (hL : L' ≤ L)
    (hexp_ge : ∀ (ℱ : Set (Set X)) (lam : Set X → X → ℝ),
      ¬ IsPSmall (p : ℝ) ℱ → (∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i) →
      (∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) →
      1 / L' ≤ ∫ A, sSup ((fun S ↦ ∑ i : X, A.indicator (lam S) i) '' ℱ) ∂setBer(Set.univ, p))
    {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty) (hnn : ∀ lam ∈ Λ, ∀ i, 0 ≤ lam i)
    (hbdd : ∀ S : Set X, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)) :
    IsPSmall (p : ℝ) {S : Set X |
      L * (∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ) ∂setBer(Set.univ, p)) <
        sSup ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)} := by
  classical
  set E : ℝ := ∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ) ∂setBer(Set.univ, p)
  set 𝒢 : Set (Set X) := {S : Set X |
    L * E < sSup ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)}
  have hL_pos : 0 < L := lt_of_lt_of_le hL'_pos hL
  have hE_nn : 0 ≤ E := integral_nonneg fun A ↦ selector_sSup_nonneg hΛ hnn hbdd A
  by_contra hnot_small
  have h𝒢_ne : 𝒢.Nonempty := by
    by_contra hne; exact hnot_small (Set.not_nonempty_iff_eq_empty.mp hne ▸ isPSmall_empty (p : ℝ))
  have hex_wit : ∀ S ∈ 𝒢, ∃ τ ∈ Λ, L * E < ∑ i : X, S.indicator τ i := fun S hS ↦ by
    obtain ⟨_, ⟨τ, hτ, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (hΛ.image _) (Set.mem_ofPred_eq.mp hS)
    exact ⟨τ, hτ, hgt⟩
  choose τ hτ_mem hτ_gt using fun S (hS : S ∈ 𝒢) ↦ hex_wit S hS
  let 𝒢fin : Finset (Set X) := (Set.toFinite 𝒢).toFinset
  have h𝒢fin_ne : 𝒢fin.Nonempty := (Set.Finite.toFinset_nonempty (Set.toFinite 𝒢)).mpr h𝒢_ne
  let τExt : Set X → X → ℝ := fun S ↦ if hS : S ∈ 𝒢 then τ S hS else 0
  let c : ℝ := 𝒢fin.inf' h𝒢fin_ne (fun S ↦ ∑ i : X, S.indicator (τExt S) i)
  have hLE_lt_c : L * E < c := by
    rw [Finset.lt_inf'_iff]
    intro S hSfin
    have hS : S ∈ 𝒢 := (Set.Finite.mem_toFinset (Set.toFinite 𝒢)).mp hSfin
    simpa [τExt, hS] using hτ_gt S hS
  have hc_pos : 0 < c := lt_of_le_of_lt (mul_nonneg hL_pos.le hE_nn) hLE_lt_c
  have hc_le : ∀ S ∈ 𝒢, c ≤ ∑ i : X, S.indicator (τExt S) i := fun S hS ↦
    Finset.inf'_le (fun S' ↦ ∑ i : X, S'.indicator (τExt S') i)
      ((Set.Finite.mem_toFinset (Set.toFinite 𝒢)).mpr hS)
  let lamG : Set X → X → ℝ := fun S i ↦ c⁻¹ * S.indicator (τExt S) i
  have hlamG_nn : ∀ S ∈ 𝒢, ∀ i : X, 0 ≤ lamG S i := fun S hS i ↦
    mul_nonneg (inv_nonneg.mpr hc_pos.le) (Set.indicator_nonneg (fun j _ ↦ by
      simpa [τExt, hS] using hnn (τ S hS) (hτ_mem S hS) j) i)
  have hlamG_lb : ∀ S ∈ 𝒢, 1 ≤ ∑ i : X, S.indicator (lamG S) i := fun S hS ↦ by
    have hsum : ∑ i : X, S.indicator (lamG S) i = c⁻¹ * ∑ i : X, S.indicator (τExt S) i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [lamG, hi]
    rw [hsum, le_inv_mul_iff₀ hc_pos, mul_one]; exact hc_le S hS
  have hlb := hexp_ge 𝒢 lamG hnot_small hlamG_nn hlamG_lb
  have hub : ∫ A, sSup ((fun S ↦ ∑ i : X, A.indicator (lamG S) i) '' 𝒢) ∂setBer(Set.univ, p) ≤
      c⁻¹ * E := by
    rw [← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun A ↦
      csSup_le (h𝒢_ne.image _) ?_
    rintro _ ⟨S, hS, rfl⟩
    have hpt : ∑ i : X, A.indicator (lamG S) i ≤ c⁻¹ * ∑ i : X, A.indicator (τ S hS) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hiA : i ∈ A
      · by_cases hiS : i ∈ S
        · simp [lamG, τExt, hS, hiA, hiS]
        · simp only [lamG, Set.indicator_of_mem hiA, Set.indicator_of_notMem hiS, mul_zero]
          exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (hnn (τ S hS) (hτ_mem S hS) i)
      · simp [hiA]
    exact hpt.trans (mul_le_mul_of_nonneg_left
      (le_csSup (hbdd A) ⟨τ S hS, hτ_mem S hS, rfl⟩) (inv_nonneg.mpr hc_pos.le))
  have hc_le_EL' : 1 * c ≤ E * L' :=
    (div_le_div_iff₀ hL'_pos hc_pos).mp ((hlb.trans hub).trans_eq (inv_mul_eq_div c E))
  nlinarith

/-- Quantitative reduction from weighted non-$p$-small lower bounds to weak-inequality selector
excursion $p$-smallness: if on $(X, p)$ every non-$p$-small family carrying nonnegative weights of
sum at least $1$ has expected selector supremum at least $1 / L'$ ($L' > 0$), then for every
$L > L'$ and every nonempty pointwise-bounded nonnegative family
$\Lambda \subseteq (X \to \mathbb{R})$ with strictly positive expected supremum $E > 0$, the
excursion family $\{S \subseteq X \mid L E \le \sup_{\boldsymbol{\lambda} \in \Lambda}
\sum_{i \in S} \lambda_i\}$ is $p$-small. -/
theorem isPSmall_selector_excursion_of_expectation_ge {X : Type*} [Fintype X]
    {p : unitInterval} {L' L : ℝ} (hL'_pos : 0 < L') (hL : L' < L)
    (hexp_ge : ∀ (ℱ : Set (Set X)) (lam : Set X → X → ℝ),
      ¬ IsPSmall (p : ℝ) ℱ → (∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i) →
      (∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) →
      1 / L' ≤ ∫ A, sSup ((fun S ↦ ∑ i : X, A.indicator (lam S) i) '' ℱ) ∂setBer(Set.univ, p))
    {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty) (hnn : ∀ lam ∈ Λ, ∀ i, 0 ≤ lam i)
    (hbdd : ∀ S : Set X, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ))
    (hE_pos : 0 < ∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ)
      ∂setBer(Set.univ, p)) :
    IsPSmall (p : ℝ) {S : Set X |
      L * (∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ) ∂setBer(Set.univ, p)) ≤
        sSup ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)} := by
  let M : ℝ := (L' + L) / 2
  refine (isPSmall_selector_strict_excursion_of_expectation_ge (L := M)
    hL'_pos (by dsimp [M]; linarith) hexp_ge hΛ hnn hbdd).mono fun S hS ↦ ?_
  exact (mul_lt_mul_of_pos_right (by dsimp [M]; linarith : M < L) hE_pos).trans_le hS

/-- Unconditional strict-inequality selector excursion theorem: for any finite type $X$, parameter
$p \in (0, 1]$, constant $L \ge 16 \cdot 10^{26}$, and nonempty pointwise-bounded collection
$\Lambda \subseteq (X \to \mathbb{R})$ of nonnegative weight vectors, the strict upper excursion
family $\{S \subseteq X \mid L E < \sup_{\boldsymbol{\lambda} \in \Lambda}
\sum_{i \in S} \lambda_i\}$ is $p$-small (without requiring $0 < E$). -/
theorem isPSmall_selector_strict_excursion {X : Type*} [Fintype X] {p : unitInterval} {L : ℝ}
    {Λ : Set (X → ℝ)} (hL : 16 * (10 : ℝ) ^ 26 ≤ L) (hp : 0 < (p : ℝ))
    (hΛ : Λ.Nonempty) (hnn : ∀ lam ∈ Λ, ∀ i, 0 ≤ lam i)
    (hbdd : ∀ S : Set X, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)) :
    IsPSmall (p : ℝ) {S : Set X |
      L * (∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ) ∂setBer(Set.univ, p)) <
        sSup ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)} :=
  isPSmall_selector_strict_excursion_of_expectation_ge (by positivity) hL
    (fun _ _ hns hnn' hlb ↦
      selector_setBernoulli_expectation_ge_of_not_isPSmall le_rfl hp hns hnn' hlb) hΛ hnn hbdd

/-- Existential-constant strict-inequality selector excursion theorem across all finite types $X$,
parameters $p \in (0, 1]$, and nonempty pointwise-bounded nonnegative families $\Lambda$. -/
theorem exists_const_isPSmall_selector_strict_excursion :
    ∃ L > (0 : ℝ), ∀ (X : Type*) [Fintype X] (p : unitInterval) (Λ : Set (X → ℝ)),
      0 < (p : ℝ) → Λ.Nonempty → (∀ lam ∈ Λ, ∀ i, 0 ≤ lam i) →
      (∀ S : Set X, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)) →
      IsPSmall (p : ℝ) {S : Set X |
        L * (∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ)
          ∂setBer(Set.univ, p)) < sSup ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)} :=
  ⟨16 * (10 : ℝ) ^ 26, by positivity, fun _ _ _ _ hp hΛ hnn hbdd ↦
    isPSmall_selector_strict_excursion le_rfl hp hΛ hnn hbdd⟩

/-- Positive selector process excursion theorem with explicit constant $L \ge 33 \cdot 10^{26}$:
for any finite type $X$, parameter $p \in (0, 1]$, and nonempty pointwise-bounded collection
$\Lambda \subseteq (X \to \mathbb{R})$ of nonnegative weight vectors whose expected selector
supremum $E$ under `setBer(Set.univ, p)` is strictly positive, the upper excursion family
$\{S \subseteq X \mid L E \le \sup_{\boldsymbol{\lambda} \in \Lambda} \sum_{i \in S} \lambda_i\}$
is $p$-small. -/
theorem isPSmall_selector_excursion {X : Type*} [Fintype X] {p : unitInterval} {L : ℝ}
    {Λ : Set (X → ℝ)} (hL : 33 * (10 : ℝ) ^ 26 ≤ L) (hp : 0 < (p : ℝ))
    (hΛ : Λ.Nonempty) (hnn : ∀ lam ∈ Λ, ∀ i, 0 ≤ lam i)
    (hbdd : ∀ S : Set X, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ))
    (hE_pos : 0 < ∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ)
      ∂setBer(Set.univ, p)) :
    IsPSmall (p : ℝ) {S : Set X |
      L * (∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ) ∂setBer(Set.univ, p)) ≤
        sSup ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)} :=
  isPSmall_selector_excursion_of_expectation_ge (L' := 16 * (10 : ℝ) ^ 26) (by positivity)
    (by linarith) (fun _ _ hns hnn' hlb ↦
      selector_setBernoulli_expectation_ge_of_not_isPSmall le_rfl hp hns hnn' hlb)
    hΛ hnn hbdd hE_pos

/-- Finite-family specialization of `isPSmall_selector_excursion`: for any finite collection
$\Lambda \subseteq (X \to \mathbb{R})$ of nonnegative weight vectors containing at least one
strictly positive coordinate entry, $p \in (0, 1]$, and $L \ge 33 \cdot 10^{26}$, the upper
excursion family is $p$-small. -/
theorem isPSmall_selector_excursion_of_finite {X : Type*} [Fintype X] {p : unitInterval} {L : ℝ}
    {Λ : Set (X → ℝ)} (hL : 33 * (10 : ℝ) ^ 26 ≤ L) (hp : 0 < (p : ℝ))
    (hfin : Λ.Finite) (hnn : ∀ lam ∈ Λ, ∀ i, 0 ≤ lam i) (hex : ∃ lam ∈ Λ, ∃ i : X, 0 < lam i) :
    IsPSmall (p : ℝ) {S : Set X |
      L * (∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ) ∂setBer(Set.univ, p)) ≤
        sSup ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)} := by
  rcases hex with ⟨lam₀, hlam₀, i₀, hi₀⟩
  have hΛ : Λ.Nonempty := ⟨lam₀, hlam₀⟩
  have hbdd : ∀ S : Set X, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ) :=
    fun S ↦ (hfin.image _).bddAbove
  exact isPSmall_selector_excursion hL hp hΛ hnn hbdd
    ((integral_selector_sSup_pos_iff hp hΛ hnn hbdd).mpr ⟨lam₀, hlam₀, i₀, hi₀⟩)

/-- Universal-constant selector excursion theorem: there exists $L > 0$ such that for every finite
type $X$, parameter $p \in (0, 1]$, and nonempty pointwise-bounded collection
$\Lambda \subseteq (X \to \mathbb{R})$ of nonnegative weight vectors with strictly positive
expected selector supremum under `setBer(Set.univ, p)`, the upper excursion family is $p$-small. -/
theorem exists_const_isPSmall_selector_excursion :
    ∃ L > (0 : ℝ), ∀ (X : Type*) [Fintype X] (p : unitInterval) (Λ : Set (X → ℝ)),
      0 < (p : ℝ) → Λ.Nonempty → (∀ lam ∈ Λ, ∀ i, 0 ≤ lam i) →
      (∀ S : Set X, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)) →
      0 < (∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ) ∂setBer(Set.univ, p)) →
      IsPSmall (p : ℝ) {S : Set X |
        L * (∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ)
          ∂setBer(Set.univ, p)) ≤ sSup ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)} :=
  ⟨33 * (10 : ℝ) ^ 26, by positivity, fun _ _ _ _ hp hΛ hnn hbdd hE ↦
    isPSmall_selector_excursion le_rfl hp hΛ hnn hbdd hE⟩

/-- Extended-real `ℝ≥0∞` positive selector process excursion theorem (`L ≥ 33 · 10^26`): for any
finite type $X$, parameter $p \in (0, 1]$, and nonempty family $\Lambda \subseteq (X \to
\mathbb{R})$
of nonnegative weight vectors whose extended-real `lintegral` `iSup` expectation
$E = \int^- \sup_{\boldsymbol{\lambda} \in \Lambda} \mathrm{ofReal}(\sum_{i \in X_p} \lambda_i)$
satisfies $0 < E < \top$, the upper excursion family
$\{S \subseteq X \mid \mathrm{ofReal}(L) \cdot E \le \sup_{\boldsymbol{\lambda} \in \Lambda}
\mathrm{ofReal}(\sum_{i \in S} \lambda_i)\}$ is $p$-small. -/
theorem isPSmall_selector_excursion_ennreal {X : Type*} [Fintype X] {p : unitInterval} {L : ℝ}
    {Λ : Set (X → ℝ)} (hL : 33 * (10 : ℝ) ^ 26 ≤ L) (hp : 0 < (p : ℝ))
    (hΛ : Λ.Nonempty) (hnn : ∀ lam ∈ Λ, ∀ i, 0 ≤ lam i)
    (hE_pos : 0 < ∫⁻ A, (⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : X, A.indicator lam i))
      ∂setBer(Set.univ, p))
    (hE_top : (∫⁻ A, (⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : X, A.indicator lam i))
      ∂setBer(Set.univ, p)) ≠ ⊤) :
    IsPSmall (p : ℝ) {S : Set X |
      ENNReal.ofReal L *
        (∫⁻ A, (⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : X, A.indicator lam i)) ∂setBer(Set.univ, p)) ≤
        ⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : X, S.indicator lam i)} := by
  classical
  let Φ : Set X → ℝ≥0∞ := fun S ↦ ⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : X, S.indicator lam i)
  have hΦ_mono : ∀ S : Set X, Φ S ≤ Φ Set.univ := fun S ↦
    iSup₂_le fun lam hlam ↦ le_trans (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ ↦ by
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, hnn lam hlam i])) (le_biSup (fun μ ↦ ENNReal.ofReal (∑ i : X,
          (Set.univ : Set X).indicator μ i)) hlam)
  have huniv_meas_ne : setBer((Set.univ : Set X), p) {(Set.univ : Set X)} ≠ 0 := by
    have heq : ({(Set.univ : Set X)} : Set (Set X)) =
        {S : Set X | ((Finset.univ : Finset X) : Set X) ⊆ S} := by
      ext S
      simp [Set.univ_subset_iff]
    rw [heq, setBernoulli_subset_finset (u := (Set.univ : Set X)) p
      (Set.subset_univ ((Finset.univ : Finset X) : Set X))]
    have hp_ne : unitInterval.toNNReal p ≠ 0 := fun h0 ↦ by
      have hval : ((unitInterval.toNNReal p : ℝ≥0) : ℝ) = 0 := by rw [h0]; rfl
      rw [unitInterval.coe_toNNReal] at hval
      linarith
    exact pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hp_ne)
  have hΦ_univ_ne_top : Φ Set.univ ≠ ⊤ := by
    intro htop
    apply hE_top
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞)
        = Φ Set.univ * setBer((Set.univ : Set X), p) {(Set.univ : Set X)} := by
          rw [htop, ENNReal.top_mul huniv_meas_ne]
      _ ≤ ∑ A : Set X, Φ A * setBer((Set.univ : Set X), p) {A} :=
          Finset.single_le_sum (f := fun A : Set X ↦ Φ A * setBer((Set.univ : Set X), p) {A})
            (fun _ _ ↦ bot_le) (Finset.mem_univ (Set.univ : Set X))
      _ = ∫⁻ A, Φ A ∂setBer(Set.univ, p) := (lintegral_fintype Φ).symm
  have hΦ_ne_top : ∀ S : Set X, Φ S ≠ ⊤ :=
    fun S ↦ ne_top_of_le_ne_top hΦ_univ_ne_top (hΦ_mono S)
  have hbdd : ∀ S : Set X, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ) := by
    intro S
    obtain ⟨b, hb_lt, hb_le⟩ := iSup_lt_iff.mp (lt_top_iff_ne_top.mpr (hΦ_ne_top S))
    refine ⟨b.toReal, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    have hle_b : ENNReal.ofReal (∑ i : X, S.indicator lam i) ≤ b :=
      (le_iSup (fun _ : lam ∈ Λ ↦ ENNReal.ofReal (∑ i : X, S.indicator lam i)) hlam).trans
        (hb_le lam)
    exact (ENNReal.ofReal_le_iff_le_toReal hb_lt.ne).mp hle_b
  have hΦ_eq_ofReal : ∀ S : Set X,
      Φ S = ENNReal.ofReal (sSup ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)) := by
    intro S
    apply le_antisymm
    · refine iSup₂_le fun lam hlam ↦ ?_
      exact ENNReal.ofReal_le_ofReal (le_csSup (hbdd S) ⟨lam, hlam, rfl⟩)
    · rw [ENNReal.ofReal_le_iff_le_toReal (hΦ_ne_top S)]
      refine csSup_le (hΛ.image _) ?_
      rintro _ ⟨lam, hlam, rfl⟩
      rw [← ENNReal.ofReal_le_iff_le_toReal (hΦ_ne_top S)]
      exact le_biSup (fun μ ↦ ENNReal.ofReal (∑ i : X, S.indicator μ i)) hlam
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hlint_eq : (∫⁻ A, Φ A ∂setBer(Set.univ, p)) = ENNReal.ofReal
      (∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ) ∂setBer(Set.univ, p)) := by
    have hΦ_fun : Φ = fun A ↦
        ENNReal.ofReal (sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ)) :=
      funext hΦ_eq_ofReal
    rw [hΦ_fun]
    exact (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Filter.Eventually.of_forall fun A ↦ selector_sSup_nonneg hΛ hnn hbdd A)).symm
  have hE_real_pos :
      0 < ∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ)
        ∂setBer(Set.univ, p) := by
    change 0 < ∫⁻ A, Φ A ∂setBer(Set.univ, p) at hE_pos
    rwa [hlint_eq, ENNReal.ofReal_pos] at hE_pos
  refine (isPSmall_selector_excursion hL hp hΛ hnn hbdd hE_real_pos).mono fun S hS ↦ ?_
  change ENNReal.ofReal L * ∫⁻ A, Φ A ∂setBer(Set.univ, p) ≤ Φ S at hS
  rw [hlint_eq, hΦ_eq_ofReal S, ← ENNReal.ofReal_mul hL_pos.le,
    ENNReal.ofReal_le_ofReal_iff (selector_sSup_nonneg hΛ hnn hbdd S)] at hS
  exact hS

/-- Universal-constant extended-real `ℝ≥0∞` selector excursion theorem across all finite types
$X$, parameters $p \in (0, 1]$, and nonempty nonnegative collections $\Lambda \subseteq
(X \to \mathbb{R})$ with $0 < E < \top$. -/
theorem exists_const_isPSmall_selector_excursion_ennreal :
    ∃ L > (0 : ℝ), ∀ (X : Type*) [Fintype X] (p : unitInterval) (Λ : Set (X → ℝ)),
      0 < (p : ℝ) → Λ.Nonempty → (∀ lam ∈ Λ, ∀ i, 0 ≤ lam i) →
      0 < (∫⁻ A, (⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : X, A.indicator lam i))
        ∂setBer(Set.univ, p)) →
      (∫⁻ A, (⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : X, A.indicator lam i))
        ∂setBer(Set.univ, p)) ≠ ⊤ →
      IsPSmall (p : ℝ) {S : Set X |
        ENNReal.ofReal L *
          (∫⁻ A, (⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : X, A.indicator lam i))
            ∂setBer(Set.univ, p)) ≤
          ⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : X, S.indicator lam i)} :=
  ⟨33 * (10 : ℝ) ^ 26, by positivity, fun _ _ _ _ hp hΛ hnn hE_pos hE_top ↦
    isPSmall_selector_excursion_ennreal le_rfl hp hΛ hnn hE_pos hE_top⟩

end SelectorExcursion

/-! ### 4. Equivalence Between Excursion $p$-Smallness and Non-$p$-Small Lower Bounds -/

section TalagrandEquivalence

/-- Reverse reduction from selector excursion $p$-smallness to the intersection-weighted
non-$p$-small lower bound with identical constant $L > 0$: if on $(X, p)$ with $p > 0$ every finite
nonempty nonnegative family $\Lambda$ with strictly positive expected selector supremum has a
$p$-small $L$-excursion set, then every non-$p$-small family $\mathcal{F} \subseteq \mathcal{P}(X)$
carrying nonnegative weights of sum at least $1$ satisfies
$1 / L \le \mathbb{E} \sup_{S \in \mathcal{F}} \sum_{i \in S \cap X_p} \lambda^S(i)$. -/
theorem selector_setBernoulli_inter_expectation_ge_of_isPSmall_excursion {X : Type*} [Fintype X]
    {p : unitInterval} {L : ℝ} (hp : 0 < (p : ℝ)) (hL : 0 < L)
    (hexcursion : ∀ Λ : Set (X → ℝ), Λ.Nonempty → Λ.Finite → (∀ μ ∈ Λ, ∀ i, 0 ≤ μ i) →
      0 < (∫ A, sSup ((fun μ : X → ℝ ↦ ∑ i : X, A.indicator μ i) '' Λ) ∂setBer(Set.univ, p)) →
      IsPSmall (p : ℝ) {Y : Set X |
        L * (∫ A, sSup ((fun μ : X → ℝ ↦ ∑ i : X, A.indicator μ i) '' Λ) ∂setBer(Set.univ, p)) ≤
          sSup ((fun μ : X → ℝ ↦ ∑ i : X, Y.indicator μ i) '' Λ)})
    {ℱ : Set (Set X)} {lam : Set X → X → ℝ} (hnot_small : ¬ IsPSmall (p : ℝ) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) :
    1 / L ≤
      ∫ A, sSup ((fun S ↦ ∑ i : X, (S ∩ A).indicator (lam S) i) '' ℱ) ∂setBer(Set.univ, p) := by
  have hℱ_ne : ℱ.Nonempty := by
    by_contra hne; exact hnot_small (Set.not_nonempty_iff_eq_empty.mp hne ▸ isPSmall_empty (p : ℝ))
  let Λ : Set (X → ℝ) := (fun S : Set X ↦ S.indicator (lam S)) '' ℱ
  have hΛ_ne : Λ.Nonempty := hℱ_ne.image _
  have hΛ_fin : Λ.Finite := (Set.toFinite ℱ).image _
  have hΛ_nn : ∀ μ ∈ Λ, ∀ i : X, 0 ≤ μ i := by
    rintro _ ⟨S, hS, rfl⟩ i; exact Set.indicator_nonneg (fun j _ ↦ hlam_nn S hS j) i
  have hΛ_bdd : ∀ Y : Set X, BddAbove ((fun μ : X → ℝ ↦ ∑ i : X, Y.indicator μ i) '' Λ) :=
    fun Y ↦ (hΛ_fin.image _).bddAbove
  have himg_eq : ∀ Y : Set X,
      ((fun μ : X → ℝ ↦ ∑ i : X, Y.indicator μ i) '' Λ) =
        ((fun S : Set X ↦ ∑ i : X, (S ∩ Y).indicator (lam S) i) '' ℱ) := fun Y ↦ by
    rw [Set.image_image]
    refine Set.image_congr fun S _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiY : i ∈ Y <;> by_cases hiS : i ∈ S <;> simp [hiY, hiS]
  obtain ⟨S₀, hS₀⟩ := hℱ_ne
  have hex_pos : ∃ μ ∈ Λ, ∃ i : X, 0 < μ i := by
    have hpos : 0 < ∑ i : X, S₀.indicator (lam S₀) i :=
      lt_of_lt_of_le zero_lt_one (hlam_lb S₀ hS₀)
    obtain ⟨i₀, -, hi₀⟩ := (Finset.sum_pos_iff_of_nonneg fun i _ ↦
      Set.indicator_nonneg (fun j _ ↦ hlam_nn S₀ hS₀ j) i).mp hpos
    exact ⟨S₀.indicator (lam S₀), ⟨S₀, hS₀, rfl⟩, i₀, hi₀⟩
  have hsmall := hexcursion Λ hΛ_ne hΛ_fin hΛ_nn
    ((integral_selector_sSup_pos_iff hp hΛ_ne hΛ_nn hΛ_bdd).mpr hex_pos)
  simp_rw [himg_eq] at hsmall
  by_contra hlt
  push Not at hlt
  have hLE_lt_one : L * (∫ A, sSup ((fun S ↦ ∑ i : X, (S ∩ A).indicator (lam S) i) '' ℱ)
      ∂setBer(Set.univ, p)) < 1 := by
    have hmul := mul_lt_mul_of_pos_left hlt hL
    rwa [mul_one_div_cancel hL.ne'] at hmul
  refine hnot_small (hsmall.mono fun S hS ↦ hLE_lt_one.le.trans ?_)
  exact (hlam_lb S hS).trans (le_csSup (Set.toFinite _).bddAbove ⟨S, hS, by simp⟩)

/-- Reverse reduction from selector excursion $p$-smallness to the full-sum non-$p$-small lower
bound with identical constant $L > 0$: under the hypotheses of
`selector_setBernoulli_inter_expectation_ge_of_isPSmall_excursion`, every non-$p$-small family
$\mathcal{F}$ with nonnegative weights of sum at least $1$ satisfies
$1 / L \le \mathbb{E} \sup_{S \in \mathcal{F}} \sum_{i \in X_p} \lambda^S(i)$. -/
theorem selector_setBernoulli_expectation_ge_of_isPSmall_excursion {X : Type*} [Fintype X]
    {p : unitInterval} {L : ℝ} (hp : 0 < (p : ℝ)) (hL : 0 < L)
    (hexcursion : ∀ Λ : Set (X → ℝ), Λ.Nonempty → Λ.Finite → (∀ μ ∈ Λ, ∀ i, 0 ≤ μ i) →
      0 < (∫ A, sSup ((fun μ : X → ℝ ↦ ∑ i : X, A.indicator μ i) '' Λ) ∂setBer(Set.univ, p)) →
      IsPSmall (p : ℝ) {Y : Set X |
        L * (∫ A, sSup ((fun μ : X → ℝ ↦ ∑ i : X, A.indicator μ i) '' Λ) ∂setBer(Set.univ, p)) ≤
          sSup ((fun μ : X → ℝ ↦ ∑ i : X, Y.indicator μ i) '' Λ)})
    {ℱ : Set (Set X)} {lam : Set X → X → ℝ} (hnot_small : ¬ IsPSmall (p : ℝ) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) :
    1 / L ≤ ∫ A, sSup ((fun S ↦ ∑ i : X, A.indicator (lam S) i) '' ℱ) ∂setBer(Set.univ, p) := by
  have hℱ_ne : ℱ.Nonempty := by
    by_contra hne; exact hnot_small (Set.not_nonempty_iff_eq_empty.mp hne ▸ isPSmall_empty (p : ℝ))
  exact (selector_setBernoulli_inter_expectation_ge_of_isPSmall_excursion
    hp hL hexcursion hnot_small hlam_nn hlam_lb).trans
    (integral_sSup_inter_le_integral_sSup p hℱ_ne hlam_nn)

universe u in
/-- Elementary equivalence between the universal-constant positive selector excursion principle and
the universal-constant weighted non-$p$-small expectation lower-bound principle across all finite
types $X : \mathrm{Type}\;u$ and parameters $p \in (0, 1]$, proved purely by mutual constant
reductions ($L' := L$ forward and $L := L' + 1$ backward). -/
theorem exists_const_isPSmall_selector_excursion_iff :
    (∃ L > (0 : ℝ), ∀ (X : Type u) [Fintype X] (p : unitInterval) (Λ : Set (X → ℝ)),
      0 < (p : ℝ) → Λ.Nonempty → (∀ lam ∈ Λ, ∀ i, 0 ≤ lam i) →
      (∀ S : Set X, BddAbove ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)) →
      0 < (∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ) ∂setBer(Set.univ, p)) →
      IsPSmall (p : ℝ) {S : Set X |
        L * (∫ A, sSup ((fun lam : X → ℝ ↦ ∑ i : X, A.indicator lam i) '' Λ)
          ∂setBer(Set.univ, p)) ≤ sSup ((fun lam : X → ℝ ↦ ∑ i : X, S.indicator lam i) '' Λ)}) ↔
    (∃ L' > (0 : ℝ), ∀ (X : Type u) [Fintype X] (p : unitInterval)
      (ℱ : Set (Set X)) (lam : Set X → X → ℝ),
      0 < (p : ℝ) → ¬ IsPSmall (p : ℝ) ℱ → (∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i) →
      (∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) →
      1 / L' ≤ ∫ A, sSup ((fun S ↦ ∑ i : X, A.indicator (lam S) i) '' ℱ) ∂setBer(Set.univ, p)) :=
  ⟨fun ⟨L, hL, hall⟩ ↦ ⟨L, hL, fun X _ p ℱ lam hp hns hnn hlb ↦
      selector_setBernoulli_expectation_ge_of_isPSmall_excursion hp hL
        (fun Λ hne hfin hμ hE ↦ hall X p Λ hp hne hμ (fun Y ↦ (hfin.image _).bddAbove) hE)
        hns hnn hlb⟩,
   fun ⟨L', hL', hall⟩ ↦ ⟨L' + 1, by linarith, fun X _ p Λ hp hΛ hnn hbdd hE ↦
      isPSmall_selector_excursion_of_expectation_ge hL' (by linarith)
        (fun ℱ lam hns hnn' hlb ↦ hall X p ℱ lam hp hns hnn' hlb) hΛ hnn hbdd hE⟩⟩

end TalagrandEquivalence

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 2` verifying joint satisfiability of all hypotheses of
`selector_setBernoulli_expectation_ge_of_not_isPSmall` for $\mathcal{F} = \{\{0\}, \{1\}\}$ at
$p = 1 / 2$ and $L' = 16 \cdot 10^{26}$. -/
theorem selector_setBernoulli_expectation_ge_pair_singletons_fin_two :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let L' : ℝ := 16 * (10 : ℝ) ^ 26
    let ℱ : Set (Set (Fin 2)) := {{(0 : Fin 2)}, {(1 : Fin 2)}}
    let lam : Set (Fin 2) → Fin 2 → ℝ := fun _ _ ↦ 1
    (16 * (10 : ℝ) ^ 26 ≤ L' ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ ¬ IsPSmall (p : ℝ) ℱ ∧
      (∀ S ∈ ℱ, ∀ i : Fin 2, 0 ≤ lam S i) ∧ (∀ S ∈ ℱ, 1 ≤ ∑ i : Fin 2, S.indicator (lam S) i)) ∧
    1 / L' ≤
      ∫ A, sSup ((fun S ↦ ∑ i : Fin 2, A.indicator (lam S) i) '' ℱ) ∂setBer(Set.univ, p) := by
  dsimp only
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hL' : 16 * (10 : ℝ) ^ 26 ≤ (16 * (10 : ℝ) ^ 26 : ℝ) := le_rfl
  have hp : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  have hns : ¬ IsPSmall (p : ℝ) ({{(0 : Fin 2)}, {(1 : Fin 2)}} : Set (Set (Fin 2))) := by
    simpa [p] using not_isPSmall_pair_singletons_one_half
  have hnn : ∀ S ∈ ({{(0 : Fin 2)}, {(1 : Fin 2)}} : Set (Set (Fin 2))),
      ∀ i : Fin 2, (0 : ℝ) ≤ 1 := fun _ _ _ ↦ zero_le_one
  have hlb : ∀ S ∈ ({{(0 : Fin 2)}, {(1 : Fin 2)}} : Set (Set (Fin 2))),
      (1 : ℝ) ≤ ∑ i : Fin 2, S.indicator (fun _ ↦ (1 : ℝ)) i := by
    rintro S (rfl | rfl) <;> rw [Fin.sum_univ_two] <;> norm_num
  exact ⟨⟨hL', hp, hp1, hns, hnn, hlb⟩,
    selector_setBernoulli_expectation_ge_of_not_isPSmall hL' hp hns hnn hlb⟩

/-- Concrete `[Nontrivial]` witness on `Fin 2` verifying joint satisfiability of all hypotheses of
`isPSmall_selector_excursion` for the coordinate-basis family $\Lambda = \{(1, 0), (0, 1)\}$ at
$p = 1 / 2$ and $L = 33 \cdot 10^{26}$, concluding $p$-smallness of the upper excursion set. -/
theorem isPSmall_selector_excursion_pair_basis_fin_two :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let L : ℝ := 33 * (10 : ℝ) ^ 26
    let Λ : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    (33 * (10 : ℝ) ^ 26 ≤ L ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ Λ.Nonempty ∧
      (∀ lam ∈ Λ, ∀ i : Fin 2, 0 ≤ lam i) ∧
      (∀ S : Set (Fin 2),
        BddAbove ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, S.indicator lam i) '' Λ)) ∧
      0 < (∫ A : Set (Fin 2), sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, A.indicator lam i) '' Λ)
        ∂setBer(Set.univ, p))) ∧
    IsPSmall (p : ℝ) {S : Set (Fin 2) |
      L * (∫ A : Set (Fin 2), sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, A.indicator lam i) '' Λ)
        ∂setBer(Set.univ, p)) ≤
        sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, S.indicator lam i) '' Λ)} := by
  dsimp only
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let Λ : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
  have hL : 33 * (10 : ℝ) ^ 26 ≤ (33 * (10 : ℝ) ^ 26 : ℝ) := le_rfl
  have hp : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  have hΛ : Λ.Nonempty := ⟨![1, 0], Or.inl rfl⟩
  have hfin : Λ.Finite := (Set.finite_singleton _).insert _
  have hnn : ∀ lam ∈ Λ, ∀ i : Fin 2, 0 ≤ lam i := by
    rintro lam (rfl | rfl) i <;> fin_cases i <;> norm_num
  have hbdd : ∀ S : Set (Fin 2),
      BddAbove ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, S.indicator lam i) '' Λ) :=
    fun S ↦ (hfin.image _).bddAbove
  have hE : 0 < (∫ A : Set (Fin 2),
      sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, A.indicator lam i) '' Λ) ∂setBer(Set.univ, p)) :=
    (integral_selector_sSup_pos_iff hp hΛ hnn hbdd).mpr ⟨![1, 0], Or.inl rfl, 0, by norm_num⟩
  exact ⟨⟨hL, hp, hp1, hΛ, hnn, hbdd, hE⟩, isPSmall_selector_excursion hL hp hΛ hnn hbdd hE⟩

end Witnesses

end Papers.arxiv_2204_10309
