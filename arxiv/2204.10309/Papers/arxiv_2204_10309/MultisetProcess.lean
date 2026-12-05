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

public import Papers.arxiv_2204_10309.MultisetCovering
public import PaperLib.Probability.Distributions.MultinomialSubsampling

/-!
# Weighted Multiset Processes and Multinomial Excursion Covering

This module completes the proof of the weighted multiset covering theorem (Theorem 3.1) and its
equivalence with the $N$-trial weighted multinomial expectation
lower bound for Section 3 of Jinyoung Park and Huy Tuan Pham, *On a conjecture of Talagrand on
selector processes and a consequence on positive empirical processes*
(`main.tex`), inside `namespace Papers.arxiv_2204_10309` without
`[DecidableEq X]` or `[MeasurableSpace X]` binders in public signatures:

1. **$N$-trial weighted multinomial expectation lower bounds (`\eqref{lower-e-W}`)**: chaining
   `Papers.arxiv_2204_10309.multiset_multinomial_expectation_ge_of_const_mul` and
   `Papers.arxiv_2204_10309.multiset_multinomial_expectation_ge` with
   `ProbabilityTheory.one_div_mul_integral_multinomialMeasure_mul_sSup_image_sum_le` yields
   `Papers.arxiv_2204_10309.multiset_multinomial_single_expectation_ge_of_const_mul` (with
   threshold $(\lceil \alpha \rceil + 1) \cdot 10^{27}$ for general $\alpha > 0$),
   `Papers.arxiv_2204_10309.multiset_multinomial_single_expectation_ge` (with threshold
   $4 \cdot 10^{27}$ at $\alpha = e$), and
   `Papers.arxiv_2204_10309.exists_const_multiset_multinomial_single_expectation_ge`.
2. **Positivity characterization**:
   `Papers.arxiv_2204_10309.integral_multinomial_sSup_pos_iff` characterizes strict positivity of
   the expected multinomial supremum under `multinomialMeasure N μ` ($N \ge 1$) by
   $\exists \boldsymbol{\lambda} \in \Lambda,\; \exists x \in X,\; 0 < \mu(x) \wedge 0 < \lambda_x$,
   explaining the exact boundary-zero failure in
`Papers.arxiv_2204_10309.not_hasMultisetCoverOfCostLe_multinomial_zero_expectation_nonzero_vec`
   (in `Papers.arxiv_2204_10309.Counterexamples`).
3. **Weighted multiset excursion covering (`<` and `≤` excursion sets)**: quantitative
   general-$\alpha$ reductions
`Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_strict_excursion_of_expectation_ge`
   and `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_of_expectation_ge`,
   instantiated both for general $\alpha > 0$
   (`Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_strict_excursion_const_mul`,
   `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_const_mul` with
   $L \ge 2(\lceil \alpha \rceil + 1) \cdot 10^{27}$) and for $\alpha = e$
   (`Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_strict_excursion`,
   `Papers.arxiv_2204_10309.exists_const_hasMultisetCoverOfCostLe_multinomial_strict_excursion`,
   `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion`,
   `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_of_finite`,
   `Papers.arxiv_2204_10309.exists_const_hasMultisetCoverOfCostLe_multinomial_excursion`, and the
   extended-real `ℝ≥0∞` `lintegral` `iSup` bounds
   `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_ennreal` and
   `Papers.arxiv_2204_10309.exists_const_hasMultisetCoverOfCostLe_multinomial_excursion_ennreal`
   with $L \ge 8 \cdot 10^{27}$).
4. **Bidirectional equivalence and `[Nontrivial]` witnesses**: reverse reductions
   `Papers.arxiv_2204_10309.multiset_multinomial_single_expectation_ge_of_excursion` (finite
   $\Lambda$ to finite $\mathcal{F}$) and
   `Papers.arxiv_2204_10309.multiset_multinomial_single_expectation_ge_of_excursion_bddAbove`
   (general `BddAbove`), the `universe u` equivalence
   `Papers.arxiv_2204_10309.exists_const_hasMultisetCoverOfCostLe_multinomial_excursion_iff`, and
   concrete `[Nontrivial]` witnesses on `Fin 2`.

## Main results

- `Papers.arxiv_2204_10309.multiset_multinomial_single_expectation_ge_of_const_mul`,
  `Papers.arxiv_2204_10309.multiset_multinomial_single_expectation_ge`,
  `Papers.arxiv_2204_10309.exists_const_multiset_multinomial_single_expectation_ge`.
- `Papers.arxiv_2204_10309.integral_multinomial_sSup_pos_iff`.
- Quantitative excursion reductions:
`Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_strict_excursion_of_expectation_ge`
  and `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_of_expectation_ge`.
- `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_strict_excursion_const_mul`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_const_mul`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_strict_excursion`,
  `Papers.arxiv_2204_10309.exists_const_hasMultisetCoverOfCostLe_multinomial_strict_excursion`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_of_finite`,
  `Papers.arxiv_2204_10309.exists_const_hasMultisetCoverOfCostLe_multinomial_excursion`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_ennreal`,
  `Papers.arxiv_2204_10309.exists_const_hasMultisetCoverOfCostLe_multinomial_excursion_ennreal`.
- `Papers.arxiv_2204_10309.multiset_multinomial_single_expectation_ge_of_excursion`,
  `Papers.arxiv_2204_10309.multiset_multinomial_single_expectation_ge_of_excursion_bddAbove`,
  `Papers.arxiv_2204_10309.exists_const_hasMultisetCoverOfCostLe_multinomial_excursion_iff`.
- `Papers.arxiv_2204_10309.multiset_multinomial_single_expectation_ge_single_fin_two`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_pair_basis_fin_two`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 & Section 3.3 (`lines 341, 750–767`, `\eqref{lower-e-W}`):
  `Papers.arxiv_2204_10309.multiset_multinomial_single_expectation_ge_of_const_mul`,
  `Papers.arxiv_2204_10309.multiset_multinomial_single_expectation_ge`,
  `Papers.arxiv_2204_10309.exists_const_multiset_multinomial_single_expectation_ge`.
- Section 3.1 & Section 3.3 (`lines 611–631, 768–779`,
  `\eqref{multi-col}`, `\eqref{eq.multi-w-cost}`, `\eqref{lower-tau}`, `\eqref{contra-1}`,
  `\eqref{contra-2}`):
  `Papers.arxiv_2204_10309.integral_multinomial_sSup_pos_iff`,
`Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_strict_excursion_of_expectation_ge`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_of_expectation_ge`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_strict_excursion_const_mul`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_const_mul`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_strict_excursion`,
  `Papers.arxiv_2204_10309.exists_const_hasMultisetCoverOfCostLe_multinomial_strict_excursion`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_of_finite`,
  `Papers.arxiv_2204_10309.exists_const_hasMultisetCoverOfCostLe_multinomial_excursion`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_ennreal`,
  `Papers.arxiv_2204_10309.exists_const_hasMultisetCoverOfCostLe_multinomial_excursion_ennreal`,
  `Papers.arxiv_2204_10309.multiset_multinomial_single_expectation_ge_of_excursion`,
  `Papers.arxiv_2204_10309.multiset_multinomial_single_expectation_ge_of_excursion_bddAbove`,
  `Papers.arxiv_2204_10309.exists_const_hasMultisetCoverOfCostLe_multinomial_excursion_iff`.

## Formalization notes

- **Note 4 (`main.tex:611–624`)**: The literal statement omits
  $0 < \mathbb{E} \sup_{\boldsymbol{\lambda} \in \Lambda} \sum_{x \in X} \mathbf{W}(x) \lambda_x
  < \infty$, and is refuted without this guard even when $\Lambda$ is finite and $0 \notin \Lambda$
  via boundary zeros in $\mu$ (see
`Papers.arxiv_2204_10309.not_hasMultisetCoverOfCostLe_multinomial_zero_expectation_nonzero_vec`
  in `Papers.arxiv_2204_10309.Counterexamples`). We prove both the repaired `≤` bounds
  (`Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion` under pointwise
  `BddAbove` and $0 < E$, and
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_excursion_ennreal` in `ℝ≥0∞`
  under $0 < E < \top$) and the unconditional `<` bound
  (`Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_multinomial_strict_excursion`) under
  pointwise `BddAbove` alone, both for general $\alpha > 0$ and for $\alpha = e$.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_10309

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Finset NNReal

/-! ### 1. $N$-Trial Weighted Multinomial Expectation Lower Bounds (`\eqref{lower-e-W}`) -/

section SingleTrialMultinomialExpectation

private lemma nonempty_of_not_hasMultisetCoverOfCostLe {X : Type*} [Fintype X]
    {ν : X → ℝ} {c : ℝ} {ℱ : Set (X → ℕ)} (hnot : ¬ HasMultisetCoverOfCostLe ν c ℱ) :
    ℱ.Nonempty := by
  by_contra hne
  exact hnot (Set.not_nonempty_iff_eq_empty.mp hne ▸ hasMultisetCoverOfCostLe_empty ν c)

private lemma one_div_mul_pow_eleven_le_integral_multinomial {X : Type*} [Fintype X]
    {K N : ℕ} (hK : 0 < K) (μ : StdSimplex ℝ≥0 X) {ℱ : Set (X → ℕ)} (hℱ_ne : ℱ.Nonempty)
    {lam : (X → ℕ) → X → ℝ}
    (hbdd : ∀ W : X → ℕ, BddAbove ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ))
    (hexp : (1 / 10 ^ 11 : ℝ) ≤
      ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ) ∂multinomialMeasure (K * N) μ) :
    1 / ((K : ℝ) * 10 ^ 11) ≤
      ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ) ∂multinomialMeasure N μ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  calc 1 / ((K : ℝ) * 10 ^ 11)
      = (1 / (K : ℝ)) * (1 / 10 ^ 11 : ℝ) := by ring
    _ ≤ (1 / (K : ℝ)) *
          ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)
            ∂multinomialMeasure (K * N) μ :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ) ∂multinomialMeasure N μ :=
        one_div_mul_integral_multinomialMeasure_mul_sSup_image_sum_le μ hK N hℱ_ne lam hbdd

/-- General-scale $N$-trial weighted multinomial expectation lower bound: for any finite type $X$,
$\alpha > 0$, $L' \ge (\lceil \alpha \rceil + 1) \cdot 10^{27}$, $N \ge 1$, probability vector
$\mu$, and multiset family $\mathcal{F} \subseteq (X \to \mathbb{N})$ admitting no multiset
cover of cost at most $1 / 2$ wrt $\nu(x) = \alpha N \mu(x)$ and equipped with nonnegative
pointwise-bounded weights satisfying $\sum_i S(i) \lambda^S(i) \ge 1$, the $N$-trial multinomial
expected supremum is at least $1 / L'$. -/
theorem multiset_multinomial_single_expectation_ge_of_const_mul {X : Type*} [Fintype X]
    {α L' : ℝ} (hα : 0 < α) (hL' : ((Nat.ceil α + 1 : ℕ) : ℝ) * (10 : ℝ) ^ 27 ≤ L')
    {N : ℕ} (hN : 1 ≤ N) (μ : StdSimplex ℝ≥0 X) {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ}
    (hnot_cov : ¬ HasMultisetCoverOfCostLe (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i)
    (hbdd : ∀ W : X → ℕ, BddAbove ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)) :
    1 / L' ≤ ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ) ∂multinomialMeasure N μ := by
  let K : ℕ := (Nat.ceil α + 1) * 10 ^ 16
  have hK : 0 < K := by positivity
  have hK_eq : (K : ℝ) * 10 ^ 11 = ((Nat.ceil α + 1 : ℕ) : ℝ) * (10 : ℝ) ^ 27 := by
    simp only [K, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  have hle_L' : 1 / L' ≤ 1 / ((K : ℝ) * 10 ^ 11) := by
    rw [hK_eq]
    exact one_div_le_one_div_of_le (by positivity) hL'
  exact hle_L'.trans (one_div_mul_pow_eleven_le_integral_multinomial hK μ
    (nonempty_of_not_hasMultisetCoverOfCostLe hnot_cov) hbdd
    (multiset_multinomial_expectation_ge_of_const_mul hα hN (le_refl K) μ
      hnot_cov hlam_nn hlam_lb hbdd))

/-- Explicit-constant $N$-trial weighted multinomial expectation lower bound at $\alpha = e$ and
$L' \ge 4 \cdot 10^{27}$. -/
theorem multiset_multinomial_single_expectation_ge {X : Type*} [Fintype X]
    {L' : ℝ} (hL' : 4 * (10 : ℝ) ^ 27 ≤ L') {N : ℕ} (hN : 1 ≤ N)
    (μ : StdSimplex ℝ≥0 X) {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ}
    (hnot_cov : ¬ HasMultisetCoverOfCostLe
      (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i)
    (hbdd : ∀ W : X → ℕ, BddAbove ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)) :
    1 / L' ≤ ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ) ∂multinomialMeasure N μ := by
  let K : ℕ := 4 * 10 ^ 16
  have hK : 0 < K := by positivity
  have hle_L' : 1 / L' ≤ 1 / ((K : ℝ) * 10 ^ 11) := by
    have hK_eq : (K : ℝ) * 10 ^ 11 = 4 * (10 : ℝ) ^ 27 := by norm_num [K]
    rw [hK_eq]
    exact one_div_le_one_div_of_le (by positivity) hL'
  exact hle_L'.trans (one_div_mul_pow_eleven_le_integral_multinomial hK μ
    (nonempty_of_not_hasMultisetCoverOfCostLe hnot_cov) hbdd
    (multiset_multinomial_expectation_ge hN (le_refl K) μ hnot_cov hlam_nn hlam_lb hbdd))

/-- Universal-constant $N$-trial weighted multinomial expectation lower bound at $\alpha = e$: there
exists $L' > 0$ such that for every finite type $X$, $N \ge 1$, probability vector $\mu$, and
multiset family $\mathcal{F}$ with no cover of cost at most $1 / 2$ wrt $\nu(x) = e N \mu(x)$,
the $N$-trial expected supremum is at least $1 / L'$. -/
theorem exists_const_multiset_multinomial_single_expectation_ge :
    ∃ L' > (0 : ℝ), ∀ (X : Type*) [Fintype X] (N : ℕ) (μ : StdSimplex ℝ≥0 X)
      (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ),
      1 ≤ N →
      ¬ HasMultisetCoverOfCostLe
        (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ →
      (∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i) →
      (∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i) →
      (∀ W : X → ℕ, BddAbove ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)) →
      1 / L' ≤ ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ) ∂multinomialMeasure N μ :=
  ⟨4 * (10 : ℝ) ^ 27, by positivity, fun _ _ _ μ _ _ hN hnc hnn hlb hbdd ↦
    multiset_multinomial_single_expectation_ge le_rfl hN μ hnc hnn hlb hbdd⟩

end SingleTrialMultinomialExpectation

/-! ### 2. Positivity Characterization for Multinomial Expected Suprema -/

section MultinomialPositivity

private lemma multiset_sSup_nonneg {X : Type*} [Fintype X] {Λ : Set (X → ℝ)}
    (hΛ : Λ.Nonempty) (hnn : ∀ lam ∈ Λ, ∀ x, 0 ≤ lam x)
    (hbdd : ∀ W : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ))
    (W : X → ℕ) :
    0 ≤ sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ) := by
  obtain ⟨lam₀, hlam₀⟩ := hΛ
  exact (Finset.sum_nonneg fun x _ ↦
    mul_nonneg (Nat.cast_nonneg (W x)) (hnn lam₀ hlam₀ x)).trans
    (le_csSup (hbdd W) ⟨lam₀, hlam₀, rfl⟩)

/-- For any finite type $X$, sample size $N \ge 1$, probability vector $\mu$, and nonempty
pointwise-bounded family $\Lambda \subseteq (X \to \mathbb{R})$ of nonnegative weight vectors, the
expected supremum under `multinomialMeasure N μ` is strictly positive if and only if some vector in
$\Lambda$ is strictly positive at some coordinate $x \in X$ carrying strictly positive probability
$\mu(x) > 0$. This characterizes the exact boundary-zero failure exhibited by
`Papers.arxiv_2204_10309.not_hasMultisetCoverOfCostLe_multinomial_zero_expectation_nonzero_vec`
(in `Papers.arxiv_2204_10309.Counterexamples`). -/
theorem integral_multinomial_sSup_pos_iff {X : Type*} [Fintype X] {N : ℕ} (hN : 1 ≤ N)
    (μ : StdSimplex ℝ≥0 X) {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty)
    (hnn : ∀ lam ∈ Λ, ∀ x, 0 ≤ lam x)
    (hbdd : ∀ S : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)) :
    0 < (∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
      ∂multinomialMeasure N μ) ↔
      ∃ lam ∈ Λ, ∃ x : X, 0 < (μ.weights x : ℝ) ∧ 0 < lam x := by
  classical
  refine ⟨fun hpos ↦ ?_, fun ⟨lam₀, hlam₀, x₀, hμx₀, hlamx₀⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have hzero : ∀ lam ∈ Λ, ∀ x : X, 0 < (μ.weights x : ℝ) → lam x = 0 :=
      fun lam hlam x hx ↦ le_antisymm (hno lam hlam x hx) (hnn lam hlam x)
    obtain ⟨lam₁, hlam₁⟩ := hΛ
    rw [integral_multinomialMeasure] at hpos
    have hsum0 : ∑ W ∈ Finset.piAntidiag Finset.univ N,
        multinomialWeightReal μ.weights W •
          sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ) = 0 := by
      refine Finset.sum_eq_zero fun W _ ↦ ?_
      rw [smul_eq_mul]
      by_cases hsupp : ∃ x : X, W x ≠ 0 ∧ (μ.weights x : ℝ) = 0
      · obtain ⟨x, hxW, hxμ⟩ := hsupp
        have hwt0 : multinomialWeightReal μ.weights W = 0 := by
          rw [multinomialWeightReal_def, Finset.prod_eq_zero (Finset.mem_univ x)
            (by rw [hxμ, zero_pow hxW]), mul_zero]
        rw [hwt0, zero_mul]
      · push Not at hsupp
        have hμ_pos : ∀ x : X, W x ≠ 0 → 0 < (μ.weights x : ℝ) := fun x hxW ↦
          lt_of_le_of_ne (μ.weights x).2 (Ne.symm (hsupp x hxW))
        have hterm0 : ∀ lam ∈ Λ, ∑ x : X, (W x : ℝ) * lam x = 0 := fun lam hlam ↦
          Finset.sum_eq_zero fun x _ ↦ by
            by_cases hxW : W x = 0
            · simp [hxW]
            · rw [hzero lam hlam x (hμ_pos x hxW), mul_zero]
        have himg : ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ) = {0} := by
          ext y
          simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨fun ⟨lam, hlam, hy⟩ ↦ hy ▸ hterm0 lam hlam,
            fun hy ↦ ⟨lam₁, hlam₁, hy ▸ hterm0 lam₁ hlam₁⟩⟩
        rw [himg, csSup_singleton, mul_zero]
    linarith
  · let W₀ : X → ℕ := Pi.single x₀ N
    have hW₀_sum : ∑ x : X, W₀ x = N := by simp [W₀]
    have hW₀_mem : W₀ ∈ Finset.piAntidiag (Finset.univ : Finset X) N :=
      Finset.mem_piAntidiag.mpr ⟨hW₀_sum, fun _ _ ↦ Finset.mem_univ _⟩
    have hW₀_wt_pos : 0 < multinomialWeightReal μ.weights W₀ := by
      rw [multinomialWeightReal_def]
      refine mul_pos (Nat.cast_pos.mpr (Nat.multinomial_pos _ _)) (Finset.prod_pos fun x _ ↦ ?_)
      by_cases hx : x = x₀
      · subst hx; simp [W₀, pow_pos hμx₀]
      · simp [W₀, hx]
    have hsum_pos : 0 < ∑ x : X, (W₀ x : ℝ) * lam₀ x := by
      have hterm : ∑ x : X, (W₀ x : ℝ) * lam₀ x = (N : ℝ) * lam₀ x₀ := by
        rw [Finset.sum_eq_single x₀]
        · simp [W₀]
        · intro x _ hx; simp [W₀, hx]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ x₀))
      rw [hterm]
      exact mul_pos (Nat.cast_pos.mpr hN) hlamx₀
    have hsSup_pos : 0 < sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W₀ x : ℝ) * lam x) '' Λ) :=
      lt_of_lt_of_le hsum_pos (le_csSup (hbdd W₀) ⟨lam₀, hlam₀, rfl⟩)
    rw [integral_multinomialMeasure]
    have hsingle := Finset.single_le_sum
      (f := fun W ↦ multinomialWeightReal μ.weights W •
        sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ))
      (fun W _ ↦ by
        rw [smul_eq_mul]
        exact mul_nonneg (multinomialWeightReal_nonneg μ.weights W)
          (multiset_sSup_nonneg hΛ hnn hbdd W))
      hW₀_mem
    rw [smul_eq_mul] at hsingle
    exact lt_of_lt_of_le (mul_pos hW₀_wt_pos hsSup_pos) hsingle

end MultinomialPositivity

/-! ### 3. Weighted Multiset Process Excursion Theorem (`<` and `≤` Excursion Bounds) -/

section MultisetExcursion

private lemma hasMultisetCoverOfCostLe_of_not_integral_pos {X : Type*} [Fintype X]
    {α : ℝ} (hα : 0 ≤ α) {N : ℕ} (hN : 1 ≤ N) (μ : StdSimplex ℝ≥0 X)
    {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty) (hnn : ∀ lam ∈ Λ, ∀ x, 0 ≤ lam x)
    (hbdd : ∀ S : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ))
    (hnot_pos : ¬ 0 < ∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
      ∂multinomialMeasure N μ)
    {ℱ : Set (X → ℕ)} (hpos_sum : ∀ S ∈ ℱ, ∃ lam ∈ Λ, 0 < ∑ x : X, (S x : ℝ) * lam x) :
    HasMultisetCoverOfCostLe (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ := by
  classical
  let ν_α : X → ℝ := fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)
  have hν_nn : ∀ x, 0 ≤ ν_α x := fun x ↦
    mul_nonneg (mul_nonneg hα (Nat.cast_nonneg N)) (μ.weights x).2
  have hno_pos := (integral_multinomial_sSup_pos_iff hN μ hΛ hnn hbdd).not.mp hnot_pos
  push Not at hno_pos
  let Z₀ : Finset X := Finset.univ.filter fun x : X ↦ ν_α x = 0
  let 𝒞 : Finset (X → ℕ) := Z₀.image fun x ↦ Pi.single x 1
  refine HasMultisetCoverOfCostLe.of_finset hν_nn 𝒞 ?_ ?_
  · rw [isMultisetCover_def]
    intro S hS
    obtain ⟨lam, hlam, hgt⟩ := hpos_sum S hS
    obtain ⟨x₀, -, hx₀⟩ := (Finset.sum_pos_iff_of_nonneg fun x _ ↦
      mul_nonneg (Nat.cast_nonneg (S x)) (hnn lam hlam x)).mp hgt
    have hSx₀ : 1 ≤ S x₀ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx₀
    have hlamx₀ : 0 < lam x₀ := by
      by_contra hle
      have h0 : lam x₀ = 0 := le_antisymm (not_lt.mp hle) (hnn lam hlam x₀)
      simp [h0] at hx₀
    have hμ0 : (μ.weights x₀ : ℝ) = 0 :=
      le_antisymm (not_lt.mp fun hμ_pos ↦ (hno_pos lam hlam x₀ hμ_pos).not_gt hlamx₀)
        (μ.weights x₀).2
    have hν0 : ν_α x₀ = 0 := by simp [ν_α, hμ0]
    refine ⟨Pi.single x₀ 1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hν0⟩)), fun x ↦ ?_⟩
    by_cases hx : x = x₀
    · subst hx; simpa using hSx₀
    · simp [hx]
  · refine (Finset.sum_eq_zero fun G hG ↦ ?_).le.trans (by norm_num)
    obtain ⟨x₀, hx₀Z, rfl⟩ := Finset.mem_image.mp hG
    have hx₀_zero : ν_α x₀ = 0 := (Finset.mem_filter.mp hx₀Z).2
    rw [multisetTermWeight_def]
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀_zero])

/-- Quantitative reduction from $N$-trial weighted lower bounds to strict-inequality multiset
excursion covering: if on $(X, N, \mu)$ every non-covered family carrying nonnegative
pointwise-bounded weights of sum at least $1$ has $N$-trial multinomial expected supremum at least
$1 / L'$ ($L' > 0$), then for every $L > L'$ and every nonempty pointwise-bounded nonnegative
collection $\Lambda \subseteq (X \to \mathbb{R})$, the strict excursion family
$\{S : X \to \mathbb{N} \mid L E < \sup_{\boldsymbol{\lambda} \in \Lambda}
\sum_{x \in X} S(x) \lambda_x\}$ admits a multiset cover of cost at most $1 / 2$ wrt
$\nu(x) = \alpha N \mu(x)$ (without assuming $0 < E$). -/
theorem hasMultisetCoverOfCostLe_multinomial_strict_excursion_of_expectation_ge
    {X : Type*} [Fintype X] {α L' L : ℝ} {N : ℕ} (hα : 0 < α) (hN : 1 ≤ N)
    (μ : StdSimplex ℝ≥0 X) (hL'_pos : 0 < L') (hL : L' < L)
    (hexp_ge : ∀ (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ),
      ¬ HasMultisetCoverOfCostLe (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ →
      (∀ S ∈ ℱ, ∀ x, 0 ≤ lam S x) →
      (∀ S ∈ ℱ, 1 ≤ ∑ x : X, (S x : ℝ) * lam S x) →
      (∀ W : X → ℕ, BddAbove ((fun S ↦ ∑ x : X, (W x : ℝ) * lam S x) '' ℱ)) →
      1 / L' ≤ ∫ W, sSup ((fun S ↦ ∑ x : X, (W x : ℝ) * lam S x) '' ℱ)
        ∂multinomialMeasure N μ)
    {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty) (hnn : ∀ lam ∈ Λ, ∀ x, 0 ≤ lam x)
    (hbdd : ∀ S : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)) :
    HasMultisetCoverOfCostLe (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
      {S : X → ℕ |
        L * (∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
          ∂multinomialMeasure N μ) <
          sSup ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)} := by
  classical
  set E : ℝ := ∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
    ∂multinomialMeasure N μ
  set 𝒢 : Set (X → ℕ) :=
    {S : X → ℕ | L * E < sSup ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)}
  have hL_pos : 0 < L := hL'_pos.trans hL
  have hE_nn : 0 ≤ E := integral_nonneg fun W ↦ multiset_sSup_nonneg hΛ hnn hbdd W
  by_cases hE_pos : 0 < E
  · by_contra hnot_cov
    have h𝒢_ne : 𝒢.Nonempty := nonempty_of_not_hasMultisetCoverOfCostLe hnot_cov
    have hex_wit : ∀ S ∈ 𝒢, ∃ τ ∈ Λ, L * E < ∑ x : X, (S x : ℝ) * τ x := fun S hS ↦ by
      obtain ⟨_, ⟨τ, hτ, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (hΛ.image _) (Set.mem_ofPred_eq.mp hS)
      exact ⟨τ, hτ, hgt⟩
    choose τ hτ_mem hτ_gt using fun S (hS : S ∈ 𝒢) ↦ hex_wit S hS
    have hLE_pos : 0 < L * E := mul_pos hL_pos hE_pos
    let τExt : (X → ℕ) → X → ℝ := fun S ↦ if hS : S ∈ 𝒢 then τ S hS else 0
    let lamG : (X → ℕ) → X → ℝ := fun S x ↦ (L * E)⁻¹ * τExt S x
    have hlamG_nn : ∀ S ∈ 𝒢, ∀ x : X, 0 ≤ lamG S x := fun S hS x ↦
      mul_nonneg (inv_nonneg.mpr hLE_pos.le) (by
        simpa [τExt, hS] using hnn (τ S hS) (hτ_mem S hS) x)
    have hlamG_lb : ∀ S ∈ 𝒢, 1 ≤ ∑ x : X, (S x : ℝ) * lamG S x := fun S hS ↦ by
      have hsum : ∑ x : X, (S x : ℝ) * lamG S x = (L * E)⁻¹ * ∑ x : X, (S x : ℝ) * τ S hS x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by simp [lamG, τExt, hS]; ring
      rw [hsum, le_inv_mul_iff₀ hLE_pos, mul_one]
      exact (hτ_gt S hS).le
    have hpt_le : ∀ (W : X → ℕ) (S : X → ℕ), S ∈ 𝒢 →
        ∑ x : X, (W x : ℝ) * lamG S x ≤
          (L * E)⁻¹ * sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ) := by
      intro W S hS
      have hsum : ∑ x : X, (W x : ℝ) * lamG S x = (L * E)⁻¹ * ∑ x : X, (W x : ℝ) * τ S hS x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by simp [lamG, τExt, hS]; ring
      rw [hsum]
      exact mul_le_mul_of_nonneg_left (le_csSup (hbdd W) ⟨τ S hS, hτ_mem S hS, rfl⟩)
        (inv_nonneg.mpr hLE_pos.le)
    have hbddG : ∀ W : X → ℕ, BddAbove ((fun S ↦ ∑ x : X, (W x : ℝ) * lamG S x) '' 𝒢) :=
      fun W ↦ ⟨(L * E)⁻¹ * sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ), by
        rintro _ ⟨S, hS, rfl⟩; exact hpt_le W S hS⟩
    have hlb := hexp_ge 𝒢 lamG hnot_cov hlamG_nn hlamG_lb hbddG
    have hub : ∫ W, sSup ((fun S ↦ ∑ x : X, (W x : ℝ) * lamG S x) '' 𝒢)
        ∂multinomialMeasure N μ ≤ 1 / L := by
      have hmono : ∫ W, sSup ((fun S ↦ ∑ x : X, (W x : ℝ) * lamG S x) '' 𝒢)
          ∂multinomialMeasure N μ ≤
          (L * E)⁻¹ * E := by
        rw [← integral_const_mul]
        refine integral_mono (integrable_multinomialMeasure _ N μ)
          (integrable_multinomialMeasure _ N μ) fun W ↦ csSup_le (h𝒢_ne.image _) ?_
        rintro _ ⟨S, hS, rfl⟩
        exact hpt_le W S hS
      have heq : (L * E)⁻¹ * E = 1 / L := by field_simp [hL_pos.ne', hE_pos.ne']
      exact hmono.trans_eq heq
    have hinv_lt : 1 / L < 1 / L' := one_div_lt_one_div_of_lt hL'_pos hL
    linarith
  · have hE0 : E = 0 := le_antisymm (not_lt.mp hE_pos) hE_nn
    refine hasMultisetCoverOfCostLe_of_not_integral_pos hα.le hN μ hΛ hnn hbdd hE_pos
      fun S hS ↦ ?_
    have hpos : 0 < sSup ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ) := by
      simpa [𝒢, hE0] using hS
    obtain ⟨_, ⟨lam, hlam, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (hΛ.image _) hpos
    exact ⟨lam, hlam, hgt⟩

/-- Quantitative reduction from $N$-trial weighted lower bounds to weak-inequality multiset
excursion covering under $0 < E$. -/
theorem hasMultisetCoverOfCostLe_multinomial_excursion_of_expectation_ge
    {X : Type*} [Fintype X] {α L' L : ℝ} {N : ℕ} (hα : 0 < α) (hN : 1 ≤ N)
    (μ : StdSimplex ℝ≥0 X) (hL'_pos : 0 < L') (hL : L' < L)
    (hexp_ge : ∀ (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ),
      ¬ HasMultisetCoverOfCostLe (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ →
      (∀ S ∈ ℱ, ∀ x, 0 ≤ lam S x) →
      (∀ S ∈ ℱ, 1 ≤ ∑ x : X, (S x : ℝ) * lam S x) →
      (∀ W : X → ℕ, BddAbove ((fun S ↦ ∑ x : X, (W x : ℝ) * lam S x) '' ℱ)) →
      1 / L' ≤ ∫ W, sSup ((fun S ↦ ∑ x : X, (W x : ℝ) * lam S x) '' ℱ)
        ∂multinomialMeasure N μ)
    {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty) (hnn : ∀ lam ∈ Λ, ∀ x, 0 ≤ lam x)
    (hbdd : ∀ S : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ))
    (hE_pos : 0 < ∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
      ∂multinomialMeasure N μ) :
    HasMultisetCoverOfCostLe (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
      {S : X → ℕ |
        L * (∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
          ∂multinomialMeasure N μ) ≤
          sSup ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)} := by
  let M : ℝ := (L' + L) / 2
  refine (hasMultisetCoverOfCostLe_multinomial_strict_excursion_of_expectation_ge (L := M)
    hα hN μ hL'_pos (by dsimp [M]; linarith) hexp_ge hΛ hnn hbdd).mono fun S hS ↦ ?_
  exact (mul_lt_mul_of_pos_right (by dsimp [M]; linarith : M < L) hE_pos).trans_le hS

/-- General-scale unconditional strict-inequality multiset excursion covering theorem: for any
finite type $X$, $\alpha > 0$, $L \ge 2(\lceil \alpha \rceil + 1) \cdot 10^{27}$, $N \ge 1$,
probability vector $\mu$, and nonempty pointwise-bounded nonnegative collection
$\Lambda \subseteq (X \to \mathbb{R})$, the strict excursion family $\{S \mid L E < \sup_{\lambda}
\sum_x S(x)\lambda_x\}$ admits a multiset cover of cost at most $1 / 2$ wrt
$\nu(x) = \alpha N \mu(x)$ (without requiring $0 < E$). -/
theorem hasMultisetCoverOfCostLe_multinomial_strict_excursion_const_mul
    {X : Type*} [Fintype X] {α L : ℝ} {N : ℕ} (hα : 0 < α)
    (hL : 2 * ((Nat.ceil α + 1 : ℕ) : ℝ) * (10 : ℝ) ^ 27 ≤ L) (hN : 1 ≤ N)
    (μ : StdSimplex ℝ≥0 X) {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty)
    (hnn : ∀ lam ∈ Λ, ∀ x, 0 ≤ lam x)
    (hbdd : ∀ S : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)) :
    HasMultisetCoverOfCostLe (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
      {S : X → ℕ |
        L * (∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
          ∂multinomialMeasure N μ) <
          sSup ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)} := by
  let L' : ℝ := ((Nat.ceil α + 1 : ℕ) : ℝ) * (10 : ℝ) ^ 27
  have hL'_pos : 0 < L' := by positivity
  exact hasMultisetCoverOfCostLe_multinomial_strict_excursion_of_expectation_ge hα hN μ hL'_pos
    (by linarith) (fun _ _ hnc hnn' hlb hbdd' ↦
      multiset_multinomial_single_expectation_ge_of_const_mul hα le_rfl hN μ hnc hnn' hlb hbdd')
    hΛ hnn hbdd

/-- General-scale weak-inequality multiset excursion covering theorem under $0 < E$, for
$\alpha > 0$ and $L \ge 2(\lceil \alpha \rceil + 1) \cdot 10^{27}$. -/
theorem hasMultisetCoverOfCostLe_multinomial_excursion_const_mul
    {X : Type*} [Fintype X] {α L : ℝ} {N : ℕ} (hα : 0 < α)
    (hL : 2 * ((Nat.ceil α + 1 : ℕ) : ℝ) * (10 : ℝ) ^ 27 ≤ L) (hN : 1 ≤ N)
    (μ : StdSimplex ℝ≥0 X) {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty)
    (hnn : ∀ lam ∈ Λ, ∀ x, 0 ≤ lam x)
    (hbdd : ∀ S : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ))
    (hE_pos : 0 < ∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
      ∂multinomialMeasure N μ) :
    HasMultisetCoverOfCostLe (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
      {S : X → ℕ |
        L * (∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
          ∂multinomialMeasure N μ) ≤
          sSup ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)} := by
  let L' : ℝ := ((Nat.ceil α + 1 : ℕ) : ℝ) * (10 : ℝ) ^ 27
  have hL'_pos : 0 < L' := by positivity
  exact hasMultisetCoverOfCostLe_multinomial_excursion_of_expectation_ge hα hN μ hL'_pos
    (by linarith) (fun _ _ hnc hnn' hlb hbdd' ↦
      multiset_multinomial_single_expectation_ge_of_const_mul hα le_rfl hN μ hnc hnn' hlb hbdd')
    hΛ hnn hbdd hE_pos

/-- Unconditional strict-inequality weighted multiset excursion covering theorem at $\alpha = e$ and
$L \ge 8 \cdot 10^{27}$ (without requiring $0 < E$). -/
theorem hasMultisetCoverOfCostLe_multinomial_strict_excursion
    {X : Type*} [Fintype X] {L : ℝ} {N : ℕ} (hL : 8 * (10 : ℝ) ^ 27 ≤ L) (hN : 1 ≤ N)
    (μ : StdSimplex ℝ≥0 X) {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty)
    (hnn : ∀ lam ∈ Λ, ∀ x, 0 ≤ lam x)
    (hbdd : ∀ S : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)) :
    HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
      {S : X → ℕ |
        L * (∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
          ∂multinomialMeasure N μ) <
          sSup ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)} :=
  hasMultisetCoverOfCostLe_multinomial_strict_excursion_of_expectation_ge (Real.exp_pos 1) hN μ
    (L' := 4 * (10 : ℝ) ^ 27) (by positivity) (by linarith)
    (fun _ _ hnc hnn' hlb hbdd' ↦
      multiset_multinomial_single_expectation_ge le_rfl hN μ hnc hnn' hlb hbdd')
    hΛ hnn hbdd

/-- Existential-constant strict-inequality weighted multiset excursion covering theorem across all
finite types $X$, $N \ge 1$, probability vectors $\mu$, and nonempty pointwise-bounded nonnegative
families $\Lambda$. -/
theorem exists_const_hasMultisetCoverOfCostLe_multinomial_strict_excursion :
    ∃ L > (0 : ℝ), ∀ (X : Type*) [Fintype X] (N : ℕ) (μ : StdSimplex ℝ≥0 X)
      (Λ : Set (X → ℝ)), 1 ≤ N → Λ.Nonempty → (∀ lam ∈ Λ, ∀ x, 0 ≤ lam x) →
      (∀ S : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)) →
      HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
        {S : X → ℕ |
          L * (∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
            ∂multinomialMeasure N μ) <
            sSup ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)} :=
  ⟨8 * (10 : ℝ) ^ 27, by positivity, fun _ _ _ μ _ hN hΛ hnn hbdd ↦
    hasMultisetCoverOfCostLe_multinomial_strict_excursion le_rfl hN μ hΛ hnn hbdd⟩

/-- Weighted multiset process excursion covering theorem at $\alpha = e$ with explicit constant
$L \ge 8 \cdot 10^{27}$: for any finite type $X$, $N \ge 1$, probability vector $\mu$, and
nonempty pointwise-bounded nonnegative collection $\Lambda \subseteq (X \to \mathbb{R})$ with
strictly positive expected supremum $E > 0$ under `multinomialMeasure N μ`, the upper excursion
family $\{S : X \to \mathbb{N} \mid L E \le \sup_{\boldsymbol{\lambda} \in \Lambda}
\sum_{x \in X} S(x) \lambda_x\}$ admits a multiset cover of cost at most $1 / 2$ wrt
$\nu(x) = e N \mu(x)$. -/
theorem hasMultisetCoverOfCostLe_multinomial_excursion
    {X : Type*} [Fintype X] {L : ℝ} {N : ℕ} (hL : 8 * (10 : ℝ) ^ 27 ≤ L) (hN : 1 ≤ N)
    (μ : StdSimplex ℝ≥0 X) {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty)
    (hnn : ∀ lam ∈ Λ, ∀ x, 0 ≤ lam x)
    (hbdd : ∀ S : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ))
    (hE_pos : 0 < ∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
      ∂multinomialMeasure N μ) :
    HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
      {S : X → ℕ |
        L * (∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
          ∂multinomialMeasure N μ) ≤
          sSup ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)} :=
  hasMultisetCoverOfCostLe_multinomial_excursion_of_expectation_ge (Real.exp_pos 1) hN μ
    (L' := 4 * (10 : ℝ) ^ 27) (by positivity) (by linarith)
    (fun _ _ hnc hnn' hlb hbdd' ↦
      multiset_multinomial_single_expectation_ge le_rfl hN μ hnc hnn' hlb hbdd')
    hΛ hnn hbdd hE_pos

/-- Finite-family specialization of `hasMultisetCoverOfCostLe_multinomial_excursion`: for any
finite collection $\Lambda \subseteq (X \to \mathbb{R})$ of nonnegative weight vectors containing
at least one strictly positive coordinate entry at some $x \in X$ with $\mu(x) > 0$, $N \ge 1$,
and $L \ge 8 \cdot 10^{27}$, the upper excursion family admits a multiset cover of cost at most
$1 / 2$ wrt $\nu(x) = e N \mu(x)$. -/
theorem hasMultisetCoverOfCostLe_multinomial_excursion_of_finite
    {X : Type*} [Fintype X] {L : ℝ} {N : ℕ} (hL : 8 * (10 : ℝ) ^ 27 ≤ L) (hN : 1 ≤ N)
    (μ : StdSimplex ℝ≥0 X) {Λ : Set (X → ℝ)} (hfin : Λ.Finite)
    (hnn : ∀ lam ∈ Λ, ∀ x, 0 ≤ lam x)
    (hex : ∃ lam ∈ Λ, ∃ x : X, 0 < (μ.weights x : ℝ) ∧ 0 < lam x) :
    HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
      {S : X → ℕ |
        L * (∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
          ∂multinomialMeasure N μ) ≤
          sSup ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)} := by
  rcases hex with ⟨lam₀, hlam₀, x₀, hμx₀, hlamx₀⟩
  have hΛ : Λ.Nonempty := ⟨lam₀, hlam₀⟩
  have hbdd : ∀ S : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ) :=
    fun S ↦ (hfin.image _).bddAbove
  exact hasMultisetCoverOfCostLe_multinomial_excursion hL hN μ hΛ hnn hbdd
    ((integral_multinomial_sSup_pos_iff hN μ hΛ hnn hbdd).mpr ⟨lam₀, hlam₀, x₀, hμx₀, hlamx₀⟩)

/-- Universal-constant weighted multiset excursion covering theorem at $\alpha = e$: there exists
$L > 0$ such that for every finite type $X$, $N \ge 1$, probability vector $\mu$, and nonempty
pointwise-bounded nonnegative collection $\Lambda$ with strictly positive expected supremum under
`multinomialMeasure N μ`, the upper excursion family admits a multiset cover of cost at most $1 / 2$
wrt $\nu(x) = e N \mu(x)$. -/
theorem exists_const_hasMultisetCoverOfCostLe_multinomial_excursion :
    ∃ L > (0 : ℝ), ∀ (X : Type*) [Fintype X] (N : ℕ) (μ : StdSimplex ℝ≥0 X)
      (Λ : Set (X → ℝ)), 1 ≤ N → Λ.Nonempty → (∀ lam ∈ Λ, ∀ x, 0 ≤ lam x) →
      (∀ S : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)) →
      0 < (∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
        ∂multinomialMeasure N μ) →
      HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
        {S : X → ℕ |
          L * (∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
            ∂multinomialMeasure N μ) ≤
            sSup ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)} :=
  ⟨8 * (10 : ℝ) ^ 27, by positivity, fun _ _ _ μ _ hN hΛ hnn hbdd hE ↦
    hasMultisetCoverOfCostLe_multinomial_excursion le_rfl hN μ hΛ hnn hbdd hE⟩

private lemma biSup_ofReal_image_eq {X : Type*} [Fintype X]
    {Λ : Set (X → ℝ)} {proj : (X → ℝ) → (X → ℝ)} {W : X → ℕ}
    (hproj : ∀ lam ∈ Λ, ∀ x : X, W x ≠ 0 → proj lam x = lam x) :
    (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : X, (W x : ℝ) * lam x)) =
      ⨆ lam' ∈ proj '' Λ, ENNReal.ofReal (∑ x : X, (W x : ℝ) * lam' x) := by
  have hsum_eq : ∀ lam ∈ Λ,
      ∑ x : X, (W x : ℝ) * lam x = ∑ x : X, (W x : ℝ) * proj lam x := fun lam hlam ↦
    Finset.sum_congr rfl fun x _ ↦ by
      by_cases hxW : W x = 0
      · simp [hxW]
      · rw [hproj lam hlam x hxW]
  refine le_antisymm (iSup₂_le fun lam hlam ↦ ?_) (iSup₂_le fun lam' ⟨lam, hlam, hEq⟩ ↦ ?_)
  · rw [hsum_eq lam hlam]
    exact le_biSup (fun τ : X → ℝ ↦ ENNReal.ofReal (∑ x : X, (W x : ℝ) * τ x)) ⟨lam, hlam, rfl⟩
  · rw [← hEq, ← hsum_eq lam hlam]
    exact le_biSup (fun τ : X → ℝ ↦ ENNReal.ofReal (∑ x : X, (W x : ℝ) * τ x)) hlam

private lemma biSup_ofReal_eq_ofReal_sSup {X : Type*} [Fintype X] {Λ' : Set (X → ℝ)}
    (hΛ' : Λ'.Nonempty) (hnn' : ∀ lam' ∈ Λ', ∀ x, 0 ≤ lam' x)
    (hbdd' : ∀ S : X → ℕ, BddAbove ((fun lam' : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam' x) '' Λ'))
    (S : X → ℕ) :
    (⨆ lam' ∈ Λ', ENNReal.ofReal (∑ x : X, (S x : ℝ) * lam' x)) =
      ENNReal.ofReal (sSup ((fun lam' : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam' x) '' Λ')) := by
  refine le_antisymm (iSup₂_le fun lam' hlam' ↦ ?_) ?_
  · exact ENNReal.ofReal_le_ofReal (le_csSup (hbdd' S) ⟨lam', hlam', rfl⟩)
  · obtain ⟨M, hM⟩ := hbdd' S
    have hle_M :
        (⨆ lam' ∈ Λ', ENNReal.ofReal (∑ x : X, (S x : ℝ) * lam' x)) ≤ ENNReal.ofReal M :=
      iSup₂_le fun lam' hlam' ↦ ENNReal.ofReal_le_ofReal (hM ⟨lam', hlam', rfl⟩)
    have hne_top : (⨆ lam' ∈ Λ', ENNReal.ofReal (∑ x : X, (S x : ℝ) * lam' x)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_M
    refine (ENNReal.ofReal_le_iff_le_toReal hne_top).mpr (csSup_le (hΛ'.image _) ?_)
    rintro _ ⟨lam', hlam', rfl⟩
    have hsum_nn : 0 ≤ ∑ x : X, (S x : ℝ) * lam' x :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (Nat.cast_nonneg _) (hnn' lam' hlam' x)
    have hle := ENNReal.toReal_mono hne_top
      (le_biSup (fun τ : X → ℝ ↦ ENNReal.ofReal (∑ x : X, (S x : ℝ) * τ x)) hlam')
    rwa [ENNReal.toReal_ofReal hsum_nn] at hle

/-- Extended-real (`ℝ≥0∞`) weighted multiset process excursion covering theorem at $\alpha = e$
with explicit constant $L \ge 8 \cdot 10^{27}$: for any finite type $X$, $N \ge 1$, probability
vector $\mu$, and nonempty nonnegative collection $\Lambda \subseteq (X \to \mathbb{R})$ whose
`ℝ≥0∞` expected supremum satisfies $0 < E < \infty$ under `multinomialMeasure N μ` (without a
prior `BddAbove` assumption), the `ℝ≥0∞` upper excursion family admits a multiset cover of cost
at most $1 / 2$ wrt $\nu(x) = e N \mu(x)$. -/
theorem hasMultisetCoverOfCostLe_multinomial_excursion_ennreal
    {X : Type*} [Fintype X] {L : ℝ} {N : ℕ} (hL : 8 * (10 : ℝ) ^ 27 ≤ L) (hN : 1 ≤ N)
    (μ : StdSimplex ℝ≥0 X) {Λ : Set (X → ℝ)} (hΛ : Λ.Nonempty)
    (hnn : ∀ lam ∈ Λ, ∀ x, 0 ≤ lam x)
    (hE_pos : 0 < ∫⁻ W, (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : X, (W x : ℝ) * lam x))
      ∂multinomialMeasure N μ)
    (hE_top : (∫⁻ W, (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : X, (W x : ℝ) * lam x))
      ∂multinomialMeasure N μ) ≠ ⊤) :
    HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
      {S : X → ℕ |
        ENNReal.ofReal L *
          (∫⁻ W, (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : X, (W x : ℝ) * lam x))
            ∂multinomialMeasure N μ) ≤
          ⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : X, (S x : ℝ) * lam x)} := by
  classical
  let ν : X → ℝ := fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)
  let Φ : (X → ℕ) → ℝ≥0∞ := fun W ↦ ⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : X, (W x : ℝ) * lam x)
  let E_enn : ℝ≥0∞ := ∫⁻ W, Φ W ∂multinomialMeasure N μ
  have hlintegral_eq : ∀ Ψ : (X → ℕ) → ℝ≥0∞,
      (∫⁻ W, Ψ W ∂multinomialMeasure N μ) =
        ∑ W ∈ Finset.piAntidiag Finset.univ N, multinomialWeight μ.weights W * Ψ W := fun Ψ ↦ by
    rw [multinomialMeasure_def, lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hE_sum : E_enn =
      ∑ W ∈ Finset.piAntidiag Finset.univ N, multinomialWeight μ.weights W * Φ W :=
    hlintegral_eq Φ
  have hbdd_coord : ∀ x : X, 0 < (μ.weights x : ℝ) →
      BddAbove ((fun lam : X → ℝ ↦ lam x) '' Λ) := by
    intro x hx_pos
    let Wx : X → ℕ := Pi.single x N
    have hWx_sum : ∑ y : X, Wx y = N := by simp [Wx]
    have hWx_mem : Wx ∈ Finset.piAntidiag (Finset.univ : Finset X) N :=
      Finset.mem_piAntidiag.mpr ⟨hWx_sum, fun _ _ ↦ Finset.mem_univ _⟩
    have hWx_meas_ne : multinomialMeasure N μ {Wx} ≠ 0 := by
      rw [multinomialMeasure_singleton_ne_zero_iff]
      refine ⟨hWx_sum, fun y hy ↦ ?_⟩
      have hyx : y = x := by
        by_contra hne
        simp [Wx, hne] at hy
      subst hyx
      exact NNReal.coe_ne_zero.mp hx_pos.ne'
    have hWx_wt_ne : multinomialWeight μ.weights Wx ≠ 0 := by
      simpa [multinomialMeasure_singleton, hWx_sum] using hWx_meas_ne
    have hprod_le : multinomialWeight μ.weights Wx * Φ Wx ≤ E_enn := by
      rw [hE_sum]
      exact Finset.single_le_sum (f := fun W ↦ multinomialWeight μ.weights W * Φ W)
        (fun _ _ ↦ bot_le) hWx_mem
    have hprod_ne : multinomialWeight μ.weights Wx * Φ Wx ≠ ⊤ :=
      ne_top_of_le_ne_top hE_top hprod_le
    have hΦ_ne_top : Φ Wx ≠ ⊤ :=
      (ENNReal.lt_top_of_mul_ne_top_right hprod_ne hWx_wt_ne).ne
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    refine ⟨(Φ Wx).toReal / (N : ℝ), ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    have hsum_Wx : ∑ y : X, (Wx y : ℝ) * lam y = (N : ℝ) * lam x := by
      rw [Finset.sum_eq_single x]
      · simp [Wx]
      · intro y _ hy; simp [Wx, hy]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ x))
    have hle_Φ : ENNReal.ofReal ((N : ℝ) * lam x) ≤ Φ Wx := by
      rw [← hsum_Wx]
      exact le_biSup (fun τ : X → ℝ ↦ ENNReal.ofReal (∑ y : X, (Wx y : ℝ) * τ y)) hlam
    have htoReal := ENNReal.toReal_mono hΦ_ne_top hle_Φ
    rw [ENNReal.toReal_ofReal (mul_nonneg hN_pos.le (hnn lam hlam x)), mul_comm] at htoReal
    exact (le_div_iff₀ hN_pos).mpr htoReal
  let proj : (X → ℝ) → (X → ℝ) := fun lam x ↦ if 0 < (μ.weights x : ℝ) then lam x else 0
  let Λ' : Set (X → ℝ) := proj '' Λ
  have hΛ' : Λ'.Nonempty := hΛ.image proj
  have hnn' : ∀ lam' ∈ Λ', ∀ x : X, 0 ≤ lam' x := by
    rintro _ ⟨lam, hlam, rfl⟩ x
    dsimp only [proj]
    split_ifs
    · exact hnn lam hlam x
    · exact le_rfl
  let M : X → ℝ := fun x ↦ if hx : 0 < (μ.weights x : ℝ) then (hbdd_coord x hx).choose else 0
  have hM_le : ∀ lam' ∈ Λ', ∀ x : X, lam' x ≤ M x := by
    rintro _ ⟨lam, hlam, rfl⟩ x
    dsimp only [proj, M]
    split_ifs with hx
    · exact (hbdd_coord x hx).choose_spec ⟨lam, hlam, rfl⟩
    · exact le_rfl
  have hbdd' :
      ∀ S : X → ℕ, BddAbove ((fun lam' : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam' x) '' Λ') :=
    fun S ↦ ⟨∑ x : X, (S x : ℝ) * M x, by
      rintro _ ⟨lam', hlam', rfl⟩
      exact Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (hM_le lam' hlam' x) (Nat.cast_nonneg _)⟩
  let E_real : ℝ :=
    ∫ W, sSup ((fun lam' : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam' x) '' Λ')
      ∂multinomialMeasure N μ
  have hE_eq_lintegral :
      E_enn = ∫⁻ W, ENNReal.ofReal
        (sSup ((fun lam' : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam' x) '' Λ'))
        ∂multinomialMeasure N μ := by
    rw [hE_sum, hlintegral_eq]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    by_cases hsupp : ∃ x : X, W x ≠ 0 ∧ (μ.weights x : ℝ) = 0
    · obtain ⟨x, hxW, hxμ⟩ := hsupp
      have hwt0 : multinomialWeight μ.weights W = 0 := by
        by_contra hne
        have hμ_ne : μ.weights x ≠ 0 := (multinomialWeight_ne_zero_iff μ.weights W).mp hne x hxW
        exact hμ_ne (NNReal.coe_eq_zero.mp hxμ)
      rw [hwt0, zero_mul, zero_mul]
    · push Not at hsupp
      have hW_pos : ∀ x : X, W x ≠ 0 → 0 < (μ.weights x : ℝ) := fun x hxW ↦
        lt_of_le_of_ne (μ.weights x).2 (Ne.symm (hsupp x hxW))
      have hΦ_eq : Φ W =
          ENNReal.ofReal (sSup ((fun lam' : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam' x) '' Λ')) :=
        calc Φ W
            = ⨆ lam' ∈ Λ', ENNReal.ofReal (∑ x : X, (W x : ℝ) * lam' x) :=
                biSup_ofReal_image_eq fun _ _ x hxW ↦ by
                  dsimp only [proj]
                  exact ite_eq_left_iff.mpr fun h ↦ absurd (hW_pos x hxW) h
          _ = ENNReal.ofReal (sSup ((fun lam' : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam' x) '' Λ')) :=
                biSup_ofReal_eq_ofReal_sSup hΛ' hnn' hbdd' W
      rw [hΦ_eq]
  have hE_eq_ofReal : E_enn = ENNReal.ofReal E_real :=
    hE_eq_lintegral.trans
      (ofReal_integral_eq_lintegral_ofReal (integrable_multinomialMeasure _ N μ)
        (Filter.Eventually.of_forall (multiset_sSup_nonneg hΛ' hnn' hbdd'))).symm
  have hE_real_pos : 0 < E_real := ENNReal.ofReal_pos.mp (hE_eq_ofReal ▸ hE_pos)
  have hcov₁ : HasMultisetCoverOfCostLe ν (1 / 2)
      {S : X → ℕ |
        L * E_real ≤ sSup ((fun lam' : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam' x) '' Λ')} :=
    hasMultisetCoverOfCostLe_multinomial_excursion hL hN μ hΛ' hnn' hbdd' hE_real_pos
  let ℱ₀ : Set (X → ℕ) := {S : X → ℕ | ∃ x : X, S x ≠ 0 ∧ (μ.weights x : ℝ) = 0}
  let Z₀ : Finset X := Finset.univ.filter fun x : X ↦ (μ.weights x : ℝ) = 0
  let 𝒢₀ : Finset (X → ℕ) := Z₀.image fun x ↦ Pi.single x 1
  have hν_nn : ∀ x : X, 0 ≤ ν x := fun x ↦
    mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg N)) (μ.weights x).2
  have hcov₀ : HasMultisetCoverOfCostLe ν 0 ℱ₀ := by
    refine HasMultisetCoverOfCostLe.of_finset hν_nn 𝒢₀ ?_ ?_
    · rw [isMultisetCover_def]
      rintro S ⟨x₀, hx₀S, hx₀μ⟩
      refine ⟨Pi.single x₀ 1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀μ⟩)), fun x ↦ ?_⟩
      by_cases hx : x = x₀
      · subst hx; simpa using Nat.one_le_iff_ne_zero.mpr hx₀S
      · simp [hx]
    · refine (Finset.sum_eq_zero fun G hG ↦ ?_).le
      obtain ⟨x₀, hx₀Z, rfl⟩ := Finset.mem_image.mp hG
      have hx₀_zero : ν x₀ = 0 := by simp [ν, (Finset.mem_filter.mp hx₀Z).2]
      rw [multisetTermWeight_def]
      exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀_zero])
  refine ((hcov₁.union hcov₀ (by norm_num) le_rfl).mono_cost (by norm_num)).mono fun S hS ↦ ?_
  by_cases hsupp : ∃ x : X, S x ≠ 0 ∧ (μ.weights x : ℝ) = 0
  · exact Or.inr hsupp
  · left
    push Not at hsupp
    have hS_pos : ∀ x : X, S x ≠ 0 → 0 < (μ.weights x : ℝ) := fun x hxS ↦
      lt_of_le_of_ne (μ.weights x).2 (Ne.symm (hsupp x hxS))
    have hsup_eq : Φ S =
        ENNReal.ofReal (sSup ((fun lam' : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam' x) '' Λ')) :=
      calc Φ S
          = ⨆ lam' ∈ Λ', ENNReal.ofReal (∑ x : X, (S x : ℝ) * lam' x) :=
              biSup_ofReal_image_eq fun _ _ x hxS ↦ by
                dsimp only [proj]
                exact ite_eq_left_iff.mpr fun h ↦ absurd (hS_pos x hxS) h
        _ = ENNReal.ofReal (sSup ((fun lam' : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam' x) '' Λ')) :=
              biSup_ofReal_eq_ofReal_sSup hΛ' hnn' hbdd' S
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
    have hle_ofReal : ENNReal.ofReal (L * E_real) ≤
        ENNReal.ofReal (sSup ((fun lam' : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam' x) '' Λ')) := by
      rw [ENNReal.ofReal_mul hL_pos.le, ← hE_eq_ofReal, ← hsup_eq]
      exact Set.mem_ofPred_eq.mp hS
    exact (ENNReal.ofReal_le_ofReal_iff (multiset_sSup_nonneg hΛ' hnn' hbdd' S)).mp hle_ofReal

/-- Universal-constant extended-real (`ℝ≥0∞`) weighted multiset excursion covering theorem at
$\alpha = e$: there exists $L > 0$ such that for every finite type $X$, $N \ge 1$, probability
vector $\mu$, and nonempty nonnegative collection $\Lambda \subseteq (X \to \mathbb{R})$ with
$0 < \mathbb{E}\sup_{\boldsymbol{\lambda} \in \Lambda} \sum_{x \in X} \mathbf{W}(x) \lambda_x <
\infty$ in `ℝ≥0∞` (without a `BddAbove` hypothesis), the `ℝ≥0∞` upper excursion family admits a
multiset cover of cost at most $1 / 2$ wrt $\nu(x) = e N \mu(x)$. -/
theorem exists_const_hasMultisetCoverOfCostLe_multinomial_excursion_ennreal :
    ∃ L > (0 : ℝ), ∀ (X : Type*) [Fintype X] (N : ℕ) (μ : StdSimplex ℝ≥0 X)
      (Λ : Set (X → ℝ)), 1 ≤ N → Λ.Nonempty → (∀ lam ∈ Λ, ∀ x, 0 ≤ lam x) →
      0 < (∫⁻ W, (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : X, (W x : ℝ) * lam x))
        ∂multinomialMeasure N μ) →
      (∫⁻ W, (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : X, (W x : ℝ) * lam x))
        ∂multinomialMeasure N μ) ≠ ⊤ →
      HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
        {S : X → ℕ |
          ENNReal.ofReal L *
            (∫⁻ W, (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : X, (W x : ℝ) * lam x))
              ∂multinomialMeasure N μ) ≤
            ⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : X, (S x : ℝ) * lam x)} :=
  ⟨8 * (10 : ℝ) ^ 27, by positivity, fun _ _ _ μ _ hN hΛ hnn hE_pos hE_top ↦
    hasMultisetCoverOfCostLe_multinomial_excursion_ennreal le_rfl hN μ hΛ hnn hE_pos hE_top⟩

end MultisetExcursion

/-! ### 4. Equivalence Between Multiset Excursion Covering and Weighted Lower Bounds -/

section MultisetEquivalence

private lemma single_expectation_ge_of_excursion_core {X : Type*} [Fintype X]
    {N : ℕ} {L : ℝ} (hN : 1 ≤ N) (hL : 0 < L) (μ : StdSimplex ℝ≥0 X)
    {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ}
    (hnot_cov : ¬ HasMultisetCoverOfCostLe
      (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ x, 0 ≤ lam S x)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ x : X, (S x : ℝ) * lam S x)
    (hbdd : ∀ W : X → ℕ, BddAbove ((fun S ↦ ∑ x : X, (W x : ℝ) * lam S x) '' ℱ))
    (hcov_exc :
      0 < (∫ W, sSup ((fun τ : X → ℝ ↦ ∑ x : X, (W x : ℝ) * τ x) '' (lam '' ℱ))
        ∂multinomialMeasure N μ) →
      HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
        {S : X → ℕ |
          L * (∫ W, sSup ((fun τ : X → ℝ ↦ ∑ x : X, (W x : ℝ) * τ x) '' (lam '' ℱ))
            ∂multinomialMeasure N μ) ≤
            sSup ((fun τ : X → ℝ ↦ ∑ x : X, (S x : ℝ) * τ x) '' (lam '' ℱ))}) :
    1 / L ≤ ∫ W, sSup ((fun S ↦ ∑ x : X, (W x : ℝ) * lam S x) '' ℱ) ∂multinomialMeasure N μ := by
  have hℱ_ne : ℱ.Nonempty := nonempty_of_not_hasMultisetCoverOfCostLe hnot_cov
  let Λ : Set (X → ℝ) := lam '' ℱ
  have hΛ_ne : Λ.Nonempty := hℱ_ne.image lam
  have hΛ_nn : ∀ τ ∈ Λ, ∀ x : X, 0 ≤ τ x := by
    rintro _ ⟨S, hS, rfl⟩ x; exact hlam_nn S hS x
  have himg_eq : ∀ W : X → ℕ,
      ((fun τ : X → ℝ ↦ ∑ x : X, (W x : ℝ) * τ x) '' (lam '' ℱ)) =
        ((fun S : X → ℕ ↦ ∑ x : X, (W x : ℝ) * lam S x) '' ℱ) := fun W ↦ by
    rw [← Set.image_comp]; rfl
  have hΛ_bdd : ∀ W : X → ℕ, BddAbove ((fun τ : X → ℝ ↦ ∑ x : X, (W x : ℝ) * τ x) '' Λ) :=
    fun W ↦ (himg_eq W).symm ▸ hbdd W
  have hE_pos :
      0 < ∫ W, sSup ((fun τ : X → ℝ ↦ ∑ x : X, (W x : ℝ) * τ x) '' Λ)
        ∂multinomialMeasure N μ := by
    by_contra hnot_pos
    exact hnot_cov (hasMultisetCoverOfCostLe_of_not_integral_pos (Real.exp_pos 1).le hN μ
      hΛ_ne hΛ_nn hΛ_bdd hnot_pos fun S hS ↦
        ⟨lam S, ⟨S, hS, rfl⟩, lt_of_lt_of_le zero_lt_one (hlam_lb S hS)⟩)
  have hcov := hcov_exc hE_pos
  simp_rw [himg_eq] at hcov
  by_contra hlt
  push Not at hlt
  have hLE_lt_one : L * (∫ W, sSup ((fun S ↦ ∑ x : X, (W x : ℝ) * lam S x) '' ℱ)
      ∂multinomialMeasure N μ) < 1 := by
    have hmul := mul_lt_mul_of_pos_left hlt hL
    rwa [mul_one_div_cancel hL.ne'] at hmul
  refine hnot_cov (hcov.mono fun S hS ↦ hLE_lt_one.le.trans ?_)
  exact (hlam_lb S hS).trans (le_csSup (hbdd S) ⟨S, hS, rfl⟩)

/-- Reverse reduction from finite-family multiset excursion covering to the $N$-trial weighted
multinomial expectation lower bound for finite families $\mathcal{F}$ with identical constant
$L > 0$. -/
theorem multiset_multinomial_single_expectation_ge_of_excursion {X : Type*} [Fintype X]
    {N : ℕ} {L : ℝ} (hN : 1 ≤ N) (hL : 0 < L) (μ : StdSimplex ℝ≥0 X)
    (hexcursion : ∀ Λ : Set (X → ℝ), Λ.Nonempty → Λ.Finite → (∀ τ ∈ Λ, ∀ x, 0 ≤ τ x) →
      0 < (∫ W, sSup ((fun τ : X → ℝ ↦ ∑ x : X, (W x : ℝ) * τ x) '' Λ)
        ∂multinomialMeasure N μ) →
      HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
        {S : X → ℕ |
          L * (∫ W, sSup ((fun τ : X → ℝ ↦ ∑ x : X, (W x : ℝ) * τ x) '' Λ)
            ∂multinomialMeasure N μ) ≤
            sSup ((fun τ : X → ℝ ↦ ∑ x : X, (S x : ℝ) * τ x) '' Λ)})
    {ℱ : Set (X → ℕ)} (hℱ : ℱ.Finite) {lam : (X → ℕ) → X → ℝ}
    (hnot_cov : ¬ HasMultisetCoverOfCostLe
      (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i) :
    1 / L ≤ ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ) ∂multinomialMeasure N μ :=
  single_expectation_ge_of_excursion_core hN hL μ hnot_cov hlam_nn hlam_lb
    (fun _ ↦ (hℱ.image _).bddAbove)
    fun hE ↦ hexcursion (lam '' ℱ) ((nonempty_of_not_hasMultisetCoverOfCostLe hnot_cov).image lam)
      (hℱ.image lam) (by rintro _ ⟨S, hS, rfl⟩ x; exact hlam_nn S hS x) hE

/-- Reverse reduction from general pointwise-bounded multiset excursion covering to the $N$-trial
weighted multinomial expectation lower bound for arbitrary pointwise-bounded families
$\mathcal{F}$ with identical constant $L > 0$. -/
theorem multiset_multinomial_single_expectation_ge_of_excursion_bddAbove {X : Type*} [Fintype X]
    {N : ℕ} {L : ℝ} (hN : 1 ≤ N) (hL : 0 < L) (μ : StdSimplex ℝ≥0 X)
    (hexcursion : ∀ Λ : Set (X → ℝ), Λ.Nonempty → (∀ τ ∈ Λ, ∀ x, 0 ≤ τ x) →
      (∀ S : X → ℕ, BddAbove ((fun τ : X → ℝ ↦ ∑ x : X, (S x : ℝ) * τ x) '' Λ)) →
      0 < (∫ W, sSup ((fun τ : X → ℝ ↦ ∑ x : X, (W x : ℝ) * τ x) '' Λ)
        ∂multinomialMeasure N μ) →
      HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
        {S : X → ℕ |
          L * (∫ W, sSup ((fun τ : X → ℝ ↦ ∑ x : X, (W x : ℝ) * τ x) '' Λ)
            ∂multinomialMeasure N μ) ≤
            sSup ((fun τ : X → ℝ ↦ ∑ x : X, (S x : ℝ) * τ x) '' Λ)})
    {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ}
    (hnot_cov : ¬ HasMultisetCoverOfCostLe
      (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i)
    (hbdd : ∀ W : X → ℕ, BddAbove ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)) :
    1 / L ≤ ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ) ∂multinomialMeasure N μ :=
  single_expectation_ge_of_excursion_core hN hL μ hnot_cov hlam_nn hlam_lb hbdd fun hE ↦
    hexcursion (lam '' ℱ) ((nonempty_of_not_hasMultisetCoverOfCostLe hnot_cov).image lam)
      (by rintro _ ⟨S, hS, rfl⟩ x; exact hlam_nn S hS x)
      (fun W ↦ by
        have himg : ((fun τ : X → ℝ ↦ ∑ x : X, (W x : ℝ) * τ x) '' (lam '' ℱ)) =
            ((fun S : X → ℕ ↦ ∑ x : X, (W x : ℝ) * lam S x) '' ℱ) := by
          rw [← Set.image_comp]; rfl
        rw [himg]; exact hbdd W) hE

universe u in
/-- Elementary equivalence between the universal-constant positive weighted multiset excursion
covering principle and the universal-constant $N$-trial weighted expectation lower-bound principle
across all finite types $X : \mathrm{Type}\;u$ and sample sizes $N \ge 1$, proved purely by mutual
constant reductions ($L' := L$ forward and $L := L' + 1$ backward). -/
theorem exists_const_hasMultisetCoverOfCostLe_multinomial_excursion_iff :
    (∃ L > (0 : ℝ), ∀ (X : Type u) [Fintype X] (N : ℕ) (μ : StdSimplex ℝ≥0 X)
      (Λ : Set (X → ℝ)), 1 ≤ N → Λ.Nonempty → (∀ lam ∈ Λ, ∀ x, 0 ≤ lam x) →
      (∀ S : X → ℕ, BddAbove ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)) →
      0 < (∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
        ∂multinomialMeasure N μ) →
      HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
        {S : X → ℕ |
          L * (∫ W, sSup ((fun lam : X → ℝ ↦ ∑ x : X, (W x : ℝ) * lam x) '' Λ)
            ∂multinomialMeasure N μ) ≤
            sSup ((fun lam : X → ℝ ↦ ∑ x : X, (S x : ℝ) * lam x) '' Λ)}) ↔
    (∃ L' > (0 : ℝ), ∀ (X : Type u) [Fintype X] (N : ℕ) (μ : StdSimplex ℝ≥0 X)
      (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ),
      1 ≤ N →
      ¬ HasMultisetCoverOfCostLe
        (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ →
      (∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i) →
      (∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i) →
      (∀ W : X → ℕ, BddAbove ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)) →
      1 / L' ≤
        ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ) ∂multinomialMeasure N μ) :=
  ⟨fun ⟨L, hL, hall⟩ ↦ ⟨L, hL, fun X _ N μ ℱ lam hN hnc hnn hlb hbdd ↦
      multiset_multinomial_single_expectation_ge_of_excursion_bddAbove hN hL μ
        (fun Λ hΛ hτ hbddΛ hE ↦ hall X N μ Λ hN hΛ hτ hbddΛ hE) hnc hnn hlb hbdd⟩,
   fun ⟨L', hL', hall⟩ ↦ ⟨L' + 1, by linarith, fun X _ N μ Λ hN hΛ hnn hbdd hE ↦
      hasMultisetCoverOfCostLe_multinomial_excursion_of_expectation_ge (Real.exp_pos 1) hN μ hL'
        (by linarith) (fun ℱ lam hnc hnn' hlb hbdd' ↦
          hall X N μ ℱ lam hN hnc hnn' hlb hbdd') hΛ hnn hbdd hE⟩⟩

end MultisetEquivalence

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 2` verifying joint satisfiability of all hypotheses of
`multiset_multinomial_single_expectation_ge` at $N = 1$, $L' = 4 \cdot 10^{27}$, uniform interior
simplex weights $\mu = (1 / 2, 1 / 2)$, and $\mathcal{F} = \{\mathrm{Pi.single}\;0\;1\}$. -/
theorem multiset_multinomial_single_expectation_ge_single_fin_two :
    let N : ℕ := 1
    let L' : ℝ := 4 * (10 : ℝ) ^ 27
    let μ : StdSimplex ℝ≥0 (Fin 2) :=
      { weights := Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0)
        nonneg := fun _ ↦ bot_le
        total := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; norm_num }
    let ℱ : Set (Fin 2 → ℕ) := {Pi.single (0 : Fin 2) 1}
    let lam : (Fin 2 → ℕ) → Fin 2 → ℝ := fun _ _ ↦ 1
    (4 * (10 : ℝ) ^ 27 ≤ L' ∧ 1 ≤ N ∧
      ¬ HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ ∧
      (∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i) ∧ (∀ S ∈ ℱ, 1 ≤ ∑ i : Fin 2, (S i : ℝ) * lam S i) ∧
      (∀ W : Fin 2 → ℕ, BddAbove ((fun S ↦ ∑ i : Fin 2, (W i : ℝ) * lam S i) '' ℱ))) ∧
    1 / L' ≤ ∫ W, sSup ((fun S ↦ ∑ i : Fin 2, (W i : ℝ) * lam S i) '' ℱ)
      ∂multinomialMeasure N μ := by
  intro N L' μ ℱ lam
  let ν₀ : Fin 2 → ℝ := fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)
  have hν₀_eq : ∀ x : Fin 2, ν₀ x = Real.exp 1 / 2 := fun x ↦ by
    simp only [ν₀, N, μ, Finsupp.coe_equivFunOnFinite_symm, Nat.cast_one, mul_one,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; ring
  have hν₀_nn : ∀ x : Fin 2, 0 ≤ ν₀ x := fun x ↦ by rw [hν₀_eq x]; positivity
  have hnot_cov : ¬ HasMultisetCoverOfCostLe ν₀ (1 / 2) ℱ := fun hcov ↦ by
    obtain ⟨𝒢, hcovG, hcost⟩ := (hasMultisetCoverOfCostLe_iff_exists_finset_of_finite
      (Set.finite_singleton _) hν₀_nn (by norm_num)).mp hcov
    obtain ⟨G, hG, hle⟩ :=
      (isMultisetCover_def _ _).mp hcovG (Pi.single 0 1) (Set.mem_singleton _)
    have h1_le : (1 : ℝ) ≤ multisetTermWeight ν₀ G := by
      have hG1 : G 1 = 0 := Nat.eq_zero_of_le_zero (by simpa using hle 1)
      rcases (by have h0 := hle 0; simp at h0; omega : G 0 = 0 ∨ G 0 = 1) with h0 | h0
      · rw [show G = 0 from funext fun i ↦ by fin_cases i <;> assumption, multisetTermWeight_zero]
      · rw [multisetTermWeight_def, Fin.prod_univ_two, h0, hG1, hν₀_eq 0, hν₀_eq 1]
        have hgt : (2 : ℝ) < Real.exp 1 := by
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        norm_num at hgt ⊢; linarith
    linarith [Finset.single_le_sum (fun H _ ↦ multisetTermWeight_nonneg hν₀_nn H) hG]
  have hnn : ∀ S ∈ ℱ, ∀ i : Fin 2, 0 ≤ lam S i := fun _ _ _ ↦ zero_le_one
  have hlb : ∀ S ∈ ℱ, (1 : ℝ) ≤ ∑ i : Fin 2, (S i : ℝ) * lam S i := fun S hS ↦ by
    rw [Set.mem_singleton_iff.mp hS, Fin.sum_univ_two]; norm_num [lam]
  have hbdd : ∀ W : Fin 2 → ℕ, BddAbove ((fun S ↦ ∑ i : Fin 2, (W i : ℝ) * lam S i) '' ℱ) :=
    fun _ ↦ ((Set.finite_singleton _).image _).bddAbove
  exact ⟨⟨le_rfl, le_rfl, hnot_cov, hnn, hlb, hbdd⟩,
    multiset_multinomial_single_expectation_ge le_rfl le_rfl μ hnot_cov hnn hlb hbdd⟩

/-- Concrete `[Nontrivial]` witness on `Fin 2` verifying joint satisfiability of all hypotheses of
`hasMultisetCoverOfCostLe_multinomial_excursion` for the coordinate-basis family
$\Lambda = \{(1, 0), (0, 1)\}$ at $N = 1$, $L = 8 \cdot 10^{27}$, and uniform interior simplex
weights $\mu = (1 / 2, 1 / 2)$. -/
theorem hasMultisetCoverOfCostLe_multinomial_excursion_pair_basis_fin_two :
    let N : ℕ := 1
    let L : ℝ := 8 * (10 : ℝ) ^ 27
    let μ : StdSimplex ℝ≥0 (Fin 2) :=
      { weights := Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0)
        nonneg := fun _ ↦ bot_le
        total := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; norm_num }
    let Λ : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    (8 * (10 : ℝ) ^ 27 ≤ L ∧ 1 ≤ N ∧ Λ.Nonempty ∧
      (∀ lam ∈ Λ, ∀ x : Fin 2, 0 ≤ lam x) ∧
      (∀ S : Fin 2 → ℕ,
        BddAbove ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (S x : ℝ) * lam x) '' Λ)) ∧
      0 < (∫ W : Fin 2 → ℕ,
        sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ)
        ∂multinomialMeasure N μ)) ∧
    HasMultisetCoverOfCostLe (fun x : Fin 2 ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
      {S : Fin 2 → ℕ |
        L * (∫ W : Fin 2 → ℕ,
          sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ)
          ∂multinomialMeasure N μ) ≤
          sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (S x : ℝ) * lam x) '' Λ)} := by
  intro N L μ Λ
  have hΛ : Λ.Nonempty := ⟨![1, 0], Or.inl rfl⟩
  have hfin : Λ.Finite := (Set.finite_singleton _).insert _
  have hnn : ∀ lam ∈ Λ, ∀ x : Fin 2, 0 ≤ lam x := by
    rintro lam (rfl | rfl) x <;> fin_cases x <;> norm_num
  have hbdd : ∀ S : Fin 2 → ℕ,
      BddAbove ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (S x : ℝ) * lam x) '' Λ) :=
    fun S ↦ (hfin.image _).bddAbove
  have hμ0 : 0 < (μ.weights 0 : ℝ) := by
    simp [μ]
  have hE : 0 < (∫ W : Fin 2 → ℕ,
      sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ)
      ∂multinomialMeasure N μ) :=
    (integral_multinomial_sSup_pos_iff le_rfl μ hΛ hnn hbdd).mpr
      ⟨![1, 0], Or.inl rfl, 0, hμ0, by norm_num⟩
  exact ⟨⟨le_rfl, le_rfl, hΛ, hnn, hbdd, hE⟩,
    hasMultisetCoverOfCostLe_multinomial_excursion le_rfl le_rfl μ hΛ hnn hbdd hE⟩

end Witnesses

end Papers.arxiv_2204_10309
