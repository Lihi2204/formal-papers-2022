module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Azimi, I. Akbarbaglu, M. Asadipour,
   "Convex-Cyclic Weighted Translations On Locally Compact Groups", arXiv:2211.01623,
   https://arxiv.org/abs/2211.01623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.ConvexCyclicity
public import PaperLib.MeasureTheory.Group.WeightedTranslation
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2211_01623.Defs
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Papers.arxiv_2211_01623.Criteria
import Papers.arxiv_2211_01623.TheoremA
import Papers.arxiv_2211_01623.TheoremB

/-!
# Example 2: Discrete Weighted Shift on $\mathbb{Z}$

This module formalizes Example 2.6 (Example 2) of M. R. Azimi, I. Akbarbaglu, and M. Asadipour,
*Convex-Cyclic Weighted Translations On Locally Compact Groups* (`arXiv:2211.01623`), in Lean with
standard axioms.

For the discrete group $G = \mathbb{Z}$ (written multiplicatively as `Multiplicative ℤ`) with
counting measure $\vartheta = \text{Measure.count}$, aperiodic translation element
$g = -1 \in \mathbb{Z}$, and weight $w * \delta_{-1}$ where $w(i) = 2$ for $i \ge 1$ and
$w(i) = 1$ for $i \le 0$, the module establishes:

- membership $g = -1 \in \mathfrak{AP}(\mathbb{Z})$ (`example2_aperiodic`);
- convex-transitivity and convex-cyclicity of $T_{g, w * \delta_g}$ on
  $L^p(\mathbb{Z}, \vartheta)$ ($1 \le p < \infty$) via Theorem 2.1 (Theorem A), case (ii)
  (`example2_isConvexTransitive_and_isConvexCyclic`);
- emptiness of the dual point spectrum $\sigma_p(T_{g, w * \delta_g}^*) = \emptyset$
  (`example2_empty_dual_pointSpectrum`);
- cardinality, shift disjointness, counting-measure collapse below $\theta^r$, forward cocycle
  divergence, negatively shifted cocycle collapse, unconditional existence of $\theta^2$-close
  approximants with empty exceptional sets $A, B, C, D$, and full satisfaction of Theorem 2.3
  (Theorem B) on intervals $K_{N_0} = \{m + 1, \dots, m + N_0\} \subseteq \mathbb{Z}$
  (`example2Interval`, `example2Interval_measure`, `example2Interval_disjoint_pow`,
  `example2_count_eq_zero_of_lt_rpow`, `example2_forwardProduct_tendsto_atTop`,
  `example2_forwardProduct_convex_sum_gt_of_approx`,
  `example2_shifted_backwardProduct_convex_sum_eq_one`,
  `example2_shifted_backwardProduct_convex_sum_tendsto_one`,
  `example2_exists_approx_and_forwardProduct_gt`, `example2_satisfies_theoremB`).

## Main declarations

- `Papers.arxiv_2211_01623.example2BaseWeight`,
  `Papers.arxiv_2211_01623.example2WeightFun`,
  `Papers.arxiv_2211_01623.example2Weight`: base weight $w$, shifted weight $w * \delta_{-1}$,
  and bundled weight in $\Psi(\mathbb{Z})$.
- `Papers.arxiv_2211_01623.example2_aperiodic`: proof that $-1 \in \mathfrak{AP}(\mathbb{Z})$.
- `Papers.arxiv_2211_01623.example2_isConvexTransitive_and_isConvexCyclic`: convex-transitivity
  and convex-cyclicity of $T_{-1, w * \delta_{-1}}$ on $L^p(\mathbb{Z})$ ($1 \le p < \infty$).
- `Papers.arxiv_2211_01623.example2_empty_dual_pointSpectrum`: proof that
  $\sigma_p(T_{-1, w * \delta_{-1}}^*) = \emptyset$.
- `Papers.arxiv_2211_01623.example2Interval`,
  `Papers.arxiv_2211_01623.example2Interval_measure`,
  `Papers.arxiv_2211_01623.example2Interval_disjoint_pow`,
  `Papers.arxiv_2211_01623.example2_count_eq_zero_of_lt_rpow`,
  `Papers.arxiv_2211_01623.example2_forwardProduct_tendsto_atTop`,
  `Papers.arxiv_2211_01623.example2_forwardProduct_convex_sum_gt_of_approx`,
  `Papers.arxiv_2211_01623.example2_shifted_backwardProduct_convex_sum_eq_one`,
  `Papers.arxiv_2211_01623.example2_shifted_backwardProduct_convex_sum_tendsto_one`,
  `Papers.arxiv_2211_01623.example2_exists_approx_and_forwardProduct_gt`,
  `Papers.arxiv_2211_01623.example2_satisfies_theoremB`: interval, small-set collapse,
  cocycle asymptotics, empty exceptional sets, and instantiation of Theorem 2.3 (Theorem B).

## Source correspondence

Corresponds to `main.tex` (Section 2, Example 2.6, lines 578--638):

- Base weight $w$ and shifted weight $w * \delta_g$ for $g = -1$: `example2BaseWeight`,
  `example2WeightFun`, `example2Weight`, `example2_aperiodic`.
- Convex-transitivity and convex-cyclicity via Theorem 2.1 (Theorem A) case (ii):
  `example2_isConvexTransitive_and_isConvexCyclic`.
- Empty dual point spectrum $\sigma_p(T^*) = \emptyset$: `example2_empty_dual_pointSpectrum`.
- Interval $K_{N_0}$, small-set collapse, cocycle asymptotics, exceptional sets $A, B, C, D$, and
  instantiation of Theorem 2.3 (Theorem B): `example2Interval`, `example2Interval_measure`,
  `example2Interval_disjoint_pow`, `example2_count_eq_zero_of_lt_rpow`,
  `example2_forwardProduct_tendsto_atTop`, `example2_forwardProduct_convex_sum_gt_of_approx`,
  `example2_shifted_backwardProduct_convex_sum_eq_one`,
  `example2_shifted_backwardProduct_convex_sum_tendsto_one`,
  `example2_exists_approx_and_forwardProduct_gt`, `example2_satisfies_theoremB`.

## Formalization Notes

- **Shift typo in set $D$ (`main.tex:621-625`)**: The middle ($j = 1$) summand of $D$ in
  `main.tex:623` writes $h(x + N_0 + 1)$ without $- n$;
  `example2_exists_approx_and_forwardProduct_gt` uses the uniform shift $h(x + N_0 + j - n)$ for
  every $0 \le j \le n$, matching $(P_n(T)h)(x - n)$ and the $j = 0$ and $j = n$ terms.
- **Divergence and negative-interval generality (`main.tex:604,632-637`)**: The forward cocycle
  divergence $\sum_{j=0}^n a_j \prod_{i=1}^{N_0+j} w(x+i) \to \infty$ holds for the convex
  polynomial coefficients witnessing $\Vert P_n(T)(h) - \chi_{K_{N_0}}\Vert_p \le \theta^2$ as
  $\theta \to 0^+$ (`example2_forwardProduct_convex_sum_gt_of_approx`,
  `example2_exists_approx_and_forwardProduct_gt`) as well as for any convex coefficient array whose
  individual degree weights vanish as $n \to \infty$ (`example2_forwardProduct_tendsto_atTop`), and
  `example2_exists_approx_and_forwardProduct_gt` holds for arbitrary $m \in \mathbb{Z}$ (with
  `example2_shifted_backwardProduct_convex_sum_eq_one` specializing to $m + N_0 \le -N_0$).
-/

public section

namespace Papers.arxiv_2211_01623

open Filter MeasureTheory Polynomial
open scoped ENNReal NNReal Topology

/-! ### 1. Base Weight, Shifted Weight, and Aperiodicity -/

section WeightAndAperiodicity

/-- Base weight $w = \{w_i\}_{i \in \mathbb{Z}}$ for Example 2: $w(x) = 2$ for $x \ge 1$ and
$w(x) = 1$ for $x \le 0$. -/
@[expose, nolint defsWithUnderscore] def example2BaseWeight (x : Multiplicative ℤ) : ℝ :=
  if 1 ≤ Multiplicative.toAdd x then 2 else 1

/-- Definitional equality for `example2BaseWeight`. -/
lemma example2BaseWeight_def :
    example2BaseWeight = fun x : Multiplicative ℤ ↦ if 1 ≤ Multiplicative.toAdd x then 2 else 1 :=
  rfl

/-- Pointwise evaluation of `example2BaseWeight`. -/
@[simp, grind =]
lemma example2BaseWeight_apply (x : Multiplicative ℤ) :
    example2BaseWeight x = if 1 ≤ Multiplicative.toAdd x then 2 else 1 :=
  rfl

/-- Evaluation of `example2BaseWeight` at `Multiplicative.ofAdd m` for `1 ≤ m`. -/
lemma example2BaseWeight_ofAdd_of_one_le {m : ℤ} (hm : 1 ≤ m) :
    example2BaseWeight (Multiplicative.ofAdd m) = 2 := by
  simp [hm]

/-- Evaluation of `example2BaseWeight` at `Multiplicative.ofAdd m` for `m ≤ 0`. -/
lemma example2BaseWeight_ofAdd_of_le_zero {m : ℤ} (hm : m ≤ 0) :
    example2BaseWeight (Multiplicative.ofAdd m) = 1 := by
  have hnot : ¬ (1 : ℤ) ≤ m := by omega
  simp [hnot]

/-- `example2BaseWeight` is bounded below by `1` everywhere. -/
lemma one_le_example2BaseWeight (x : Multiplicative ℤ) : 1 ≤ example2BaseWeight x := by
  rw [example2BaseWeight_apply]
  split_ifs <;> norm_num

/-- `example2BaseWeight` is strictly positive everywhere. -/
lemma example2BaseWeight_pos (x : Multiplicative ℤ) : 0 < example2BaseWeight x :=
  lt_of_lt_of_le zero_lt_one (one_le_example2BaseWeight x)

/-- `example2BaseWeight` is bounded above by `2` everywhere. -/
lemma example2BaseWeight_le_two (x : Multiplicative ℤ) : example2BaseWeight x ≤ 2 := by
  rw [example2BaseWeight_apply]
  split_ifs <;> norm_num

/-- Shifted weight function $w * \delta_g$ for $g = -1 \in \mathbb{Z}$. -/
@[expose, nolint defsWithUnderscore] def example2WeightFun : Multiplicative ℤ → ℝ :=
  diracConv example2BaseWeight (Multiplicative.ofAdd (-1 : ℤ))

/-- Definitional equality for `example2WeightFun`. -/
lemma example2WeightFun_def :
    example2WeightFun = diracConv example2BaseWeight (Multiplicative.ofAdd (-1 : ℤ)) :=
  rfl

/-- Pointwise evaluation of `example2WeightFun`: $(w * \delta_{-1})(x) = w(x + 1)$. -/
@[simp, grind =]
lemma example2WeightFun_apply (x : Multiplicative ℤ) :
    example2WeightFun x =
      example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + 1)) := by
  rw [example2WeightFun_def, diracConv_apply, ← ofAdd_neg, ← ofAdd_toAdd x, ← ofAdd_add,
    toAdd_ofAdd, neg_neg]

/-- Evaluation of `example2WeightFun` at `Multiplicative.ofAdd m` for `0 ≤ m`. -/
lemma example2WeightFun_ofAdd_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    example2WeightFun (Multiplicative.ofAdd m) = 2 := by
  rw [example2WeightFun_apply, toAdd_ofAdd]
  exact example2BaseWeight_ofAdd_of_one_le (by omega)

/-- Evaluation of `example2WeightFun` at `Multiplicative.ofAdd m` for `m ≤ -1`. -/
lemma example2WeightFun_ofAdd_of_le_neg_one {m : ℤ} (hm : m ≤ -1) :
    example2WeightFun (Multiplicative.ofAdd m) = 1 := by
  rw [example2WeightFun_apply, toAdd_ofAdd]
  exact example2BaseWeight_ofAdd_of_le_zero (by omega)

/-- Bundled weight $w * \delta_{-1} \in \Psi(\mathbb{Z})$ with respect to counting measure. -/
@[expose, nolint defsWithUnderscore]
def example2Weight : PsiWeight (Multiplicative ℤ) Measure.count where
  toFun := example2WeightFun
  aestronglyMeasurable' := by
    have : Countable (Multiplicative ℤ) :=
      Function.Injective.countable Multiplicative.toAdd.injective
    exact (measurable_of_countable example2WeightFun).aestronglyMeasurable
  pos' x := by
    rw [example2WeightFun_apply]
    exact example2BaseWeight_pos _
  exists_le' := ⟨2, fun x ↦ by
    rw [example2WeightFun_apply]
    exact example2BaseWeight_le_two _⟩

/-- Definitional equality for `example2Weight`. -/
lemma example2Weight_def :
    (example2Weight : Multiplicative ℤ → ℝ) = example2WeightFun :=
  rfl

/-- Pointwise evaluation of `example2Weight`. -/
@[simp, grind =]
lemma example2Weight_apply (x : Multiplicative ℤ) :
    example2Weight x = example2WeightFun x :=
  rfl

/-- The translation element $g = -1 \in \mathbb{Z}$ belongs to $\mathfrak{AP}(\mathbb{Z})$. -/
theorem example2_aperiodic :
    Multiplicative.ofAdd (-1 : ℤ) ∈ aperiodicElements (Multiplicative ℤ) := by
  rw [mem_aperiodicElements_iff, MeasureTheory.isAperiodicElement_iff]
  have hzpowers :
      (Subgroup.zpowers (Multiplicative.ofAdd (-1 : ℤ)) : Set (Multiplicative ℤ)) = Set.univ := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_univ, iff_true]
    refine ⟨-Multiplicative.toAdd x, ?_⟩
    simp [← ofAdd_zsmul]
  rw [hzpowers, closure_univ]
  intro hcomp
  have hfin : Finite (Multiplicative ℤ) := Set.finite_univ_iff.mp hcomp.finite_of_discrete
  have hinf : Infinite (Multiplicative ℤ) :=
    (Equiv.infinite_iff Multiplicative.toAdd).mpr inferInstance
  exact not_finite (Multiplicative ℤ)

end WeightAndAperiodicity

/-! ### 2. Convex-Transitivity and Convex-Cyclicity via Theorem A Case (ii) -/

section ConvexCyclicity

private lemma example2_forwardProduct_eq (k : ℕ) (x : Multiplicative ℤ) :
    forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight k x =
      ∏ i ∈ Finset.range k,
        example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) + 1)) := by
  rw [forwardProduct_eq_prod_diracConv]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [diracConv_apply, example2Weight_apply, example2WeightFun_apply, ← ofAdd_nsmul,
    ← ofAdd_neg, ← ofAdd_toAdd x, ← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd]
  congr 1; simp only [nsmul_eq_mul, mul_neg_one, neg_neg]

private lemma example2_backwardProduct_eq (k : ℕ) (x : Multiplicative ℤ) :
    backwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight k x =
      ∏ i ∈ Finset.Icc 1 k,
        example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x - (i : ℤ) + 1)) := by
  rw [backwardProduct_eq_prod_diracConv]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [diracConv_apply, example2Weight_apply, example2WeightFun_apply, inv_pow, inv_inv,
    ← ofAdd_nsmul, ← ofAdd_toAdd x, ← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd]
  congr 1; simp only [nsmul_eq_mul, mul_neg_one, sub_eq_add_neg]

private lemma example2_backwardProduct_le_of_le (k : ℕ) {x : Multiplicative ℤ} {M : ℕ}
    (hx : Multiplicative.toAdd x ≤ (M : ℤ)) :
    backwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight k x ≤ (2 : ℝ) ^ M := by
  rw [example2_backwardProduct_eq]
  have hprod_le :
      ∏ i ∈ Finset.Icc 1 k,
          example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x - (i : ℤ) + 1)) ≤
        ∏ i ∈ Finset.Icc 1 k, (if i ≤ M then (2 : ℝ) else 1) := by
    suffices hgen : ∀ s : Finset ℕ,
        (0 : ℝ) ≤ ∏ i ∈ s,
          example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x - (i : ℤ) + 1)) ∧
        ∏ i ∈ s,
          example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x - (i : ℤ) + 1)) ≤
          ∏ i ∈ s, (if i ≤ M then (2 : ℝ) else 1) from (hgen _).2
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_pos := (example2BaseWeight_pos
        (Multiplicative.ofAdd (Multiplicative.toAdd x - (a : ℤ) + 1))).le
      have ha_le : example2BaseWeight
          (Multiplicative.ofAdd (Multiplicative.toAdd x - (a : ℤ) + 1)) ≤
          if a ≤ M then (2 : ℝ) else 1 := by
        split_ifs with hi
        · exact example2BaseWeight_le_two _
        · exact (example2BaseWeight_ofAdd_of_le_zero (by omega)).le
      exact ⟨by nlinarith [ih.1], by nlinarith [ih.1, ih.2]⟩
  refine hprod_le.trans ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  refine pow_le_pow_right₀ (by norm_num) ?_
  have hsub : (Finset.Icc 1 k).filter (· ≤ M) ⊆ Finset.Icc 1 M := fun i hi ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hi; rw [Finset.mem_Icc]; exact ⟨hi.1.1, hi.2⟩
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma example2_forwardProduct_ge_of_ge {k : ℕ} {x : Multiplicative ℤ} {N : ℕ}
    (hk : N ≤ k) (hx : -(N : ℤ) ≤ Multiplicative.toAdd x) :
    (2 : ℝ) ^ (k - N) ≤ forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight k x := by
  rw [example2_forwardProduct_eq]
  have hunion : Finset.range N ∪ Finset.Ico N k = Finset.range k := by
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range N) (Finset.Ico N k) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
  have hhead_ge_one : (1 : ℝ) ≤ ∏ i ∈ Finset.range N,
      example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) + 1)) := by
    induction Finset.range N using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 := one_le_example2BaseWeight
        (Multiplicative.ofAdd (Multiplicative.toAdd x + (a : ℤ) + 1))
      nlinarith
  have heq_two : ∏ i ∈ Finset.Ico N k,
      example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) + 1)) =
      (2 : ℝ) ^ (k - N) := by
    calc
      ∏ i ∈ Finset.Ico N k,
          example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) + 1))
        = ∏ _i ∈ Finset.Ico N k, (2 : ℝ) := Finset.prod_congr rfl fun i hi ↦ by
            rw [Finset.mem_Ico] at hi; exact example2BaseWeight_ofAdd_of_one_le (by omega)
      _ = (2 : ℝ) ^ (k - N) := by simp [Nat.card_Ico]
  rw [← hunion, Finset.prod_union hdisj, heq_two]
  have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (k - N) := by positivity
  nlinarith

/-- **Example 2 (convex-transitivity and convex-cyclicity)**: for every $1 \le p < \infty$, the
weighted translation operator $T_{-1, w * \delta_{-1}}$ on $L^p(\mathbb{Z}, \vartheta)$ is both
convex-transitive and convex-cyclic by Theorem , case (ii) ($\beta = 1$). -/
theorem example2_isConvexTransitive_and_isConvexCyclic
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dynamics.IsConvexTransitive
        (weightedTranslation (Measure.count : Measure (Multiplicative ℤ)) p
          (Multiplicative.ofAdd (-1 : ℤ)) example2Weight) ∧
      Dynamics.IsConvexCyclic
        (weightedTranslation (Measure.count : Measure (Multiplicative ℤ)) p
          (Multiplicative.ofAdd (-1 : ℤ)) example2Weight) := by
  have hcount : Countable (Multiplicative ℤ) :=
    Function.Injective.countable Multiplicative.toAdd.injective
  have hcount_reg : Measure.Regular (Measure.count : Measure (Multiplicative ℤ)) :=
    { lt_top_of_isCompact := fun _ hK ↦ Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      outerRegular := fun _ _ _ hr ↦ ⟨_, Set.Subset.rfl, isOpen_discrete _, hr⟩
      innerRegular := fun U _ r hr ↦ by
        by_cases hUfin : U.Finite
        · exact ⟨U, Set.Subset.rfl, hUfin.isCompact, hr⟩
        · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hr.ne_top
          obtain ⟨s, hsU, hscard⟩ := Set.Infinite.exists_subset_card_eq hUfin n
          refine ⟨(s : Set (Multiplicative ℤ)), hsU, s.finite_toSet.isCompact, ?_⟩
          rw [Measure.count_apply_finset, hscard]; exact hn }
  refine theoremA_eq_one (Measure.count : Measure (Multiplicative ℤ)) p hp
    (Multiplicative.ofAdd (-1 : ℤ)) example2Weight ?_
  intro K hK _
  have hKfin : K.Finite := hK.finite_of_discrete
  let M : ℕ := hKfin.toFinset.sup fun y ↦ (max (Multiplicative.toAdd y) 0).toNat
  let N : ℕ := hKfin.toFinset.sup fun y ↦ (max (-Multiplicative.toAdd y) 0).toNat
  refine ⟨fun k ↦ k + 1, fun _ ↦ K, fun _ _ hab ↦ Nat.add_lt_add_right hab 1,
    fun _ ↦ ⟨Set.Subset.rfl, hK.measurableSet⟩, by simp, ?_, ?_⟩
  · have hnorm_le : ∀ k : ℕ,
        eLpNorm (K.indicator fun x : Multiplicative ℤ ↦
          ((k + 1 : ℕ) : ℝ)⁻¹ *
            backwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight (k + 1) x) ∞
          Measure.count ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ M) := by
      intro k
      rw [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ K
      · simp only [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
        have hpos : 0 ≤ ((k + 1 : ℕ) : ℝ)⁻¹ *
            backwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight (k + 1) x :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (backwardProduct_pos _ (fun y ↦ example2Weight.pos y) _ _).le
        rw [abs_of_nonneg hpos]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
          (inv_nonneg.mpr (Nat.cast_nonneg _)))
        have hxM : Multiplicative.toAdd x ≤ (M : ℤ) := by
          have := Finset.le_sup (f := fun y ↦ (max (Multiplicative.toAdd y) 0).toNat)
            (hKfin.mem_toFinset.mpr hx); omega
        exact example2_backwardProduct_le_of_le (k + 1) hxM
      · simp [Set.indicator_of_notMem hx]
    have hlim_rhs : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ M) atTop (nhds 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa only [zero_mul] using hinv.mul_const ((2 : ℝ) ^ M)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall hnorm_le)
    rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal hlim_rhs
  · have hnorm_le : ∀ᶠ k : ℕ in atTop,
        eLpNorm (K.indicator fun x : Multiplicative ℤ ↦
          ((k + 1 : ℕ) : ℝ) *
            (forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight (k + 1) x)⁻¹) ∞
          Measure.count ≤
        ENNReal.ofReal ((2 : ℝ) ^ N * (((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (k + 1))) := by
      refine (eventually_ge_atTop N).mono fun k hk ↦ ?_
      rw [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ K
      · simp only [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
        have hfpos := forwardProduct_pos (Multiplicative.ofAdd (-1 : ℤ))
          (fun y ↦ example2Weight.pos y) (k + 1) x
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hfpos.le))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hxN : -(N : ℤ) ≤ Multiplicative.toAdd x := by
          have := Finset.le_sup (f := fun y ↦ (max (-Multiplicative.toAdd y) 0).toNat)
            (hKfin.mem_toFinset.mpr hx); omega
        have hinv_le : (forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight (k + 1) x)⁻¹ ≤
            ((2 : ℝ) ^ (k + 1 - N))⁻¹ :=
          inv_anti₀ (by positivity) (example2_forwardProduct_ge_of_ge (by omega) hxN)
        have hpow_eq : ((2 : ℝ) ^ (k + 1 - N))⁻¹ = (2 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ (k + 1) := by
          have hsplit : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ N * (2 : ℝ) ^ (k + 1 - N) := by
            rw [← pow_add]; congr 1; omega
          rw [inv_pow, hsplit, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
        calc
          ((k + 1 : ℕ) : ℝ) *
              (forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight (k + 1) x)⁻¹
            ≤ ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (k + 1 - N))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg _)
          _ = (2 : ℝ) ^ N * (((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (k + 1)) := by rw [hpow_eq]; ring
      · simp [Set.indicator_of_notMem hx]
    have hlim_seq : Tendsto (fun m : ℕ ↦ (m : ℝ) * ((2 : ℝ)⁻¹) ^ m) atTop (nhds 0) := by
      have hsub : ∀ m : ℕ, 0 ≤ (m : ℝ) * ((2 : ℝ)⁻¹) ^ m ∧
          (m : ℝ) * ((2 : ℝ)⁻¹) ^ m ≤ 2 * ((2 : ℝ)⁻¹) ^ (m / 2) := by
        intro m; refine ⟨by positivity, ?_⟩
        have hm_le : (m : ℝ) ≤ 2 * (2 : ℝ) ^ (m - m / 2) := by
          have : m - m / 2 < 2 ^ (m - m / 2) := Nat.lt_two_pow_self
          exact_mod_cast (by omega : m ≤ 2 * 2 ^ (m - m / 2))
        have hpow_m : ((2 : ℝ)⁻¹) ^ m = ((2 : ℝ)⁻¹) ^ (m - m / 2) * ((2 : ℝ)⁻¹) ^ (m / 2) := by
          conv_lhs => rw [← Nat.sub_add_cancel (Nat.div_le_self m 2), pow_add]
        calc
          (m : ℝ) * ((2 : ℝ)⁻¹) ^ m ≤ (2 * (2 : ℝ) ^ (m - m / 2)) * ((2 : ℝ)⁻¹) ^ m :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
          _ = 2 * (((2 : ℝ) ^ (m - m / 2) * ((2 : ℝ)⁻¹) ^ (m -
            m / 2)) * ((2 : ℝ)⁻¹) ^ (m / 2)) := by
              rw [hpow_m]; ring
          _ = 2 * ((2 : ℝ)⁻¹) ^ (m / 2) := by
              rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
      have hhalf : Tendsto (fun m : ℕ ↦ 2 * ((2 : ℝ)⁻¹) ^ (m / 2)) atTop (nhds 0) := by
        have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r :=
          (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
        have hdiv : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun m hm ↦ by omega⟩
        simpa only [mul_zero, Function.comp_apply] using (hpow.comp hdiv).const_mul 2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf
        (Eventually.of_forall fun m ↦ (hsub m).1) (Eventually.of_forall fun m ↦ (hsub m).2)
    have hlim_rhs : Tendsto
        (fun k : ℕ ↦ (2 : ℝ) ^ N * (((k + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (k + 1))) atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (hlim_seq.comp (tendsto_add_atTop_nat 1)).const_mul ((2 : ℝ) ^ N)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ zero_le) hnorm_le
    rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal hlim_rhs

end ConvexCyclicity

/-! ### 3. Empty Dual Point Spectrum $\sigma_p(T^*) = \emptyset$ -/

section EmptyDualPointSpectrum

private theorem instMeasurableSingletonClassMultiplicativeInt :
    MeasurableSingletonClass (Multiplicative ℤ) where
  measurableSet_singleton _ := trivial

attribute [local instance] instMeasurableSingletonClassMultiplicativeInt

private noncomputable def example2Basis (p : ℝ≥0∞) (m : ℤ) :
    Lp ℂ p (Measure.count : Measure (Multiplicative ℤ)) :=
  indicatorConstLp p (measurableSet_singleton (Multiplicative.ofAdd m)) (by simp) (1 : ℂ)

private lemma norm_example2Basis (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (m : ℤ) :
    ‖example2Basis p m‖ = 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [example2Basis, norm_indicatorConstLp hp0 hp]
  simp

private lemma weightedTranslation_example2Basis_succ (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℤ) :
    weightedTranslation (Measure.count : Measure (Multiplicative ℤ)) p
        (Multiplicative.ofAdd (-1 : ℤ)) example2Weight (example2Basis p (m + 1)) =
      (example2BaseWeight (Multiplicative.ofAdd (m + 1)) : ℂ) • example2Basis p m := by
  refine MeasureTheory.Lp.ext ?_
  have h1 := weightedTranslation_ae_eq (Measure.count : Measure (Multiplicative ℤ)) p
    (Multiplicative.ofAdd (-1 : ℤ)) example2Weight (example2Basis p (m + 1))
  have h2 := Lp.coeFn_smul ((example2BaseWeight (Multiplicative.ofAdd (m + 1)) : ℂ))
    (example2Basis p m)
  have h3 := indicatorConstLp_coeFn (p := p)
    (μ := (Measure.count : Measure (Multiplicative ℤ)))
    (s := {Multiplicative.ofAdd (m + 1)})
    (hs := measurableSet_singleton (Multiplicative.ofAdd (m + 1)))
    (hμs := by simp) (c := (1 : ℂ))
  have h4 := indicatorConstLp_coeFn (p := p)
    (μ := (Measure.count : Measure (Multiplicative ℤ)))
    (s := {Multiplicative.ofAdd m})
    (hs := measurableSet_singleton (Multiplicative.ofAdd m))
    (hμs := by simp) (c := (1 : ℂ))
  rw [Filter.EventuallyEq, Measure.ae_count_iff] at h1 h2 h3 h4 ⊢
  intro x
  rw [h1 x, h2 x, Pi.smul_apply, smul_eq_mul, diracConv_apply]
  change (example2Weight x : ℂ) * (example2Basis p (m + 1) : Multiplicative ℤ → ℂ)
      (x * (Multiplicative.ofAdd (-1 : ℤ))⁻¹) =
    (example2BaseWeight (Multiplicative.ofAdd (m + 1)) : ℂ) *
      (example2Basis p m : Multiplicative ℤ → ℂ) x
  rw [example2Basis, h3 _, example2Basis, h4 x]
  by_cases hx : x = Multiplicative.ofAdd m
  · rw [hx]
    have hshift : Multiplicative.ofAdd m * (Multiplicative.ofAdd (-1 : ℤ))⁻¹ =
        Multiplicative.ofAdd (m + 1) := by
      rw [← ofAdd_neg, ← ofAdd_add, neg_neg]
    rw [hshift]
    simp [example2Weight_apply, example2WeightFun_apply]
  · have hshift : x * (Multiplicative.ofAdd (-1 : ℤ))⁻¹ ≠ Multiplicative.ofAdd (m + 1) := by
      intro heq
      apply hx
      have hadd := congrArg Multiplicative.toAdd heq
      rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd] at hadd
      exact Multiplicative.toAdd.injective (by simp; omega)
    simp [hx]

private lemma coeFn_finset_sum_ae_count {ι : Type*} {p : ℝ≥0∞} (s : Finset ι)
    (f : ι → Lp ℂ p (Measure.count : Measure (Multiplicative ℤ))) (y : Multiplicative ℤ) :
    ((∑ i ∈ s, f i : Lp ℂ p Measure.count) : Multiplicative ℤ → ℂ) y =
      ∑ i ∈ s, (f i : Multiplicative ℤ → ℂ) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := Lp.coeFn_zero ℂ p (Measure.count : Measure (Multiplicative ℤ))
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at h0; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd := Lp.coeFn_add (f a) (∑ i ∈ s, f i)
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at hadd
    rw [hadd y, Pi.add_apply, ih]

private lemma span_example2Basis_topologicalClosure_eq_top
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (Submodule.span ℂ (Set.range (example2Basis p))).topologicalClosure = ⊤ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let S := (Submodule.span ℂ (Set.range (example2Basis p))).topologicalClosure
  have hsimple : ∀ g : Lp.simpleFunc ℂ p (Measure.count : Measure (Multiplicative ℤ)),
      (g : Lp ℂ p (Measure.count : Measure (Multiplicative ℤ))) ∈ S := by
    intro g
    refine Lp.simpleFunc.induction hp0 hp
      (P := fun u : Lp.simpleFunc ℂ p (Measure.count : Measure (Multiplicative ℤ)) ↦
        (u : Lp ℂ p (Measure.count : Measure (Multiplicative ℤ))) ∈ S) ?_ ?_ g
    · intro c s hs hμs
      have hsfin : s.Finite := Measure.count_apply_lt_top.mp hμs
      have heq : indicatorConstLp p hs hμs.ne c =
          ∑ x ∈ hsfin.toFinset, c • example2Basis p (Multiplicative.toAdd x) := by
        refine MeasureTheory.Lp.ext ?_
        have hind := indicatorConstLp_coeFn (p := p)
          (μ := (Measure.count : Measure (Multiplicative ℤ)))
          (hs := hs) (hμs := hμs.ne) (c := c)
        rw [Filter.EventuallyEq, Measure.ae_count_iff] at hind ⊢
        intro y
        rw [hind y, coeFn_finset_sum_ae_count]
        have hterm : ∀ x ∈ hsfin.toFinset,
            ((c • example2Basis p (Multiplicative.toAdd x) : Lp ℂ p Measure.count) :
              Multiplicative ℤ → ℂ) y = if y = x then c else 0 := by
          intro x _
          have hsm := Lp.coeFn_smul c (example2Basis p (Multiplicative.toAdd x))
          have hb := indicatorConstLp_coeFn (p := p)
            (μ := (Measure.count : Measure (Multiplicative ℤ)))
            (s := {Multiplicative.ofAdd (Multiplicative.toAdd x)})
            (hs := measurableSet_singleton (Multiplicative.ofAdd (Multiplicative.toAdd x)))
            (hμs := by simp) (c := (1 : ℂ))
          rw [Filter.EventuallyEq, Measure.ae_count_iff] at hsm hb
          rw [hsm y, Pi.smul_apply, smul_eq_mul]
          change c * (example2Basis p (Multiplicative.toAdd x) : Multiplicative ℤ → ℂ) y = _
          rw [example2Basis, hb y, ofAdd_toAdd]
          by_cases hyx : y = x <;> simp [hyx]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
        by_cases hys : y ∈ s <;> simp [hys, hsfin.mem_toFinset]
      rw [Lp.simpleFunc.coe_indicatorConst, heq]
      exact S.sum_mem fun x _ ↦ S.smul_mem c
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨Multiplicative.toAdd x, rfl⟩))
    · intro f₁ f₂ hf₁ hf₂ _ h1 h2; rw [AddSubgroup.coe_add]; exact S.add_mem h1 h2
  have hS_closed : IsClosed (S : Set (Lp ℂ p (Measure.count : Measure (Multiplicative ℤ)))) := by
    rw [Submodule.topologicalClosure_coe]; exact isClosed_closure
  have hsub : (Set.univ : Set (Lp ℂ p (Measure.count : Measure (Multiplicative ℤ)))) ⊆
      (S : Set (Lp ℂ p (Measure.count : Measure (Multiplicative ℤ)))) := by
    rw [← (Lp.simpleFunc.dense (E := ℂ)
      (μ := (Measure.count : Measure (Multiplicative ℤ))) hp).closure_eq]
    exact hS_closed.closure_subset_iff.mpr fun y hy ↦ hsimple ⟨y, hy⟩
  rw [eq_top_iff]; exact fun f _ ↦ hsub (Set.mem_univ f)

/-- **Example 2 (empty dual point spectrum)**: for every $1 \le p < \infty$ and every
$\mu \in \mathbb{C}$, the operator $\mu I - T_{-1, w * \delta_{-1}}^*$ on the continuous dual of
$L^p(\mathbb{Z}, \vartheta)$ is injective, so $\sigma_p(T_{-1, w * \delta_{-1}}^*) = \emptyset$. -/
theorem example2_empty_dual_pointSpectrum
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (μ : ℂ) :
    Function.Injective
      (μ • ContinuousLinearMap.id ℂ
          (StrongDual ℂ (Lp ℂ p (Measure.count : Measure (Multiplicative ℤ)))) -
        (ContinuousLinearMap.precomp ℂ
          (weightedTranslation (Measure.count : Measure (Multiplicative ℤ)) p
            (Multiplicative.ofAdd (-1 : ℤ)) example2Weight) :
          StrongDual ℂ (Lp ℂ p (Measure.count : Measure (Multiplicative ℤ))) →L[ℂ]
            StrongDual ℂ (Lp ℂ p (Measure.count : Measure (Multiplicative ℤ))))) := by
  let T := weightedTranslation (Measure.count : Measure (Multiplicative ℤ)) p
    (Multiplicative.ofAdd (-1 : ℤ)) example2Weight
  rw [injective_iff_map_eq_zero]
  intro Λ hΛ
  have heig : ∀ f : Lp ℂ p (Measure.count : Measure (Multiplicative ℤ)), Λ (T f) = μ * Λ f := by
    intro f
    have h0 := DFunLike.congr_fun hΛ f
    simp only [sub_apply, FunLike.coe_smul, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.precomp_apply, Pi.smul_apply, smul_eq_mul, zero_apply,
      sub_eq_zero] at h0
    exact h0.symm
  let φ : ℤ → ℂ := fun m ↦ Λ (example2Basis p m)
  have hφ_bdd : ∀ m : ℤ, ‖φ m‖ ≤ ‖Λ‖ := by
    intro m
    calc
      ‖φ m‖ ≤ ‖Λ‖ * ‖example2Basis p m‖ := Λ.le_opNorm _
      _ = ‖Λ‖ := by rw [norm_example2Basis p hp m, mul_one]
  have hrec : ∀ m : ℤ,
      (example2BaseWeight (Multiplicative.ofAdd (m + 1)) : ℂ) * φ m = μ * φ (m + 1) := by
    intro m
    have h1 := congrArg Λ (weightedTranslation_example2Basis_succ p m)
    rw [heig, map_smul, smul_eq_mul] at h1
    exact h1.symm
  have hneg : ∀ n : ℕ, φ (-(n : ℤ)) = μ ^ n * φ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hrec (-((n + 1 : ℕ) : ℤ))
      have hidx : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      rw [hidx, example2BaseWeight_ofAdd_of_le_zero (by omega), Complex.ofReal_one,
        one_mul] at hstep
      rw [hstep, ih, pow_succ', mul_assoc]
  have hpos : ∀ m : ℕ, (2 : ℂ) ^ m * φ 0 = μ ^ m * φ (m : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := hrec (m : ℤ)
      have hidx : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hidx, example2BaseWeight_ofAdd_of_one_le (by omega), Complex.ofReal_ofNat] at hstep
      calc
        (2 : ℂ) ^ (m + 1) * φ 0 = (2 : ℂ) * ((2 : ℂ) ^ m * φ 0) := by rw [pow_succ']; ring
        _ = μ ^ m * ((2 : ℂ) * φ (m : ℤ)) := by rw [ih]; ring
        _ = μ ^ (m + 1) * φ ((m + 1 : ℕ) : ℤ) := by rw [hstep, pow_succ']; ring
  have hφ0 : φ 0 = 0 := by
    by_cases hμ0 : μ = 0
    · have h1 := hpos 1
      rw [hμ0] at h1
      simp only [pow_one, zero_mul, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h1
      exact h1
    · by_contra hne0
      have hφ0_pos : 0 < ‖φ 0‖ := norm_pos_iff.mpr hne0
      have hμ_le_one : ‖μ‖ ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp
          ((tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const hφ0_pos) (‖Λ‖ + 1)
        have hle : ‖μ‖ ^ N * ‖φ 0‖ ≤ ‖Λ‖ := by
          have := hφ_bdd (-(N : ℤ)); rwa [hneg N, norm_mul, norm_pow] at this
        linarith [hN N le_rfl]
      have h2_bdd : ∀ m : ℕ, (2 : ℝ) ^ m * ‖φ 0‖ ≤ ‖Λ‖ := fun m ↦ by
        have heq := congrArg norm (hpos m)
        simp only [norm_mul, norm_pow, Complex.norm_ofNat] at heq
        calc
          (2 : ℝ) ^ m * ‖φ 0‖ = ‖μ‖ ^ m * ‖φ (m : ℤ)‖ := heq
          _ ≤ 1 ^ m * ‖Λ‖ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hμ_le_one m)
                (hφ_bdd (m : ℤ)) (norm_nonneg _) (by positivity)
          _ = ‖Λ‖ := by simp
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num)).atTop_mul_const hφ0_pos)
        (‖Λ‖ + 1)
      linarith [hM M le_rfl, h2_bdd M]
  have hφ_all : ∀ m : ℤ, φ m = 0 := fun m ↦ by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · by_cases hμ0 : μ = 0
      · have hstep := hrec (n : ℤ)
        rw [hμ0, zero_mul, example2BaseWeight_ofAdd_of_one_le (by omega), Complex.ofReal_ofNat,
          mul_eq_zero] at hstep
        exact hstep.resolve_left (by norm_num)
      · have hm := hpos n
        rw [hφ0, mul_zero, eq_comm, mul_eq_zero] at hm
        exact hm.resolve_left (pow_ne_zero n hμ0)
    · rw [hneg n, hφ0, mul_zero]
  have hspan : Submodule.span ℂ (Set.range (example2Basis p)) ≤
      LinearMap.ker (Λ : Lp ℂ p (Measure.count : Measure (Multiplicative ℤ)) →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩; exact hφ_all m
  have hker := Submodule.topologicalClosure_minimal _ hspan Λ.isClosed_ker
  rw [span_example2Basis_topologicalClosure_eq_top p hp, top_le_iff] at hker
  ext f
  change f ∈ LinearMap.ker (Λ : Lp ℂ p (Measure.count : Measure (Multiplicative ℤ)) →ₗ[ℂ] ℂ)
  rw [hker]; trivial

end EmptyDualPointSpectrum

/-! ### 4. Interval $K_{N_0}$, Small-Set Collapse, and Cocycle Asymptotics -/

section IntervalAndCocycleAsymptotics

/-- The finite interval $K_{N_0} = \{m + 1, m + 2, \dots, m + N_0\} \subseteq \mathbb{Z}$
embedded into `Multiplicative ℤ`. -/
@[expose, nolint defsWithUnderscore]
def example2Interval (m : ℤ) (N₀ : ℕ) : Set (Multiplicative ℤ) :=
  Multiplicative.ofAdd '' Set.Icc (m + 1) (m + (N₀ : ℤ))

/-- Definitional equality for `example2Interval`. -/
lemma example2Interval_def (m : ℤ) (N₀ : ℕ) :
    example2Interval m N₀ = Multiplicative.ofAdd '' Set.Icc (m + 1) (m + (N₀ : ℤ)) :=
  rfl

/-- Membership characterization for `example2Interval`. -/
@[simp, grind =]
lemma mem_example2Interval_iff {m : ℤ} {N₀ : ℕ} {x : Multiplicative ℤ} :
    x ∈ example2Interval m N₀ ↔
      m + 1 ≤ Multiplicative.toAdd x ∧ Multiplicative.toAdd x ≤ m + (N₀ : ℤ) := by
  rw [example2Interval_def, Set.mem_image]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    rw [toAdd_ofAdd]
    exact ⟨hz1, hz2⟩
  · rintro ⟨hx1, hx2⟩
    exact ⟨Multiplicative.toAdd x, ⟨hx1, hx2⟩, ofAdd_toAdd x⟩

/-- The counting measure of $K_{N_0} = \{m + 1, \dots, m + N_0\}$ equals $N_0$. -/
theorem example2Interval_measure (m : ℤ) (N₀ : ℕ) :
    Measure.count (example2Interval m N₀) = (N₀ : ℝ≥0∞) := by
  rw [example2Interval_def, Measure.count_injective_image Multiplicative.ofAdd.injective]
  have hset : Set.Icc (m + 1) (m + (N₀ : ℤ)) =
      ((Finset.Icc (m + 1) (m + (N₀ : ℤ)) : Finset ℤ) : Set ℤ) := by
    ext z
    simp
  rw [hset, Measure.count_apply_finset, Int.card_Icc]
  congr 1
  omega

/-- The counting measure of $K_{N_0}$ is finite. -/
lemma example2Interval_measure_ne_top (m : ℤ) (N₀ : ℕ) :
    Measure.count (example2Interval m N₀) ≠ ∞ := by
  rw [example2Interval_measure]
  exact ENNReal.natCast_ne_top N₀

/-- For $N_0 \ge 1$ and $g = -1 \in \mathbb{Z}$, the interval $K_{N_0}$ is disjoint from both
$K_{N_0} g^{N_0}$ and $K_{N_0} g^{-N_0}$. -/
theorem example2Interval_disjoint_pow (m : ℤ) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    Disjoint (example2Interval m N₀)
      ((fun x ↦ x * (Multiplicative.ofAdd (-1 : ℤ)) ^ N₀) '' example2Interval m N₀) ∧
    Disjoint (example2Interval m N₀)
      ((fun x ↦ x * ((Multiplicative.ofAdd (-1 : ℤ)) ^ N₀)⁻¹) '' example2Interval m N₀) := by
  have hN₀_pos : (1 : ℤ) ≤ N₀ := by exact_mod_cast hN₀
  constructor
  · rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    rw [mem_example2Interval_iff] at hx hy
    rw [toAdd_mul, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul, mul_neg_one] at hx
    omega
  · rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    rw [mem_example2Interval_iff] at hx hy
    rw [toAdd_mul, toAdd_inv, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul, mul_neg_one, neg_neg] at hx
    omega

/-- On a discrete measurable space equipped with counting measure, any subset $S$ satisfying
$\vartheta(S) < \theta^r$ for $0 < \theta < 1$ and $r \ge 1$ must be empty with measure zero. -/
theorem example2_count_eq_zero_of_lt_rpow {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Set α} {θ r : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr : 1 ≤ r)
    (hS : Measure.count S < ENNReal.ofReal (θ ^ r)) :
    S = ∅ ∧ Measure.count S = 0 := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hlt1 : ENNReal.ofReal (θ ^ r) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_nonneg hθ0.le r) |>.mpr
      (Real.rpow_lt_one hθ0.le hθ1 hrpos)
  have hS_lt1 : Measure.count S < 1 := hS.trans hlt1
  have hemp : S = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have h1 : (1 : ℝ≥0∞) ≤ Measure.count S := by
      simpa using measure_mono (μ := Measure.count) (Set.singleton_subset_iff.mpr hx)
    exact not_lt_of_ge h1 hS_lt1
  exact ⟨hemp, by simp [hemp]⟩

private lemma example2_forwardProduct_monotone (x : Multiplicative ℤ) :
    Monotone (fun k : ℕ ↦ forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight k x) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [forwardProduct_succ]
  have hfpos : 0 ≤ forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight k x :=
    (forwardProduct_pos _ (fun y ↦ example2Weight.pos y) _ _).le
  have hge1 : 1 ≤ diracConv (example2Weight : Multiplicative ℤ → ℝ)
      ((Multiplicative.ofAdd (-1 : ℤ)) ^ k) x := by
    rw [diracConv_apply, example2Weight_apply, example2WeightFun_apply]
    exact one_le_example2BaseWeight _
  nlinarith

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ)
    (hu : ∀ j ∈ s, Tendsto (u j) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ s, u j n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Tendsto (fun n : ℕ ↦ u a n + ∑ j ∈ s, u j n) atTop (nhds (0 + 0)) :=
      (hu a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert ha] using h1

/-- For every $x \in \mathbb{Z}$, the forward cocycle product
$\prod_{i=1}^k w(x + i)$ diverges to $+\infty$ as $k \to \infty$, and so does any sequence of
convex combinations $\sum_{j=0}^n a_{n, j} \prod_{i=1}^{N_0 + j} w(x + i)$ whose individual
degree weights $a_{n, j}$ vanish as $n \to \infty$. -/
theorem example2_forwardProduct_tendsto_atTop (x : Multiplicative ℤ) :
    Tendsto
      (fun k : ℕ ↦ forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight k x)
      atTop atTop ∧
    ∀ (N₀ : ℕ) (a : ℕ → ℕ → ℝ),
      (∀ n j : ℕ, 0 ≤ a n j) →
      (∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), a n j = 1) →
      (∀ j : ℕ, Tendsto (fun n : ℕ ↦ a n j) atTop (nhds 0)) →
      Tendsto
        (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
          a n j * forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight (N₀ + j) x)
        atTop atTop := by
  let f : ℕ → ℝ := fun k ↦ forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight k x
  have hf_top : Tendsto f atTop atTop := by
    let N : ℕ := (max (-Multiplicative.toAdd x) 0).toNat
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k - N)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + N, fun k hk ↦ by omega⟩)
    refine tendsto_atTop_mono' atTop ?_ hpow
    exact (eventually_ge_atTop N).mono fun k hk ↦ example2_forwardProduct_ge_of_ge hk (by omega)
  refine ⟨hf_top, fun N₀ a ha_nonneg ha_sum ha_zero ↦ ?_⟩
  rw [tendsto_atTop_atTop] at hf_top ⊢
  intro M
  obtain ⟨K, hK0⟩ := hf_top (2 * max M 0 + 1)
  have hsum_zero : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range K, a n j) atTop (nhds 0) :=
    tendsto_finset_sum_zero (Finset.range K) (fun j n ↦ a n j) fun j _ ↦ ha_zero j
  obtain ⟨K1, hK1⟩ := eventually_atTop.mp
    (hsum_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨max K K1, fun n hn ↦ ?_⟩
  have hnK : K ≤ n := (le_max_left K K1).trans hn
  have hsmall : ∑ j ∈ Finset.range K, a n j ≤ 1 / 2 := hK1 n ((le_max_right K K1).trans hn)
  have hsplit : ∑ j ∈ Finset.range (n + 1), a n j * f (N₀ + j) =
      ∑ j ∈ Finset.range K, a n j * f (N₀ + j) +
        ∑ j ∈ Finset.Ico K (n + 1), a n j * f (N₀ + j) :=
    (Finset.sum_range_add_sum_Ico (fun j ↦ a n j * f (N₀ + j)) (by omega)).symm
  have hhead_nonneg : 0 ≤ ∑ j ∈ Finset.range K, a n j * f (N₀ + j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha_nonneg n j)
      (forwardProduct_pos _ (fun y ↦ example2Weight.pos y) _ _).le
  have htail_ge : (2 * max M 0 + 1) * ∑ j ∈ Finset.Ico K (n + 1), a n j ≤
      ∑ j ∈ Finset.Ico K (n + 1), a n j * f (N₀ + j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj; rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hK0 (N₀ + j) (by omega)) (ha_nonneg n j)
  have htail_sum : ∑ j ∈ Finset.Ico K (n + 1), a n j = 1 - ∑ j ∈ Finset.range K, a n j := by
    have hsplit1 : ∑ j ∈ Finset.range (n + 1), a n j =
        ∑ j ∈ Finset.range K, a n j + ∑ j ∈ Finset.Ico K (n + 1), a n j :=
      (Finset.sum_range_add_sum_Ico (a n) (by omega)).symm
    linarith [ha_sum n]
  have hhalf : (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.Ico K (n + 1), a n j := by linarith
  have hM_le : M ≤ (2 * max M 0 + 1) * ∑ j ∈ Finset.Ico K (n + 1), a n j := by
    have h1 : (2 * max M 0 + 1) * (1 / 2 : ℝ) ≤
        (2 * max M 0 + 1) * ∑ j ∈ Finset.Ico K (n + 1), a n j :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)
    have h2 : M ≤ (2 * max M 0 + 1) * (1 / 2 : ℝ) := by
      have := le_max_left M 0; have := le_max_right M 0; linarith
    exact h2.trans h1
  linarith

private lemma norm_apply_le_norm_Lp_count
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℂ p (Measure.count : Measure (Multiplicative ℤ))) (y : Multiplicative ℤ) :
    ‖(f : Multiplicative ℤ → ℂ) y‖ ≤ ‖f‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set c : ℝ≥0∞ := ‖(f : Multiplicative ℤ → ℂ) y‖ₑ
  have hle_set : (1 : ℝ≥0∞) ≤
      (Measure.count : Measure (Multiplicative ℤ))
        {z : Multiplicative ℤ | c ^ p.toReal ≤ ‖(f : Multiplicative ℤ → ℂ) z‖ₑ ^ p.toReal} := by
    have hsub : ({y} : Set (Multiplicative ℤ)) ⊆
        {z : Multiplicative ℤ | c ^ p.toReal ≤ ‖(f : Multiplicative ℤ → ℂ) z‖ₑ ^ p.toReal} := by
      rintro z rfl; exact (le_rfl : c ^ p.toReal ≤ c ^ p.toReal)
    simpa using measure_mono (μ := Measure.count) hsub
  have hpow : c ^ p.toReal ≤ eLpNorm (f : Multiplicative ℤ → ℂ) p Measure.count ^ p.toReal :=
    (mul_one (c ^ p.toReal)).symm.trans_le
      ((mul_le_mul_of_nonneg_left hle_set zero_le).trans
        (mul_meas_ge_le_pow_eLpNorm (Measure.count : Measure (Multiplicative ℤ)) hp0 hp
          (f := (f : Multiplicative ℤ → ℂ)) (c ^ p.toReal)))
  have htoReal :=
    ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hpr.le (Lp.eLpNorm_ne_top f)) hpow
  rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Lp.norm_def] at htoReal
  have hc_real : c.toReal = ‖(f : Multiplicative ℤ → ℂ) y‖ := by simp [c, eNorm_eq_nnNorm]
  rw [hc_real] at htoReal
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hpr).mp htoReal

/-- If $0 < \theta < 1$, $1 \le p < \infty$, $h \in L^p(\mathbb{Z}, \vartheta)$, and
$P_n(X) = \sum_{j=0}^n a_j X^{N_0 + j}$ with $a_j \ge 0$ satisfy
$\Vert h - \chi_{K_{N_0}} \Vert_p \le \theta^2$ and
$\Vert P_n(T)(h) - \chi_{K_{N_0}} \Vert_p \le \theta^2$, then for every $x \in K_{N_0}$,
$\sum_{j=0}^n a_j \prod_{i=1}^{N_0 + j} w(x + i) > \frac{1 - \theta}{\theta}$. -/
theorem example2_forwardProduct_convex_sum_gt_of_approx
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (m : ℤ) (N₀ n : ℕ) (a : ℕ → ℝ)
    (ha_nonneg : ∀ j : ℕ, 0 ≤ a j) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {h χ : Lp ℂ p (Measure.count : Measure (Multiplicative ℤ))}
    (hχ : ∀ y : Multiplicative ℤ,
      (χ : Multiplicative ℤ → ℂ) y = (example2Interval m N₀).indicator (fun _ ↦ (1 : ℂ)) y)
    (hh : ‖h - χ‖ ≤ θ ^ 2)
    (hPh : ‖Dynamics.evalRealPoly
        (∑ j ∈ Finset.range (n + 1), Polynomial.monomial (N₀ + j) (a j))
        (weightedTranslation (Measure.count : Measure (Multiplicative ℤ)) p
          (Multiplicative.ofAdd (-1 : ℤ)) example2Weight) h - χ‖ ≤ θ ^ 2)
    {x : Multiplicative ℤ} (hx : x ∈ example2Interval m N₀) :
    (1 - θ) / θ <
      ∑ j ∈ Finset.range (n + 1),
        a j * forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight (N₀ + j) x := by
  let g := Multiplicative.ofAdd (-1 : ℤ)
  let T := weightedTranslation (Measure.count : Measure (Multiplicative ℤ)) p g example2Weight
  let P := ∑ j ∈ Finset.range (n + 1), Polynomial.monomial (N₀ + j) (a j)
  have hθ2_lt : θ ^ 2 < θ := by nlinarith
  have hB : ∀ y : Multiplicative ℤ, y ∉ example2Interval m N₀ →
      ‖(h : Multiplicative ℤ → ℂ) y‖ ≤ θ := by
    intro y hy
    have hsub := Lp.coeFn_sub h χ
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at hsub
    have hpt : ‖(h : Multiplicative ℤ → ℂ) y‖ = ‖((h - χ : Lp ℂ p Measure.count) :
        Multiplicative ℤ → ℂ) y‖ := by
      rw [hsub y, Pi.sub_apply, hχ y, Set.indicator_of_notMem hy, sub_zero]
    rw [hpt]; exact (norm_apply_le_norm_Lp_count hp (h - χ) y).trans (hh.trans hθ2_lt.le)
  have hC : ‖((Dynamics.evalRealPoly P T h : Lp ℂ p Measure.count) : Multiplicative ℤ → ℂ) x - 1‖ <
      θ := by
    have hsub := Lp.coeFn_sub (Dynamics.evalRealPoly P T h) χ
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at hsub
    have hpt : ((Dynamics.evalRealPoly P T h : Lp ℂ p Measure.count) : Multiplicative ℤ → ℂ) x - 1 =
        ((Dynamics.evalRealPoly P T h - χ : Lp ℂ p Measure.count) : Multiplicative ℤ → ℂ) x := by
      rw [hsub x, Pi.sub_apply, hχ x, Set.indicator_of_mem hx]
    rw [hpt]
    exact (norm_apply_le_norm_Lp_count hp (Dynamics.evalRealPoly P T h - χ) x).trans_lt
      (hPh.trans_lt hθ2_lt)
  have hP_eval :
      ((Dynamics.evalRealPoly P T h : Lp ℂ p Measure.count) : Multiplicative ℤ → ℂ) x =
        ∑ j ∈ Finset.range (n + 1),
          ((a j : ℝ) : ℂ) * (forwardProduct g example2Weight (N₀ + j) x : ℂ) *
            (h : Multiplicative ℤ → ℂ) (x * (g ^ (N₀ + j))⁻¹) := by
    have hpoly : Dynamics.evalRealPoly P T h =
        ∑ j ∈ Finset.range (n + 1), ((a j : ℝ) : ℂ) • ((T ^ (N₀ + j)) h) := by
      dsimp [P]
      induction Finset.range (n + 1) using Finset.induction_on with
      | empty => simp [Dynamics.evalRealPoly_zero]
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, Dynamics.evalRealPoly_add,
          add_apply, ih, ← Polynomial.C_mul_X_pow_eq_monomial,
          Dynamics.evalRealPoly_mul, mul_apply_eq_comp,
          Dynamics.evalRealPoly_X_pow, Dynamics.evalRealPoly_C_apply]
        rfl
    rw [hpoly, coeFn_finset_sum_ae_count]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsm := Lp.coeFn_smul ((a j : ℝ) : ℂ) ((T ^ (N₀ + j)) h)
    have hpow := weightedTranslation_pow_ae_eq (Measure.count : Measure (Multiplicative ℤ)) p
      g example2Weight (N₀ + j) h
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at hsm hpow
    rw [hsm x, Pi.smul_apply, smul_eq_mul, hpow x, diracConv_apply, mul_assoc]
  have hnorm_sum :
      ‖((Dynamics.evalRealPoly P T h : Lp ℂ p Measure.count) : Multiplicative ℤ → ℂ) x‖ ≤
        θ * ∑ j ∈ Finset.range (n + 1),
          a j * forwardProduct g example2Weight (N₀ + j) x := by
    rw [hP_eval, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hx_out : x * (g ^ (N₀ + j))⁻¹ ∉ example2Interval m N₀ := by
      rw [mem_example2Interval_iff] at hx ⊢
      rw [toAdd_mul, toAdd_inv, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul]
      simp only [mul_neg_one, neg_neg]; omega
    have hf_nonneg := (forwardProduct_pos g (fun y ↦ example2Weight.pos y) (N₀ + j) x).le
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (ha_nonneg j), Real.norm_of_nonneg hf_nonneg]
    calc
      a j * forwardProduct g example2Weight (N₀ + j) x *
          ‖(h : Multiplicative ℤ → ℂ) (x * (g ^ (N₀ + j))⁻¹)‖
        ≤ a j * forwardProduct g example2Weight (N₀ + j) x * θ :=
          mul_le_mul_of_nonneg_left (hB _ hx_out) (mul_nonneg (ha_nonneg j) hf_nonneg)
      _ = θ * (a j * forwardProduct g example2Weight (N₀ + j) x) := by ring
  have h1_le : 1 ≤
      ‖((Dynamics.evalRealPoly P T h : Lp ℂ p Measure.count) : Multiplicative ℤ → ℂ) x‖ +
        ‖((Dynamics.evalRealPoly P T h : Lp ℂ p Measure.count) : Multiplicative ℤ → ℂ) x - 1‖ := by
    simpa [sub_sub_cancel] using norm_sub_le
      (((Dynamics.evalRealPoly P T h : Lp ℂ p Measure.count) : Multiplicative ℤ → ℂ) x)
      (((Dynamics.evalRealPoly P T h : Lp ℂ p Measure.count) : Multiplicative ℤ → ℂ) x - 1)
  rw [div_lt_iff₀ hθ0]; linarith

/-- For $K_{N_0} \subseteq (-\infty, -N_0]$ (so $m + N_0 \le -N_0$), every $x \in K_{N_0}$, and
any convex coefficients $a_0 + \cdots + a_n = 1$, the negatively shifted cocycle sum equals
$1$ identically (and hence converges to $1$ as $n \to \infty$). -/
theorem example2_shifted_backwardProduct_convex_sum_eq_one (m : ℤ) (N₀ n : ℕ) (a : ℕ → ℝ)
    (ha : ∑ j ∈ Finset.range (n + 1), a j = 1) (hm : m + (N₀ : ℤ) ≤ -(N₀ : ℤ))
    {x : Multiplicative ℤ} (hx : x ∈ example2Interval m N₀) :
    ∑ j ∈ Finset.range (n + 1),
      a j * ∏ i ∈ Finset.Icc 1 (N₀ + j),
        example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ))) =
      1 := by
  rw [mem_example2Interval_iff] at hx
  have hterm : ∀ j ∈ Finset.range (n + 1),
      a j * ∏ i ∈ Finset.Icc 1 (N₀ + j),
        example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ))) =
      a j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hprod : ∏ i ∈ Finset.Icc 1 (N₀ + j),
        example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ))) =
        1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      exact example2BaseWeight_ofAdd_of_le_zero (by omega)
    rw [hprod, mul_one]
  rw [Finset.sum_congr rfl hterm, ha]

private lemma example2_shifted_backwardProduct_one_le (x : Multiplicative ℤ) (N₀ j n : ℕ) :
    (1 : ℝ) ≤ ∏ i ∈ Finset.Icc 1 (N₀ + j),
      example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ))) := by
  induction Finset.Icc 1 (N₀ + j) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := one_le_example2BaseWeight
      (Multiplicative.ofAdd (Multiplicative.toAdd x + (a : ℤ) - (n : ℤ)))
    nlinarith

private lemma example2_shifted_backwardProduct_le_pow (x : Multiplicative ℤ) (N₀ : ℕ)
    {j n : ℕ} (hjn : j ≤ n) :
    ∏ i ∈ Finset.Icc 1 (N₀ + j),
        example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ))) ≤
      (2 : ℝ) ^ (max (Multiplicative.toAdd x + (N₀ : ℤ)) 0).toNat := by
  let B : ℕ := (max (Multiplicative.toAdd x + (N₀ : ℤ)) 0).toNat
  have hprod_le :
      ∏ i ∈ Finset.Icc 1 (N₀ + j),
          example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ))) ≤
        ∏ i ∈ Finset.Icc 1 (N₀ + j),
          (if (1 : ℤ) ≤ Multiplicative.toAdd x + (i : ℤ) - (n : ℤ) then (2 : ℝ) else 1) := by
    suffices hgen : ∀ s : Finset ℕ,
        (0 : ℝ) ≤ ∏ i ∈ s, example2BaseWeight
          (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ))) ∧
        ∏ i ∈ s, example2BaseWeight
          (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ))) ≤
          ∏ i ∈ s, (if (1 : ℤ) ≤ Multiplicative.toAdd x + (i : ℤ) - (n : ℤ) then (2 : ℝ) else 1)
      from (hgen _).2
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_pos : (0 : ℝ) ≤ example2BaseWeight
          (Multiplicative.ofAdd (Multiplicative.toAdd x + (a : ℤ) - (n : ℤ))) :=
        (example2BaseWeight_pos _).le
      have ha_le : example2BaseWeight
          (Multiplicative.ofAdd (Multiplicative.toAdd x + (a : ℤ) - (n : ℤ))) ≤
          if (1 : ℤ) ≤ Multiplicative.toAdd x + (a : ℤ) - (n : ℤ) then (2 : ℝ) else 1 := by
        split_ifs with hi
        · exact example2BaseWeight_le_two _
        · exact (example2BaseWeight_ofAdd_of_le_zero (by omega)).le
      exact ⟨by nlinarith [ih.1], by nlinarith [ih.1, ih.2]⟩
  refine hprod_le.trans ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  refine pow_le_pow_right₀ (by norm_num) ?_
  let S := (Finset.Icc 1 (N₀ + j)).filter
    fun i : ℕ ↦ (1 : ℤ) ≤ Multiplicative.toAdd x + (i : ℤ) - (n : ℤ)
  have hcard : S.card ≤ (Finset.range B).card := by
    refine Finset.card_le_card_of_injOn
      (fun i ↦ (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ) - 1).toNat) ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂
      dsimp only at heq
      omega
  rw [Finset.card_range] at hcard
  exact hcard

private lemma example2_shifted_backwardProduct_eq_one_of_le (x : Multiplicative ℤ) (N₀ j : ℕ)
    {n : ℕ} (hn : (max (Multiplicative.toAdd x + (N₀ : ℤ) + (j : ℤ)) 0).toNat ≤ n) :
    ∏ i ∈ Finset.Icc 1 (N₀ + j),
      example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ))) =
      1 := by
  refine Finset.prod_eq_one fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  exact example2BaseWeight_ofAdd_of_le_zero (by omega)

/-- For every $x \in \mathbb{Z}$, $N_0 \in \mathbb{N}$, and nonnegative sequence $(a_j)_{j \ge 0}$
with $\sum_{j=0}^\infty a_j = 1$, the negatively shifted cocycle sum
$\sum_{j=0}^n a_j \prod_{i=1}^{N_0+j} w(x + i - n)$ converges to $1$ as $n \to \infty$. -/
theorem example2_shifted_backwardProduct_convex_sum_tendsto_one
    (x : Multiplicative ℤ) (N₀ : ℕ) (a : ℕ → ℝ)
    (ha_nonneg : ∀ j : ℕ, 0 ≤ a j) (ha_sum : HasSum a 1) :
    Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
        a j * ∏ i ∈ Finset.Icc 1 (N₀ + j),
          example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ))))
      atTop (nhds 1) := by
  let wprod : ℕ → ℕ → ℝ := fun n j ↦ ∏ i ∈ Finset.Icc 1 (N₀ + j),
    example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ)))
  let B : ℕ := (max (Multiplicative.toAdd x + (N₀ : ℤ)) 0).toNat
  have hsum_t : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, a j) atTop (nhds 1) :=
    (hasSum_iff_tendsto_nat_of_nonneg ha_nonneg 1).mp ha_sum
  have hdiff_t :
      Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), a j * (wprod n j - 1)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / ((2 : ℝ) ^ B + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hsum_t (δ / 2) (half_pos hδ)
    let N_stab : ℕ := (Finset.range J).sup
      fun j ↦ (max (Multiplicative.toAdd x + (N₀ : ℤ) + (j : ℤ)) 0).toNat
    refine ⟨max J N_stab, fun n hn ↦ ?_⟩
    have hnJ : J ≤ n := (le_max_left J N_stab).trans hn
    have hn_stab : N_stab ≤ n := (le_max_right J N_stab).trans hn
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range (n + 1), a j * (wprod n j - 1) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha_nonneg j)
        (sub_nonneg.mpr (example2_shifted_backwardProduct_one_le x N₀ j n))
    have hsplit : ∑ j ∈ Finset.range (n + 1), a j * (wprod n j - 1) =
        ∑ j ∈ Finset.range J, a j * (wprod n j - 1) +
          ∑ j ∈ Finset.Ico J (n + 1), a j * (wprod n j - 1) :=
      (Finset.sum_range_add_sum_Ico (fun j ↦ a j * (wprod n j - 1)) (by omega)).symm
    have hhead_zero : ∑ j ∈ Finset.range J, a j * (wprod n j - 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : (max (Multiplicative.toAdd x + (N₀ : ℤ) + (j : ℤ)) 0).toNat ≤ n := by
        dsimp [N_stab] at hn_stab
        exact (Finset.le_sup hj).trans hn_stab
      change a j * ((∏ i ∈ Finset.Icc 1 (N₀ + j),
        example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ)))) -
        1) = 0
      rw [example2_shifted_backwardProduct_eq_one_of_le x N₀ j hj_le, sub_self, mul_zero]
    have htail_le : ∑ j ∈ Finset.Ico J (n + 1), a j * (wprod n j - 1) ≤
        (2 : ℝ) ^ B * ∑ j ∈ Finset.Ico J (n + 1), a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hw_le : wprod n j - 1 ≤ (2 : ℝ) ^ B := by
        change (∏ i ∈ Finset.Icc 1 (N₀ + j),
          example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ)))) -
          1 ≤ (2 : ℝ) ^ B
        linarith [example2_shifted_backwardProduct_le_pow x N₀ (by omega : j ≤ n)]
      rw [mul_comm (a j) (wprod n j - 1)]
      exact mul_le_mul_of_nonneg_right hw_le (ha_nonneg j)
    have htail_sum : ∑ j ∈ Finset.Ico J (n + 1), a j < δ := by
      have hsplit_a : ∑ j ∈ Finset.range (n + 1), a j =
          ∑ j ∈ Finset.range J, a j + ∑ j ∈ Finset.Ico J (n + 1), a j :=
        (Finset.sum_range_add_sum_Ico a (by omega)).symm
      have h1 := hJ J le_rfl
      have h2 := hJ (n + 1) (by omega)
      rw [Real.dist_eq, abs_lt] at h1 h2
      linarith
    have hlt_eps : (2 : ℝ) ^ B * ∑ j ∈ Finset.Ico J (n + 1), a j < ε := by
      have h1 : (2 : ℝ) ^ B * ∑ j ∈ Finset.Ico J (n + 1), a j ≤ (2 : ℝ) ^ B * δ :=
        mul_le_mul_of_nonneg_left htail_sum.le (by positivity)
      have h2 : (2 : ℝ) ^ B * δ < ε := by
        dsimp [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) B]
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith
  have heq : (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), a j * wprod n j) =
      fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), a j * (wprod n j - 1)) +
        ∑ j ∈ Finset.range (n + 1), a j := by
    ext n; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  simpa only [zero_add, Function.comp_apply] using
    hdiff_t.add (hsum_t.comp (tendsto_add_atTop_nat 1))

private lemma example2_forwardProduct_eq_prod_Icc (k : ℕ) (x : Multiplicative ℤ) :
    forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight k x =
      ∏ i ∈ Finset.Icc 1 k,
        example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ))) := by
  rw [example2_forwardProduct_eq]
  refine Finset.prod_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun i _ ↦ by congr 2; push_cast; ring)

private lemma norm_Lp_sub_apply_le
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f g : Lp ℂ p (Measure.count : Measure (Multiplicative ℤ))) (y : Multiplicative ℤ) :
    ‖(f : Multiplicative ℤ → ℂ) y - (g : Multiplicative ℤ → ℂ) y‖ ≤ ‖f - g‖ := by
  have hsub := Lp.coeFn_sub f g
  rw [Filter.EventuallyEq, Measure.ae_count_iff] at hsub
  rw [← Pi.sub_apply, ← hsub y]
  exact norm_apply_le_norm_Lp_count hp (f - g) y

private lemma example2_evalRealPoly_apply
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (N₀ n : ℕ) (a : ℕ → ℝ)
    (h : Lp ℂ p (Measure.count : Measure (Multiplicative ℤ))) (y : Multiplicative ℤ) :
    ((Dynamics.evalRealPoly
        (∑ j ∈ Finset.range (n + 1), Polynomial.monomial (N₀ + j) (a j))
        (weightedTranslation (Measure.count : Measure (Multiplicative ℤ)) p
          (Multiplicative.ofAdd (-1 : ℤ)) example2Weight) h :
        Lp ℂ p Measure.count) : Multiplicative ℤ → ℂ) y =
      ∑ j ∈ Finset.range (n + 1),
        ((a j : ℝ) : ℂ) *
          ((∏ i ∈ Finset.Icc 1 (N₀ + j),
            example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd y + (i : ℤ)))) : ℂ) *
          (h : Multiplicative ℤ → ℂ)
            (Multiplicative.ofAdd (Multiplicative.toAdd y + (N₀ : ℤ) + (j : ℤ))) := by
  let g := Multiplicative.ofAdd (-1 : ℤ)
  let T := weightedTranslation (Measure.count : Measure (Multiplicative ℤ)) p g example2Weight
  let P := ∑ j ∈ Finset.range (n + 1), Polynomial.monomial (N₀ + j) (a j)
  have hpoly : Dynamics.evalRealPoly P T h =
      ∑ j ∈ Finset.range (n + 1), ((a j : ℝ) : ℂ) • ((T ^ (N₀ + j)) h) := by
    dsimp [P]
    induction Finset.range (n + 1) using Finset.induction_on with
    | empty => simp [Dynamics.evalRealPoly_zero]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Dynamics.evalRealPoly_add,
        add_apply, ih, ← Polynomial.C_mul_X_pow_eq_monomial,
        Dynamics.evalRealPoly_mul, mul_apply_eq_comp,
        Dynamics.evalRealPoly_X_pow, Dynamics.evalRealPoly_C_apply]
      rfl
  rw [hpoly, coeFn_finset_sum_ae_count]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsm := Lp.coeFn_smul ((a j : ℝ) : ℂ) ((T ^ (N₀ + j)) h)
  have hpow := weightedTranslation_pow_ae_eq (Measure.count : Measure (Multiplicative ℤ)) p
    g example2Weight (N₀ + j) h
  rw [Filter.EventuallyEq, Measure.ae_count_iff] at hsm hpow
  have harg : y * (g ^ (N₀ + j))⁻¹ =
      Multiplicative.ofAdd (Multiplicative.toAdd y + (N₀ : ℤ) + (j : ℤ)) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_inv, ← ofAdd_nsmul, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul]
    push_cast; ring
  rw [hsm y, Pi.smul_apply, smul_eq_mul, hpow y, diracConv_apply, mul_assoc,
    example2_forwardProduct_eq_prod_Icc, harg]
  push_cast; rfl

/-- For every $1 \le p < \infty$, $m \in \mathbb{Z}$, $N_0 \ge 1$, and $0 < \theta < 1$, there
exist $h \in L^p(\mathbb{Z}, \vartheta)$ and a convex polynomial
$P_n(X) = \sum_{j=0}^n a_j X^{N_0 + j}$ with $n \ge N_0$ such that
$\Vert h - \chi_{K_{N_0}} \Vert_p \le \theta^2$,
$\Vert P_n(T)(h) - \chi_{K_{N_0}} \Vert_p \le \theta^2$, all four exceptional sets
$A, B, C, D$ are empty, and
$\sum_{j=0}^n a_j \prod_{i=1}^{N_0+j} w(x + i) > \frac{1 - \theta}{\theta}$ for every
$x \in K_{N_0}$. -/
theorem example2_exists_approx_and_forwardProduct_gt
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (m : ℤ) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (h χ : Lp ℂ p (Measure.count : Measure (Multiplicative ℤ)))
      (n : ℕ) (a : ℕ → ℝ),
      N₀ ≤ n ∧
      ((∀ j : ℕ, 0 ≤ a j) ∧ ∑ j ∈ Finset.range (n + 1), a j = 1) ∧
      (∀ y : Multiplicative ℤ,
        (χ : Multiplicative ℤ → ℂ) y =
          (example2Interval m N₀).indicator (fun _ ↦ (1 : ℂ)) y) ∧
      ‖h - χ‖ ≤ θ ^ 2 ∧
      ‖Dynamics.evalRealPoly
          (∑ j ∈ Finset.range (n + 1), Polynomial.monomial (N₀ + j) (a j))
          (weightedTranslation (Measure.count : Measure (Multiplicative ℤ)) p
            (Multiplicative.ofAdd (-1 : ℤ)) example2Weight) h - χ‖ ≤ θ ^ 2 ∧
      {x ∈ example2Interval m N₀ | θ ≤ ‖(h : Multiplicative ℤ → ℂ) x - 1‖} = ∅ ∧
      {x ∈ (example2Interval m N₀)ᶜ | θ ≤ ‖(h : Multiplicative ℤ → ℂ) x‖} = ∅ ∧
      {x ∈ example2Interval m N₀ |
        θ ≤ ‖∑ j ∈ Finset.range (n + 1),
          ((a j : ℝ) : ℂ) *
            ((∏ i ∈ Finset.Icc 1 (N₀ + j),
              example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ)))) : ℂ) *
            (h : Multiplicative ℤ → ℂ)
              (Multiplicative.ofAdd (Multiplicative.toAdd x + (N₀ : ℤ) + (j : ℤ))) - 1‖} = ∅ ∧
      {x ∈ example2Interval m N₀ |
        θ ≤ ‖∑ j ∈ Finset.range (n + 1),
          ((a j : ℝ) : ℂ) *
            ((∏ i ∈ Finset.Icc 1 (N₀ + j),
              example2BaseWeight
                (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ)))) : ℂ) *
            (h : Multiplicative ℤ → ℂ)
              (Multiplicative.ofAdd (Multiplicative.toAdd x + (N₀ : ℤ) + (j : ℤ) - (n : ℤ)))‖} =
        ∅ ∧
      ∀ x ∈ example2Interval m N₀,
        (1 - θ) / θ <
          ∑ j ∈ Finset.range (n + 1),
            a j * forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight (N₀ + j) x := by
  have _ := hN₀
  let g := Multiplicative.ofAdd (-1 : ℤ)
  let T := weightedTranslation (Measure.count : Measure (Multiplicative ℤ)) p g example2Weight
  have hK_fin : (example2Interval m N₀).Finite :=
    (Set.finite_Icc (m + 1) (m + (N₀ : ℤ))).image Multiplicative.ofAdd
  have hK_meas : MeasurableSet (example2Interval m N₀) := by
    have : MeasurableSingletonClass (Multiplicative ℤ) := ⟨fun _ ↦ trivial⟩
    exact hK_fin.countable.measurableSet
  let χ : Lp ℂ p (Measure.count : Measure (Multiplicative ℤ)) :=
    indicatorConstLp p hK_meas (example2Interval_measure_ne_top m N₀) (1 : ℂ)
  have hχ : ∀ y : Multiplicative ℤ,
      (χ : Multiplicative ℤ → ℂ) y = (example2Interval m N₀).indicator (fun _ ↦ (1 : ℂ)) y := by
    have hind := indicatorConstLp_coeFn (p := p)
      (μ := (Measure.count : Measure (Multiplicative ℤ)))
      (hs := hK_meas) (hμs := example2Interval_measure_ne_top m N₀) (c := (1 : ℂ))
    rw [Filter.EventuallyEq, Measure.ae_count_iff] at hind
    exact hind
  have hdense := dense_convexCyclicVectors_of_empty_dual_pointSpectrum
    (example2_isConvexTransitive_and_isConvexCyclic p hp).2 (example2_empty_dual_pointSpectrum p hp)
  have hθ2_pos : 0 < θ ^ 2 := by positivity
  have hθ2_lt : θ ^ 2 < θ := by nlinarith
  obtain ⟨h, hh_ball, hh_cc⟩ := hdense.inter_open_nonempty (Metric.ball χ (θ ^ 2))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hθ2_pos)
  have hh_le : ‖h - χ‖ ≤ θ ^ 2 :=
    (by simpa only [Metric.mem_ball, dist_eq_norm] using hh_ball : ‖h - χ‖ < θ ^ 2).le
  obtain ⟨Q, hQ_conv, hQ_lt⟩ := exists_convexPolynomial_shifted_norm_sub_lt hh_cc N₀ χ hθ2_pos
  let n : ℕ := max Q.natDegree N₀
  let a : ℕ → ℝ := fun j ↦ Q.coeff j
  have hn_ge : N₀ ≤ n := le_max_right Q.natDegree N₀
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j ↦ hQ_conv.coeff_nonneg j
  have ha_sum : ∑ j ∈ Finset.range (n + 1), a j = 1 := by
    have hsupp : Q.support ⊆ Finset.range (n + 1) := fun j hj ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp j hj).trans (le_max_left _ _)))
    have hsub : ∑ j ∈ Q.support, Q.coeff j = ∑ j ∈ Finset.range (n + 1), a j :=
      Finset.sum_subset hsupp fun j _ hj ↦ Polynomial.notMem_support_iff.mp hj
    have h1 := hQ_conv.eval_one
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def] at h1
    simp only [one_pow, mul_one] at h1
    rw [← hsub, h1]
  have hP_eq : ∑ j ∈ Finset.range (n + 1), Polynomial.monomial (N₀ + j) (a j) =
      Polynomial.X ^ N₀ * Q := by
    have hQ_sum : Q = ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (Q.coeff j) :=
      Polynomial.as_sum_range' Q (n + 1) (Nat.lt_succ_of_le (le_max_left Q.natDegree N₀))
    conv_rhs => rw [hQ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.X_pow_mul_monomial, add_comm]
  have hPh_le :
      ‖Dynamics.evalRealPoly
          (∑ j ∈ Finset.range (n + 1), Polynomial.monomial (N₀ + j) (a j)) T h - χ‖ ≤ θ ^ 2 := by
    rw [hP_eq]; exact hQ_lt.le
  let P := ∑ j ∈ Finset.range (n + 1), Polynomial.monomial (N₀ + j) (a j)
  have hA : {x ∈ example2Interval m N₀ | θ ≤ ‖(h : Multiplicative ℤ → ℂ) x - 1‖} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hx
    have h1 : (χ : Multiplicative ℤ → ℂ) x = 1 := by rw [hχ x, Set.indicator_of_mem hx]
    rw [← h1]; exact (norm_Lp_sub_apply_le hp h χ x).trans_lt (hh_le.trans_lt hθ2_lt)
  have hB : {x ∈ (example2Interval m N₀)ᶜ | θ ≤ ‖(h : Multiplicative ℤ → ℂ) x‖} = ∅ := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and, not_le]
    intro hx
    have h0 : (χ : Multiplicative ℤ → ℂ) x = 0 := by rw [hχ x, Set.indicator_of_notMem hx]
    rw [← sub_zero ((h : Multiplicative ℤ → ℂ) x), ← h0]
    exact (norm_Lp_sub_apply_le hp h χ x).trans_lt (hh_le.trans_lt hθ2_lt)
  have hC : {x ∈ example2Interval m N₀ |
      θ ≤ ‖∑ j ∈ Finset.range (n + 1),
        ((a j : ℝ) : ℂ) *
          ((∏ i ∈ Finset.Icc 1 (N₀ + j),
            example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ)))) : ℂ) *
          (h : Multiplicative ℤ → ℂ)
            (Multiplicative.ofAdd (Multiplicative.toAdd x + (N₀ : ℤ) + (j : ℤ))) - 1‖} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hx
    have h1 : (χ : Multiplicative ℤ → ℂ) x = 1 := by rw [hχ x, Set.indicator_of_mem hx]
    rw [← example2_evalRealPoly_apply p N₀ n a h x, ← h1]
    exact (norm_Lp_sub_apply_le hp (Dynamics.evalRealPoly P T h) χ x).trans_lt
      (hPh_le.trans_lt hθ2_lt)
  have hD : {x ∈ example2Interval m N₀ |
      θ ≤ ‖∑ j ∈ Finset.range (n + 1),
        ((a j : ℝ) : ℂ) *
          ((∏ i ∈ Finset.Icc 1 (N₀ + j),
            example2BaseWeight
              (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ)))) : ℂ) *
          (h : Multiplicative ℤ → ℂ)
            (Multiplicative.ofAdd (Multiplicative.toAdd x + (N₀ : ℤ) + (j : ℤ) - (n : ℤ)))‖} =
      ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hx
    let x' := Multiplicative.ofAdd (Multiplicative.toAdd x - (n : ℤ))
    have heval_x' :
        ∑ j ∈ Finset.range (n + 1),
          ((a j : ℝ) : ℂ) *
            ((∏ i ∈ Finset.Icc 1 (N₀ + j),
              example2BaseWeight
                (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ)))) : ℂ) *
            (h : Multiplicative ℤ → ℂ)
              (Multiplicative.ofAdd (Multiplicative.toAdd x + (N₀ : ℤ) + (j : ℤ) - (n : ℤ))) =
        ((Dynamics.evalRealPoly P T h : Lp ℂ p Measure.count) : Multiplicative ℤ → ℂ) x' := by
      rw [example2_evalRealPoly_apply p N₀ n a h x']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg1 : ∀ i : ℕ,
          Multiplicative.toAdd x + (i : ℤ) - (n : ℤ) = Multiplicative.toAdd x' + (i : ℤ) := by
        intro i; dsimp [x']; ring
      have harg2 :
          Multiplicative.toAdd x + (N₀ : ℤ) + (j : ℤ) - (n : ℤ) =
            Multiplicative.toAdd x' + (N₀ : ℤ) + (j : ℤ) := by
        dsimp [x']; ring
      simp_rw [harg1, harg2]
    have hx'_out : x' ∉ example2Interval m N₀ := by
      rw [mem_example2Interval_iff] at hx ⊢; dsimp [x']; omega
    have h0 : (χ : Multiplicative ℤ → ℂ) x' = 0 := by rw [hχ x', Set.indicator_of_notMem hx'_out]
    rw [heval_x', ← sub_zero (((Dynamics.evalRealPoly P T h : Lp ℂ p Measure.count) :
      Multiplicative ℤ → ℂ) x'), ← h0]
    exact (norm_Lp_sub_apply_le hp (Dynamics.evalRealPoly P T h) χ x').trans_lt
      (hPh_le.trans_lt hθ2_lt)
  exact ⟨h, χ, n, a, hn_ge, ⟨ha_nonneg, ha_sum⟩, hχ, hh_le, hPh_le, hA, hB, hC, hD, fun x hx ↦
    example2_forwardProduct_convex_sum_gt_of_approx p hp m N₀ n a ha_nonneg hθ0 hθ1
      hχ hh_le hPh_le hx⟩

/-- **Example 2 (satisfaction of Theorem B)**: for every $1 \le p < \infty$, $m \in \mathbb{Z}$,
and $N_0 \ge 1$, the weighted shift $T_{-1, w * \delta_{-1}}$ on $L^p(\mathbb{Z}, \vartheta)$
and the compact set $K = K_{N_0}$ satisfy all hypotheses and conclusions of `theoremB` while
simultaneously satisfying $\sum_{j=0}^n a_j \prod_{i=1}^{N_1+j} w(x + i - n) \to 1$ for every
$x \in \mathbb{Z}$. -/
theorem example2_satisfies_theoremB
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (m : ℤ) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    ∃ (N₁ : ℕ) (E : ℕ → Set (Multiplicative ℤ)) (a : ℕ → ℝ),
      1 ≤ N₁ ∧
      (∀ n : ℕ, E n ⊆ example2Interval m N₀ ∧ MeasurableSet (E n) ∧ 0 < Measure.count (E n)) ∧
      Tendsto (fun n : ℕ ↦ Measure.count (example2Interval m N₀ \ E n)) atTop (nhds 0) ∧
      (∀ n : ℕ, a n ∈ Set.Icc (0 : ℝ) 1) ∧
      HasSum a 1 ∧
      Filter.liminf (fun n : ℕ ↦ eLpNorm ((E n).indicator
        (fun x : Multiplicative ℤ ↦ ∑ j ∈ Finset.range (n + 1),
          a j * forwardProduct (Multiplicative.ofAdd (-1 : ℤ)) example2Weight (N₁ + j) x))
        ∞ Measure.count) atTop = ∞ ∧
      ∀ x : Multiplicative ℤ,
        Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
          a j * ∏ i ∈ Finset.Icc 1 (N₁ + j),
            example2BaseWeight (Multiplicative.ofAdd (Multiplicative.toAdd x + (i : ℤ) - (n : ℤ))))
          atTop (nhds 1) := by
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure (Multiplicative ℤ)) :=
    ⟨fun _ hK ↦ Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  have hK_fin : (example2Interval m N₀).Finite :=
    (Set.finite_Icc (m + 1) (m + (N₀ : ℤ))).image Multiplicative.ofAdd
  have hK_pos : 0 < Measure.count (example2Interval m N₀) := by
    rw [example2Interval_measure]; exact Nat.cast_pos.mpr hN₀
  obtain ⟨N₁, E, a, hN₁, hE, hE_lim, ha_mem, ha_sum, hliminf⟩ :=
    theoremB (Measure.count : Measure (Multiplicative ℤ)) p hp example2_aperiodic
      example2Weight (example2_isConvexTransitive_and_isConvexCyclic p hp).2
      (example2_empty_dual_pointSpectrum p hp) hK_fin.isCompact hK_pos
  exact ⟨N₁, E, a, hN₁, hE, hE_lim, ha_mem, ha_sum, hliminf, fun x ↦
    example2_shifted_backwardProduct_convex_sum_tendsto_one x N₁ a (fun j ↦ (ha_mem j).1) ha_sum⟩

end IntervalAndCocycleAsymptotics

end Papers.arxiv_2211_01623
