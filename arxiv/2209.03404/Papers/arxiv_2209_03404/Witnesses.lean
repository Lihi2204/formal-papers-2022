module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farshid Khojasteh,
   "On the (s,r)-contractive multi-valued operator and affirmative answers to an open question"
   (arXiv metadata title: "On the (s,r)-contractive multi-valued operator and affirmative
   answer to an open question"), arXiv:2209.03404 (v1), https://arxiv.org/abs/2209.03404.
   Original paper copyright (c) 2022 Farshid Khojasteh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or licensors is implied.
   See README.md. -/

public import Papers.arxiv_2209_03404.Defs

/-!
# Concrete Separating Witnesses at the Critical Threshold $s = 1$

This module constructs two concrete, non-singleton, closed-bounded-valued multi-valued operators on
complete metric spaces that satisfy all hypotheses of the $s = 1$ endpoint well-posedness theorem of
Farshid Khojasteh, *"On the $(s,r)$-contractive multi-valued operator and affirmative answers to an
open question"* (`arXiv:2209.03404v1`), while strictly separating the $s = 1$ operator class from
both Nadler multi-valued contractions and Popescu's $s > 1$ operator class:

- `Papers.arxiv_2209_03404.discontinuousPopescuMap` on $\mathbb{R}$: a discontinuous, genuinely
  set-valued $(1, 3/4)$-contractive operator with strict fixed point $0 \in \mathrm{SFix}(T)$ that
  is not a Nadler multi-valued contraction for any constant $L \in [0, 1)$;
- `Papers.arxiv_2209_03404.strictBoundaryPopescuMap` on $\mathbb{R} \times \mathbb{R}$: a
  genuinely set-valued $(1, 4/5)$-contractive operator with strict fixed point
  $(0, 0) \in \mathrm{SFix}(T)$ that fails to be $(s, r')$-contractive for every $s > 1$ and every
  $r' \in \mathbb{R}$, confirming that the affirmative resolution at $s = 1$ strictly extends
  Popescu's $s > 1$ theorem.

## Main declarations

- `Papers.arxiv_2209_03404.discontinuousPopescuMap`,
  `Papers.arxiv_2209_03404.isClosedBoundedValued_discontinuousPopescuMap`,
  `Papers.arxiv_2209_03404.isStrictMultivaluedFixedPt_discontinuousPopescuMap_zero`,
  `Papers.arxiv_2209_03404.strictMultivaluedFixedPoints_discontinuousPopescuMap_nonempty`,
  `Papers.arxiv_2209_03404.forall_ne_singleton_discontinuousPopescuMap_two`,
  `Papers.arxiv_2209_03404.isPopescuContractiveWith_discontinuousPopescuMap`,
  `Papers.arxiv_2209_03404.isClosedPopescuContractiveWith_discontinuousPopescuMap`,
  `Papers.arxiv_2209_03404.not_isMultivaluedContraction_discontinuousPopescuMap`,
  `Papers.arxiv_2209_03404.discontinuousPopescuMap_eq_4_2_counterexample`: discontinuous
  non-singleton $(1, 3/4)$-contractive operator on $\mathbb{R}$ failing Nadler's contraction
  condition and refuting the final equality displayed in Equation `(2.2)`.
- `Papers.arxiv_2209_03404.strictBoundaryPopescuMap`,
  `Papers.arxiv_2209_03404.isClosedBoundedValued_strictBoundaryPopescuMap`,
  `Papers.arxiv_2209_03404.isStrictMultivaluedFixedPt_strictBoundaryPopescuMap_zero`,
  `Papers.arxiv_2209_03404.strictMultivaluedFixedPoints_strictBoundaryPopescuMap_nonempty`,
  `Papers.arxiv_2209_03404.forall_ne_singleton_strictBoundaryPopescuMap`,
  `Papers.arxiv_2209_03404.isPopescuContractiveWith_strictBoundaryPopescuMap`,
  `Papers.arxiv_2209_03404.isClosedPopescuContractiveWith_strictBoundaryPopescuMap`,
  `Papers.arxiv_2209_03404.not_isPopescuContractiveWith_strictBoundaryPopescuMap_of_one_lt`,
  `Papers.arxiv_2209_03404.not_isClosedPopescuContractiveWith_strictBoundaryPopescuMap_of_one_lt`:
  planar $(1, 4/5)$-contractive operator with $\mathrm{SFix}(T) \ne \emptyset$ separating $s = 1$
  from every $(s, r')$-contractive regime with $s > 1$.

## Source correspondence

- Source file: `main.tex` (`arXiv:2209.03404v1`)
- Theorem 1.5 (Popescu, Theorem 4.4, lines 144–155) and Theorem 1.6 (Open Question,
  lines 164–171): strict separation of the $s = 1$ hypothesis regime from Popescu's $s > 1$ regime
  (`strictBoundaryPopescuMap`, `isPopescuContractiveWith_strictBoundaryPopescuMap`,
  `isClosedPopescuContractiveWith_strictBoundaryPopescuMap`,
  `not_isPopescuContractiveWith_strictBoundaryPopescuMap_of_one_lt`,
  `not_isClosedPopescuContractiveWith_strictBoundaryPopescuMap_of_one_lt`)
- Equation `(2.2)` (line 200): `discontinuousPopescuMap_eq_4_2_counterexample`
- Theorem 2.1 (lines 174–220): concrete non-singleton, non-Nadler domain witnesses
  for the hypotheses of Theorem 2.1 on $\mathbb{R}$ and $\mathbb{R} \times \mathbb{R}$
  (`discontinuousPopescuMap`, `isClosedBoundedValued_discontinuousPopescuMap`,
  `discontinuousPopescuMap_def`, `discontinuousPopescuMap_apply`,
  `isStrictMultivaluedFixedPt_discontinuousPopescuMap_zero`,
  `strictMultivaluedFixedPoints_discontinuousPopescuMap_nonempty`,
  `forall_ne_singleton_discontinuousPopescuMap_two`,
  `isPopescuContractiveWith_discontinuousPopescuMap`,
  `isClosedPopescuContractiveWith_discontinuousPopescuMap`,
  `not_isMultivaluedContraction_discontinuousPopescuMap`,
  `strictBoundaryPopescuMap_def`, `strictBoundaryPopescuMap_apply`,
  `isClosedBoundedValued_strictBoundaryPopescuMap`,
  `isStrictMultivaluedFixedPt_strictBoundaryPopescuMap_zero`,
  `strictMultivaluedFixedPoints_strictBoundaryPopescuMap_nonempty`,
  `forall_ne_singleton_strictBoundaryPopescuMap`)

## Formalization notes

See `Papers/arxiv_2209_03404/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2209_03404.discontinuousPopescuMap_eq_4_2_counterexample` for the intermediate
proof-display discrepancy in Equation `(2.2)` (`main.tex:200`).
-/

public section

namespace Papers.arxiv_2209_03404

open Metric Set
open scoped Topology

/-! ### Discontinuous Non-Singleton Non-Nadler $(1, 3/4)$-Contractive Witness on $\mathbb{R}$ -/

section DiscontinuousWitness

/-- Discontinuous closed-bounded-valued multi-valued operator on $\mathbb{R}$ given by
$T(x) = \overline{B}(0, |x|/2)$ for $|x| \le 2$ and $T(x) = [0, 1/2]$ for $|x| > 2$. -/
@[expose] noncomputable def discontinuousPopescuMap (x : ℝ) : Set ℝ :=
  if |x| ≤ 2 then Metric.closedBall 0 (|x| / 2) else Set.Icc 0 (1 / 2)

/-- Definitional unfolding of `Papers.arxiv_2209_03404.discontinuousPopescuMap`. -/
lemma discontinuousPopescuMap_def :
    discontinuousPopescuMap =
      fun x : ℝ ↦ if |x| ≤ 2 then Metric.closedBall 0 (|x| / 2) else Set.Icc 0 (1 / 2) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2209_03404.discontinuousPopescuMap`. -/
@[simp, grind =]
lemma discontinuousPopescuMap_apply (x : ℝ) :
    discontinuousPopescuMap x =
      if |x| ≤ 2 then Metric.closedBall 0 (|x| / 2) else Set.Icc 0 (1 / 2) :=
  rfl

/-- `Papers.arxiv_2209_03404.discontinuousPopescuMap` takes values in
$\mathcal{CB}(\mathbb{R})$. -/
theorem isClosedBoundedValued_discontinuousPopescuMap :
    IsClosedBoundedValued discontinuousPopescuMap :=
  isClosedBoundedValued_iff.mpr fun x ↦ by
    rw [discontinuousPopescuMap_apply]
    split_ifs
    · exact isClosedBounded_closedBall (by positivity)
    · exact isClosedBounded_Icc_real (by norm_num)

/-- The origin $0 \in \mathbb{R}$ is a strict fixed point of
`Papers.arxiv_2209_03404.discontinuousPopescuMap`. -/
theorem isStrictMultivaluedFixedPt_discontinuousPopescuMap_zero :
    Function.IsStrictMultivaluedFixedPt discontinuousPopescuMap 0 := by
  rw [Function.isStrictMultivaluedFixedPt_iff, discontinuousPopescuMap_apply]
  split_ifs with h
  · rw [abs_zero, zero_div, closedBall_zero]
  · exfalso
    exact h (by norm_num)

/-- The strict fixed-point set $\mathrm{SFix}(T)$ of
`Papers.arxiv_2209_03404.discontinuousPopescuMap` is nonempty. -/
theorem strictMultivaluedFixedPoints_discontinuousPopescuMap_nonempty :
    (Function.strictMultivaluedFixedPoints discontinuousPopescuMap).Nonempty :=
  ⟨0, Function.mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt.mpr
    isStrictMultivaluedFixedPt_discontinuousPopescuMap_zero⟩

/-- At $x = 2$, `Papers.arxiv_2209_03404.discontinuousPopescuMap` takes the non-singleton value
$[-1, 1]$, so it is not equal to `{y}` for any $y \in \mathbb{R}$. -/
theorem forall_ne_singleton_discontinuousPopescuMap_two :
    ∀ y : ℝ, discontinuousPopescuMap 2 ≠ {y} := by
  intro y
  rw [discontinuousPopescuMap_apply]
  split_ifs with h
  · exact forall_ne_singleton_closedBall_abs_half_two y
  · exfalso
    exact h (by norm_num)

private lemma hausdorffDist_closedBall_Icc_le_three_fourths_infDist {x y : ℝ} (hx : |x| ≤ 2)
    (hy : ¬ |y| ≤ 2) :
    hausdorffDist (Metric.closedBall (0 : ℝ) (|x| / 2)) (Set.Icc 0 (1 / 2)) ≤
      (3 / 4) * infDist y (Set.Icc 0 (1 / 2)) := by
  have hH : hausdorffDist (Metric.closedBall (0 : ℝ) (|x| / 2)) (Set.Icc 0 (1 / 2)) ≤ 1 := by
    refine hausdorffDist_le_of_mem_dist zero_le_one (fun u hu ↦ ?_) (fun v hv ↦ ?_)
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
      rw [mem_closedBall] at hu
      linarith
    · refine ⟨0, mem_closedBall_self (by positivity), ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
      linarith [hv.2]
  have hinf : 3 / 2 ≤ infDist y (Set.Icc 0 (1 / 2)) := by
    refine (le_infDist (nonempty_Icc.mpr (by norm_num))).mpr fun u hu ↦ ?_
    rw [Real.dist_eq]
    have hy_gt : 2 < |y| := not_le.mp hy
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hy_gt
      linarith [le_abs_self (y - u), hu.2]
    · rw [abs_of_neg hy0] at hy_gt
      linarith [neg_le_abs (y - u), hu.1]
  linarith

private lemma hausdorffDist_discontinuousPopescuMap_le (x y : ℝ) :
    hausdorffDist (discontinuousPopescuMap x) (discontinuousPopescuMap y) ≤
      (3 / 4) * multivaluedCiricMax discontinuousPopescuMap x y := by
  have hcb := dist_le_multivaluedCiricMax discontinuousPopescuMap x y
  have hleft := infDist_left_le_multivaluedCiricMax discontinuousPopescuMap x y
  have hright := infDist_right_le_multivaluedCiricMax discontinuousPopescuMap x y
  have hnonneg := multivaluedCiricMax_nonneg discontinuousPopescuMap x y
  by_cases hx : |x| ≤ 2 <;> by_cases hy : |y| ≤ 2
  · have hxy :
        hausdorffDist (discontinuousPopescuMap x) (discontinuousPopescuMap y) ≤
          (1 / 2) * dist x y := by
      rw [discontinuousPopescuMap_apply, discontinuousPopescuMap_apply]
      split_ifs
      exact isMultivaluedContractionWith_closedBall_abs_half.hausdorffDist_le_mul x y
    linarith [dist_nonneg (x := x) (y := y)]
  · have h1 : discontinuousPopescuMap x = Metric.closedBall 0 (|x| / 2) := by
      rw [discontinuousPopescuMap_apply]
      split_ifs
      rfl
    have h2 : discontinuousPopescuMap y = Set.Icc 0 (1 / 2) := by
      rw [discontinuousPopescuMap_apply]
      split_ifs
      rfl
    rw [h2] at hright
    rw [h1, h2]
    have hm := hausdorffDist_closedBall_Icc_le_three_fourths_infDist hx hy
    linarith
  · have h1 : discontinuousPopescuMap x = Set.Icc 0 (1 / 2) := by
      rw [discontinuousPopescuMap_apply]
      split_ifs
      rfl
    have h2 : discontinuousPopescuMap y = Metric.closedBall 0 (|y| / 2) := by
      rw [discontinuousPopescuMap_apply]
      split_ifs
      rfl
    rw [h1] at hleft
    rw [h1, h2, hausdorffDist_comm]
    have hm := hausdorffDist_closedBall_Icc_le_three_fourths_infDist hy hx
    linarith
  · have h1 : discontinuousPopescuMap x = Set.Icc 0 (1 / 2) := by
      rw [discontinuousPopescuMap_apply]
      split_ifs
      rfl
    have h2 : discontinuousPopescuMap y = Set.Icc 0 (1 / 2) := by
      rw [discontinuousPopescuMap_apply]
      split_ifs
      rfl
    rw [h1, h2, hausdorffDist_self_zero]
    linarith

/-- `Papers.arxiv_2209_03404.discontinuousPopescuMap` is a Popescu $(1, 3/4)$-contractive
multi-valued operator on $\mathcal{CB}(\mathbb{R})$. -/
theorem isPopescuContractiveWith_discontinuousPopescuMap :
    IsPopescuContractiveWith 1 (3 / 4) discontinuousPopescuMap :=
  isPopescuContractiveWith_iff.mpr
    ⟨isClosedBoundedValued_discontinuousPopescuMap, by norm_num, by norm_num, by norm_num,
      fun x y _ ↦ hausdorffDist_discontinuousPopescuMap_le x y⟩

/-- `Papers.arxiv_2209_03404.discontinuousPopescuMap` satisfies the
$\mathcal{CL}(\mathbb{R})$-level Popescu $(1, 3/4)$-contractive condition
`IsClosedPopescuContractiveWith`. -/
theorem isClosedPopescuContractiveWith_discontinuousPopescuMap :
    IsClosedPopescuContractiveWith 1 (3 / 4) discontinuousPopescuMap :=
  isPopescuContractiveWith_discontinuousPopescuMap.toClosed

/-- `Papers.arxiv_2209_03404.discontinuousPopescuMap` is Popescu $(2, 3/4)$-contractive on
$\mathcal{CB}(\mathbb{R})$, giving an explicit witness with $s = 2 > 1$. -/
theorem isPopescuContractiveWith_discontinuousPopescuMap_two :
    IsPopescuContractiveWith 2 (3 / 4) discontinuousPopescuMap :=
  isPopescuContractiveWith_iff.mpr
    ⟨isClosedBoundedValued_discontinuousPopescuMap, by norm_num, by norm_num, by norm_num,
      fun x y _ ↦ hausdorffDist_discontinuousPopescuMap_le x y⟩

/-- `Papers.arxiv_2209_03404.discontinuousPopescuMap` satisfies
`IsClosedPopescuContractiveWith 2 (3 / 4)`. -/
theorem isClosedPopescuContractiveWith_discontinuousPopescuMap_two :
    IsClosedPopescuContractiveWith 2 (3 / 4) discontinuousPopescuMap :=
  isPopescuContractiveWith_discontinuousPopescuMap_two.toClosed

/-- `Papers.arxiv_2209_03404.discontinuousPopescuMap` is not a Nadler multi-valued contraction
on $\mathbb{R}$ for any Lipschitz constant $L \in [0, 1)$. -/
theorem not_isMultivaluedContraction_discontinuousPopescuMap :
    ¬ IsMultivaluedContraction discontinuousPopescuMap := by
  intro h
  obtain ⟨L, hL⟩ := isMultivaluedContraction_iff.mp h
  have hle := hL.hausdorffDist_le_mul 2 (5 / 2)
  have hmem : (-1 : ℝ) ∈ discontinuousPopescuMap 2 := by
    rw [discontinuousPopescuMap_apply]
    split_ifs with h2
    · rw [mem_closedBall, Real.dist_eq]
      norm_num
    · exfalso
      exact h2 (by norm_num)
  have h52 : discontinuousPopescuMap (5 / 2) = Set.Icc 0 (1 / 2) := by
    rw [discontinuousPopescuMap_apply]
    split_ifs with h5
    · exfalso
      norm_num at h5
    · rfl
  have hdube :
      infDist (-1 : ℝ) (discontinuousPopescuMap (5 / 2)) ≤
        hausdorffDist (discontinuousPopescuMap 2) (discontinuousPopescuMap (5 / 2)) :=
    (isClosedBoundedValued_discontinuousPopescuMap.isClosedBounded
      2).infDist_le_hausdorffDist_of_mem
        (isClosedBoundedValued_discontinuousPopescuMap.isClosedBounded (5 / 2)) hmem
  have hinf : 1 ≤ infDist (-1 : ℝ) (discontinuousPopescuMap (5 / 2)) := by
    rw [h52]
    refine (le_infDist (nonempty_Icc.mpr (by norm_num))).mpr fun u hu ↦ ?_
    rw [Real.dist_eq]
    linarith [neg_le_abs (-1 - u), hu.1]
  have hdist : dist (2 : ℝ) (5 / 2) = 1 / 2 := by
    rw [Real.dist_eq]
    norm_num
  rw [hdist] at hle
  linarith [hL.lt_one]

/-- Counterexample to the final equality displayed in Equation `(2.2)`
(`main.tex:200`): even for the non-singleton
$(1, 3/4)$-contractive operator `discontinuousPopescuMap` on $\mathbb{R}$ with strict fixed point
$z = 0$ and $\mathcal{H}(\{x_n\}, T(x_n)) \to 0$ (e.g. $x = 1$, where $T(1) = [-1/2, 1/2]$ and
$\mathcal{H}(\{1\}, T(1)) = 3/2$), the displayed identity
$\max\{d(x, z), \mathcal{H}(\{x\}, Tx), \tfrac{1}{2}(2d(x, z) + \mathcal{H}(\{x\}, Tx))\} =
\max\{d(x, z), \mathcal{H}(\{x\}, Tx), d(x, z) + \mathcal{H}(\{z\}, Tx)\}$
fails strictly ($7/4 \ne 3/2$). -/
theorem discontinuousPopescuMap_eq_4_2_counterexample :
    ∃ (T : ℝ → Set ℝ) (z x : ℝ),
      IsClosedPopescuContractiveWith 1 (3 / 4) T ∧
        IsPopescuContractiveWith 1 (3 / 4) T ∧
        IsStrictMultivaluedFixedPt T z ∧
        (∀ y : ℝ, T 2 ≠ {y}) ∧
        max (dist x z) (max (hausdorffDist {x} (T x))
          ((2 * dist x z + hausdorffDist {x} (T x)) / 2)) ≠
          max (dist x z) (max (hausdorffDist {x} (T x))
            (dist x z + hausdorffDist {z} (T x))) := by
  refine ⟨discontinuousPopescuMap, 0, 1,
    isClosedPopescuContractiveWith_discontinuousPopescuMap,
    isPopescuContractiveWith_discontinuousPopescuMap,
    isStrictMultivaluedFixedPt_discontinuousPopescuMap_zero,
    forall_ne_singleton_discontinuousPopescuMap_two, ?_⟩
  have hT1 : discontinuousPopescuMap 1 = Metric.closedBall (0 : ℝ) (1 / 2) := by
    rw [discontinuousPopescuMap_apply]
    split_ifs with h1
    · norm_num
    · exfalso
      exact h1 (by norm_num)
  have hH1 : hausdorffDist ({1} : Set ℝ) (discontinuousPopescuMap 1) = 3 / 2 := by
    rw [hT1]
    refine le_antisymm ?_ ?_
    · refine hausdorffDist_le_of_mem_dist (by norm_num) ?_ ?_
      · intro u hu
        rw [mem_singleton_iff] at hu
        subst hu
        refine ⟨0, mem_closedBall_self (by norm_num), ?_⟩
        rw [Real.dist_eq, sub_zero, abs_one]
        norm_num
      · intro v hv
        rw [mem_closedBall, Real.dist_eq, sub_zero] at hv
        refine ⟨1, mem_singleton 1, ?_⟩
        rw [Real.dist_eq]
        exact abs_le.mpr ⟨by linarith [abs_le.mp hv], by linarith [abs_le.mp hv]⟩
    · have hmem : (-1 / 2 : ℝ) ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
        rw [mem_closedBall, Real.dist_eq]
        norm_num
      have hdube :=
        (isClosedBounded_closedBall (x := (0 : ℝ)) (r := 1 / 2)
          (by norm_num)).infDist_le_hausdorffDist_of_mem
          (isClosedBounded_singleton (1 : ℝ)) hmem
      rw [hausdorffDist_comm] at hdube
      refine le_trans ?_ hdube
      rw [infDist_singleton, Real.dist_eq]
      norm_num
  have hH0 : hausdorffDist ({0} : Set ℝ) (discontinuousPopescuMap 1) = 1 / 2 := by
    rw [hT1]
    refine le_antisymm ?_ ?_
    · refine hausdorffDist_le_of_mem_dist (by norm_num) ?_ ?_
      · intro u hu
        rw [mem_singleton_iff] at hu
        subst hu
        refine ⟨0, mem_closedBall_self (by norm_num), ?_⟩
        rw [Real.dist_eq, sub_zero, abs_zero]
        norm_num
      · intro v hv
        rw [mem_closedBall, Real.dist_eq, sub_zero] at hv
        refine ⟨0, mem_singleton 0, ?_⟩
        rwa [Real.dist_eq, sub_zero]
    · have hmem : (1 / 2 : ℝ) ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
        rw [mem_closedBall, Real.dist_eq]
        norm_num
      have hdube :=
        (isClosedBounded_closedBall (x := (0 : ℝ)) (r := 1 / 2)
          (by norm_num)).infDist_le_hausdorffDist_of_mem
          (isClosedBounded_singleton (0 : ℝ)) hmem
      rw [hausdorffDist_comm] at hdube
      refine le_trans ?_ hdube
      rw [infDist_singleton, Real.dist_eq]
      norm_num
  have hd10 : dist (1 : ℝ) 0 = 1 := by
    rw [Real.dist_eq, sub_zero, abs_one]
  rw [hd10, hH1, hH0]
  norm_num

end DiscontinuousWitness

/-! ### Strict Boundary Separation Witness on $\mathbb{R} \times \mathbb{R}$ -/

section StrictBoundaryWitness

/-- Multi-valued operator on $\mathbb{R} \times \mathbb{R}$ that is Popescu $(1, 4/5)$-contractive
with strict fixed point $(0, 0)$, yet fails to be $(s, r')$-contractive for every $s > 1$ and
every $r' \in \mathbb{R}$. -/
@[expose] noncomputable def strictBoundaryPopescuMap (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  if p.1 = -1 ∧ 2 < p.2 ∧ p.2 ≤ 21 / 10 then
    Set.Icc (-7 / 5) (-1 - (p.2 - 2) / 2) ×ˢ ({0} : Set ℝ)
  else if p.1 = 1 ∧ 2 < p.2 ∧ p.2 ≤ 21 / 10 then
    Set.Icc (1 + (p.2 - 2) / 2) (7 / 5) ×ˢ ({0} : Set ℝ)
  else
    ({(0, 0)} : Set (ℝ × ℝ))

/-- Definitional unfolding of `Papers.arxiv_2209_03404.strictBoundaryPopescuMap`. -/
lemma strictBoundaryPopescuMap_def :
    strictBoundaryPopescuMap =
      fun p : ℝ × ℝ ↦
        if p.1 = -1 ∧ 2 < p.2 ∧ p.2 ≤ 21 / 10 then
          Set.Icc (-7 / 5) (-1 - (p.2 - 2) / 2) ×ˢ ({0} : Set ℝ)
        else if p.1 = 1 ∧ 2 < p.2 ∧ p.2 ≤ 21 / 10 then
          Set.Icc (1 + (p.2 - 2) / 2) (7 / 5) ×ˢ ({0} : Set ℝ)
        else
          ({(0, 0)} : Set (ℝ × ℝ)) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2209_03404.strictBoundaryPopescuMap`. -/
@[grind =]
lemma strictBoundaryPopescuMap_apply (p : ℝ × ℝ) :
    strictBoundaryPopescuMap p =
      if p.1 = -1 ∧ 2 < p.2 ∧ p.2 ≤ 21 / 10 then
        Set.Icc (-7 / 5) (-1 - (p.2 - 2) / 2) ×ˢ ({0} : Set ℝ)
      else if p.1 = 1 ∧ 2 < p.2 ∧ p.2 ≤ 21 / 10 then
        Set.Icc (1 + (p.2 - 2) / 2) (7 / 5) ×ˢ ({0} : Set ℝ)
      else
        ({(0, 0)} : Set (ℝ × ℝ)) :=
  rfl

private lemma isClosedBounded_Icc_prod_singleton_zero {a b : ℝ} (hab : a ≤ b) :
    IsClosedBounded (Set.Icc a b ×ˢ ({0} : Set ℝ)) :=
  (isCompact_Icc.prod isCompact_singleton).isClosedBounded
    ((nonempty_Icc.mpr hab).prod (singleton_nonempty 0))

/-- `Papers.arxiv_2209_03404.strictBoundaryPopescuMap` takes values in
$\mathcal{CB}(\mathbb{R} \times \mathbb{R})$. -/
theorem isClosedBoundedValued_strictBoundaryPopescuMap :
    IsClosedBoundedValued strictBoundaryPopescuMap :=
  isClosedBoundedValued_iff.mpr fun p ↦ by
    rw [strictBoundaryPopescuMap_apply]
    split_ifs with h₁ h₂
    · exact isClosedBounded_Icc_prod_singleton_zero (by linarith [h₁.2.2])
    · exact isClosedBounded_Icc_prod_singleton_zero (by linarith [h₂.2.2])
    · exact isClosedBounded_singleton (0, 0)

/-- The origin $(0, 0) \in \mathbb{R} \times \mathbb{R}$ is a strict fixed point of
`Papers.arxiv_2209_03404.strictBoundaryPopescuMap`. -/
theorem isStrictMultivaluedFixedPt_strictBoundaryPopescuMap_zero :
    Function.IsStrictMultivaluedFixedPt strictBoundaryPopescuMap (0, 0) := by
  rw [Function.isStrictMultivaluedFixedPt_iff, strictBoundaryPopescuMap_apply]
  split_ifs with h₁ h₂
  · exfalso
    norm_num at h₁
  · exfalso
    norm_num at h₂
  · rfl

/-- The strict fixed-point set $\mathrm{SFix}(T)$ of
`Papers.arxiv_2209_03404.strictBoundaryPopescuMap` is nonempty. -/
theorem strictMultivaluedFixedPoints_strictBoundaryPopescuMap_nonempty :
    (Function.strictMultivaluedFixedPoints strictBoundaryPopescuMap).Nonempty :=
  ⟨(0, 0), Function.mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt.mpr
    isStrictMultivaluedFixedPt_strictBoundaryPopescuMap_zero⟩

/-- At $p = (1, 21/10)$, `Papers.arxiv_2209_03404.strictBoundaryPopescuMap` equals
$[21/20, 7/5] \times \{0\}$, which is not equal to `{q}` for any
$q \in \mathbb{R} \times \mathbb{R}$. -/
theorem forall_ne_singleton_strictBoundaryPopescuMap :
    ∀ q : ℝ × ℝ, strictBoundaryPopescuMap (1, 21 / 10) ≠ {q} := by
  intro q hq
  have heval :
      strictBoundaryPopescuMap (1, 21 / 10) =
        Set.Icc (1 + ((21 / 10 : ℝ) - 2) / 2) (7 / 5) ×ˢ ({0} : Set ℝ) := by
    rw [strictBoundaryPopescuMap_apply]
    split_ifs with h₁ h₂
    · exfalso
      norm_num at h₁
    · rfl
    · exfalso
      exact h₂ ⟨rfl, by norm_num, le_rfl⟩
  rw [heval] at hq
  have ha : ((21 / 20 : ℝ), (0 : ℝ)) ∈ ({q} : Set (ℝ × ℝ)) := by
    rw [← hq]
    exact ⟨⟨by norm_num, by norm_num⟩, rfl⟩
  have hb : ((7 / 5 : ℝ), (0 : ℝ)) ∈ ({q} : Set (ℝ × ℝ)) := by
    rw [← hq]
    exact ⟨⟨by norm_num, le_rfl⟩, rfl⟩
  rw [mem_singleton_iff] at ha hb
  have heq : ((21 / 20 : ℝ), (0 : ℝ)) = ((7 / 5 : ℝ), (0 : ℝ)) := ha.trans hb.symm
  norm_num [Prod.ext_iff] at heq

private lemma hausdorffDist_prod_zero_singleton_le {S : Set (ℝ × ℝ)} (hne : S.Nonempty)
    (hS : ∀ w ∈ S, |w.1| ≤ 7 / 5 ∧ w.2 = 0) :
    hausdorffDist S ({(0, 0)} : Set (ℝ × ℝ)) ≤ 7 / 5 := by
  refine hausdorffDist_le_of_mem_dist (by norm_num) (fun w hw ↦ ?_) (fun v hv ↦ ?_)
  · refine ⟨(0, 0), mem_singleton _, ?_⟩
    obtain ⟨hw1, hw2⟩ := hS w hw
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hw2, sub_zero, sub_zero, abs_zero]
    exact max_le hw1 (by norm_num)
  · rw [mem_singleton_iff] at hv
    subst hv
    obtain ⟨w₀, hw₀⟩ := hne
    obtain ⟨hw1, hw2⟩ := hS w₀ hw₀
    refine ⟨w₀, hw₀, ?_⟩
    rw [dist_comm, Prod.dist_eq, Real.dist_eq, Real.dist_eq, hw2, sub_zero, sub_zero, abs_zero]
    exact max_le hw1 (by norm_num)

private lemma two_le_infDist_of_snd_zero {p : ℝ × ℝ} {S : Set (ℝ × ℝ)} (hne : S.Nonempty)
    (hp : 2 ≤ p.2) (hS : ∀ w ∈ S, w.2 = 0) : 2 ≤ infDist p S := by
  refine (le_infDist hne).mpr fun w hw ↦ ?_
  rw [Prod.dist_eq, Real.dist_eq (p.2), hS w hw, sub_zero, abs_of_nonneg (by linarith)]
  exact le_trans hp (le_max_right _ _)

private lemma hausdorffDist_Icc_left_prod_le {a b₁ b₂ : ℝ} (hb₁ : a ≤ b₁) (hb₂ : a ≤ b₂) :
    hausdorffDist (Set.Icc a b₁ ×ˢ ({0} : Set ℝ)) (Set.Icc a b₂ ×ˢ ({0} : Set ℝ)) ≤
      |b₁ - b₂| := by
  have hstep : ∀ {c₁ c₂ : ℝ}, a ≤ c₁ → a ≤ c₂ →
      ∀ u ∈ Set.Icc a c₁ ×ˢ ({0} : Set ℝ),
        ∃ v ∈ Set.Icc a c₂ ×ˢ ({0} : Set ℝ), dist u v ≤ |c₁ - c₂| := by
    intro c₁ c₂ _ hc₂ u ⟨hu1, hu2⟩
    rw [mem_singleton_iff] at hu2
    refine ⟨(min c₂ u.1, 0), ⟨⟨le_min hc₂ hu1.1, min_le_left _ _⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hu2, sub_self, abs_zero,
      max_eq_left (abs_nonneg _)]
    rcases le_total c₂ u.1 with hle | hle
    · rw [min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [hu1.2, le_abs_self (c₁ - c₂)]
    · rw [min_eq_right hle, sub_self, abs_zero]
      exact abs_nonneg _
  refine hausdorffDist_le_of_mem_dist (abs_nonneg _) (hstep hb₁ hb₂) fun v hv ↦ ?_
  obtain ⟨u, hu, huv⟩ := hstep hb₂ hb₁ v hv
  rw [abs_sub_comm] at huv
  exact ⟨u, hu, huv⟩

private lemma hausdorffDist_Icc_right_prod_le {a₁ a₂ b : ℝ} (ha₁ : a₁ ≤ b) (ha₂ : a₂ ≤ b) :
    hausdorffDist (Set.Icc a₁ b ×ˢ ({0} : Set ℝ)) (Set.Icc a₂ b ×ˢ ({0} : Set ℝ)) ≤
      |a₁ - a₂| := by
  have hstep : ∀ {c₁ c₂ : ℝ}, c₁ ≤ b → c₂ ≤ b →
      ∀ u ∈ Set.Icc c₁ b ×ˢ ({0} : Set ℝ),
        ∃ v ∈ Set.Icc c₂ b ×ˢ ({0} : Set ℝ), dist u v ≤ |c₁ - c₂| := by
    intro c₁ c₂ _ hc₂ u ⟨hu1, hu2⟩
    rw [mem_singleton_iff] at hu2
    refine ⟨(max c₂ u.1, 0), ⟨⟨le_max_left _ _, max_le hc₂ hu1.2⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hu2, sub_self, abs_zero,
      max_eq_left (abs_nonneg _)]
    rcases le_total c₂ u.1 with hle | hle
    · rw [max_eq_right hle, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [hu1.1, neg_le_abs (c₁ - c₂)]
  refine hausdorffDist_le_of_mem_dist (abs_nonneg _) (hstep ha₁ ha₂) fun v hv ↦ ?_
  obtain ⟨u, hu, huv⟩ := hstep ha₂ ha₁ v hv
  rw [abs_sub_comm] at huv
  exact ⟨u, hu, huv⟩

/-- `Papers.arxiv_2209_03404.strictBoundaryPopescuMap` is a Popescu $(1, 4/5)$-contractive
multi-valued operator on $\mathcal{CB}(\mathbb{R} \times \mathbb{R})$. -/
theorem isPopescuContractiveWith_strictBoundaryPopescuMap :
    IsPopescuContractiveWith 1 (4 / 5) strictBoundaryPopescuMap := by
  refine isPopescuContractiveWith_iff.mpr
    ⟨isClosedBoundedValued_strictBoundaryPopescuMap, by norm_num, by norm_num, by norm_num,
      fun p q hpq ↦ ?_⟩
  have hcb := dist_le_multivaluedCiricMax strictBoundaryPopescuMap p q
  have hleft := infDist_left_le_multivaluedCiricMax strictBoundaryPopescuMap p q
  have hright := infDist_right_le_multivaluedCiricMax strictBoundaryPopescuMap p q
  have hnonneg := multivaluedCiricMax_nonneg strictBoundaryPopescuMap p q
  have hsub_left : ∀ r : ℝ × ℝ, 2 < r.2 → r.2 ≤ 21 / 10 →
      ∀ w ∈ Set.Icc (-7 / 5) (-1 - (r.2 - 2) / 2) ×ˢ ({0} : Set ℝ),
        |w.1| ≤ 7 / 5 ∧ w.2 = 0 := by
    rintro r hr1 _ w ⟨⟨hw1, hw2⟩, hw0⟩
    rw [mem_singleton_iff] at hw0
    exact ⟨abs_le.mpr ⟨by linarith [hw1], by linarith⟩, hw0⟩
  have hsub_right : ∀ r : ℝ × ℝ, 2 < r.2 → r.2 ≤ 21 / 10 →
      ∀ w ∈ Set.Icc (1 + (r.2 - 2) / 2) (7 / 5) ×ˢ ({0} : Set ℝ),
        |w.1| ≤ 7 / 5 ∧ w.2 = 0 := by
    rintro r hr1 _ w ⟨⟨hw1, hw2⟩, hw0⟩
    rw [mem_singleton_iff] at hw0
    exact ⟨abs_le.mpr ⟨by linarith, hw2⟩, hw0⟩
  by_cases hp₁ : p.1 = -1 ∧ 2 < p.2 ∧ p.2 ≤ 21 / 10
  · have hTp : strictBoundaryPopescuMap p =
        Set.Icc (-7 / 5) (-1 - (p.2 - 2) / 2) ×ˢ ({0} : Set ℝ) := by
      rw [strictBoundaryPopescuMap_apply]
      split_ifs
      rfl
    have hp_ne : (Set.Icc (-7 / 5) (-1 - (p.2 - 2) / 2) ×ˢ ({0} : Set ℝ)).Nonempty :=
      (isClosedBounded_Icc_prod_singleton_zero (by linarith [hp₁.2.2])).nonempty
    by_cases hq₁ : q.1 = -1 ∧ 2 < q.2 ∧ q.2 ≤ 21 / 10
    · have hTq : strictBoundaryPopescuMap q =
          Set.Icc (-7 / 5) (-1 - (q.2 - 2) / 2) ×ˢ ({0} : Set ℝ) := by
        rw [strictBoundaryPopescuMap_apply]
        split_ifs
        rfl
      rw [hTp, hTq]
      have hH := hausdorffDist_Icc_left_prod_le (a := -7 / 5)
        (by linarith [hp₁.2.2] : -7 / 5 ≤ -1 - (p.2 - 2) / 2)
        (by linarith [hq₁.2.2] : -7 / 5 ≤ -1 - (q.2 - 2) / 2)
      have hdiff : |(-1 - (p.2 - 2) / 2) - (-1 - (q.2 - 2) / 2)| ≤ (1 / 2) * dist p q := by
        have heq : (-1 - (p.2 - 2) / 2) - (-1 - (q.2 - 2) / 2) = -(p.2 - q.2) / 2 := by ring
        rw [heq, abs_div, abs_neg, abs_two, Prod.dist_eq, Real.dist_eq (p.2)]
        linarith [le_max_right (dist p.1 q.1) |p.2 - q.2|]
      linarith [dist_nonneg (x := p) (y := q)]
    · by_cases hq₂ : q.1 = 1 ∧ 2 < q.2 ∧ q.2 ≤ 21 / 10
      · exfalso
        rw [hTp, one_mul] at hpq
        have hdist_qp : dist q p = 2 := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hp₁.1, hq₂.1]
          have h1 : |(1 : ℝ) - (-1)| = 2 := by norm_num
          have h2 : |q.2 - p.2| ≤ 2 := abs_le.mpr ⟨by linarith [hp₁.2.1, hp₁.2.2, hq₂.2.1, hq₂.2.2],
            by linarith [hp₁.2.1, hp₁.2.2, hq₂.2.1, hq₂.2.2]⟩
          rw [h1, max_eq_left h2]
        have hinf_gt : 2 + (p.2 - 2) / 2 ≤
            infDist q (Set.Icc (-7 / 5) (-1 - (p.2 - 2) / 2) ×ˢ ({0} : Set ℝ)) := by
          refine (le_infDist hp_ne).mpr fun w ⟨⟨_, hw2⟩, _⟩ ↦ ?_
          rw [Prod.dist_eq, Real.dist_eq (q.1), hq₂.1]
          have h1 : 2 + (p.2 - 2) / 2 ≤ |1 - w.1| := by linarith [le_abs_self (1 - w.1)]
          exact h1.trans (le_max_left _ _)
        linarith [hp₁.2.1]
      · have hTq : strictBoundaryPopescuMap q = ({(0, 0)} : Set (ℝ × ℝ)) := by
          rw [strictBoundaryPopescuMap_apply]
          split_ifs
          rfl
        rw [hTp] at hleft ⊢
        rw [hTq]
        have hH := hausdorffDist_prod_zero_singleton_le hp_ne (hsub_left p hp₁.2.1 hp₁.2.2)
        have hinf := two_le_infDist_of_snd_zero hp_ne hp₁.2.1.le
          (fun w hw ↦ (hsub_left p hp₁.2.1 hp₁.2.2 w hw).2)
        linarith
  · by_cases hp₂ : p.1 = 1 ∧ 2 < p.2 ∧ p.2 ≤ 21 / 10
    · have hTp : strictBoundaryPopescuMap p =
          Set.Icc (1 + (p.2 - 2) / 2) (7 / 5) ×ˢ ({0} : Set ℝ) := by
        rw [strictBoundaryPopescuMap_apply]
        split_ifs
        rfl
      have hp_ne : (Set.Icc (1 + (p.2 - 2) / 2) (7 / 5) ×ˢ ({0} : Set ℝ)).Nonempty :=
        (isClosedBounded_Icc_prod_singleton_zero (by linarith [hp₂.2.2])).nonempty
      by_cases hq₁ : q.1 = -1 ∧ 2 < q.2 ∧ q.2 ≤ 21 / 10
      · exfalso
        rw [hTp, one_mul] at hpq
        have hdist_qp : dist q p = 2 := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hp₂.1, hq₁.1]
          have h1 : |(-1 : ℝ) - 1| = 2 := by norm_num
          have h2 : |q.2 - p.2| ≤ 2 := abs_le.mpr ⟨by linarith [hp₂.2.1, hp₂.2.2, hq₁.2.1, hq₁.2.2],
            by linarith [hp₂.2.1, hp₂.2.2, hq₁.2.1, hq₁.2.2]⟩
          rw [h1, max_eq_left h2]
        have hinf_gt : 2 + (p.2 - 2) / 2 ≤
            infDist q (Set.Icc (1 + (p.2 - 2) / 2) (7 / 5) ×ˢ ({0} : Set ℝ)) := by
          refine (le_infDist hp_ne).mpr fun w ⟨⟨hw1, _⟩, _⟩ ↦ ?_
          rw [Prod.dist_eq, Real.dist_eq (q.1), hq₁.1]
          have h1 : 2 + (p.2 - 2) / 2 ≤ |-1 - w.1| := by linarith [neg_le_abs (-1 - w.1)]
          exact h1.trans (le_max_left _ _)
        linarith [hp₂.2.1]
      · by_cases hq₂ : q.1 = 1 ∧ 2 < q.2 ∧ q.2 ≤ 21 / 10
        · have hTq : strictBoundaryPopescuMap q =
              Set.Icc (1 + (q.2 - 2) / 2) (7 / 5) ×ˢ ({0} : Set ℝ) := by
            rw [strictBoundaryPopescuMap_apply]
            split_ifs
            rfl
          rw [hTp, hTq]
          have hH := hausdorffDist_Icc_right_prod_le (b := 7 / 5)
            (by linarith [hp₂.2.2] : 1 + (p.2 - 2) / 2 ≤ 7 / 5)
            (by linarith [hq₂.2.2] : 1 + (q.2 - 2) / 2 ≤ 7 / 5)
          have hdiff : |(1 + (p.2 - 2) / 2) - (1 + (q.2 - 2) / 2)| ≤ (1 / 2) * dist p q := by
            have heq : (1 + (p.2 - 2) / 2) - (1 + (q.2 - 2) / 2) = (p.2 - q.2) / 2 := by ring
            rw [heq, abs_div, abs_two, Prod.dist_eq, Real.dist_eq (p.2)]
            linarith [le_max_right (dist p.1 q.1) |p.2 - q.2|]
          linarith [dist_nonneg (x := p) (y := q)]
        · have hTq : strictBoundaryPopescuMap q = ({(0, 0)} : Set (ℝ × ℝ)) := by
            rw [strictBoundaryPopescuMap_apply]
            split_ifs
            rfl
          rw [hTp] at hleft ⊢
          rw [hTq]
          have hH := hausdorffDist_prod_zero_singleton_le hp_ne (hsub_right p hp₂.2.1 hp₂.2.2)
          have hinf := two_le_infDist_of_snd_zero hp_ne hp₂.2.1.le
            (fun w hw ↦ (hsub_right p hp₂.2.1 hp₂.2.2 w hw).2)
          linarith
    · have hTp : strictBoundaryPopescuMap p = ({(0, 0)} : Set (ℝ × ℝ)) := by
        rw [strictBoundaryPopescuMap_apply]
        split_ifs
        rfl
      by_cases hq₁ : q.1 = -1 ∧ 2 < q.2 ∧ q.2 ≤ 21 / 10
      · have hTq : strictBoundaryPopescuMap q =
            Set.Icc (-7 / 5) (-1 - (q.2 - 2) / 2) ×ˢ ({0} : Set ℝ) := by
          rw [strictBoundaryPopescuMap_apply]
          split_ifs
          rfl
        have hq_ne : (Set.Icc (-7 / 5) (-1 - (q.2 - 2) / 2) ×ˢ ({0} : Set ℝ)).Nonempty :=
          (isClosedBounded_Icc_prod_singleton_zero (by linarith [hq₁.2.2])).nonempty
        rw [hTq] at hright ⊢
        rw [hTp, hausdorffDist_comm]
        have hH := hausdorffDist_prod_zero_singleton_le hq_ne (hsub_left q hq₁.2.1 hq₁.2.2)
        have hinf := two_le_infDist_of_snd_zero hq_ne hq₁.2.1.le
          (fun w hw ↦ (hsub_left q hq₁.2.1 hq₁.2.2 w hw).2)
        linarith
      · by_cases hq₂ : q.1 = 1 ∧ 2 < q.2 ∧ q.2 ≤ 21 / 10
        · have hTq : strictBoundaryPopescuMap q =
              Set.Icc (1 + (q.2 - 2) / 2) (7 / 5) ×ˢ ({0} : Set ℝ) := by
            rw [strictBoundaryPopescuMap_apply]
            split_ifs
            rfl
          have hq_ne : (Set.Icc (1 + (q.2 - 2) / 2) (7 / 5) ×ˢ ({0} : Set ℝ)).Nonempty :=
            (isClosedBounded_Icc_prod_singleton_zero (by linarith [hq₂.2.2])).nonempty
          rw [hTq] at hright ⊢
          rw [hTp, hausdorffDist_comm]
          have hH := hausdorffDist_prod_zero_singleton_le hq_ne (hsub_right q hq₂.2.1 hq₂.2.2)
          have hinf := two_le_infDist_of_snd_zero hq_ne hq₂.2.1.le
            (fun w hw ↦ (hsub_right q hq₂.2.1 hq₂.2.2 w hw).2)
          linarith
        · have hTq : strictBoundaryPopescuMap q = ({(0, 0)} : Set (ℝ × ℝ)) := by
            rw [strictBoundaryPopescuMap_apply]
            split_ifs
            rfl
          rw [hTp, hTq, hausdorffDist_self_zero]
          linarith

/-- `Papers.arxiv_2209_03404.strictBoundaryPopescuMap` satisfies the
$\mathcal{CL}(\mathbb{R} \times \mathbb{R})$ Popescu $(1, 4/5)$-contractive condition
`IsClosedPopescuContractiveWith`. -/
theorem isClosedPopescuContractiveWith_strictBoundaryPopescuMap :
    IsClosedPopescuContractiveWith 1 (4 / 5) strictBoundaryPopescuMap :=
  isPopescuContractiveWith_strictBoundaryPopescuMap.toClosed

/-- Strict separation at $s = 1$: for every $s > 1$ and every $r' \in \mathbb{R}$,
`Papers.arxiv_2209_03404.strictBoundaryPopescuMap` is not Popescu $(s, r')$-contractive on
$\mathcal{CB}(\mathbb{R} \times \mathbb{R})$. -/
theorem not_isPopescuContractiveWith_strictBoundaryPopescuMap_of_one_lt {s r' : ℝ} (hs : 1 < s) :
    ¬ IsPopescuContractiveWith s r' strictBoundaryPopescuMap := by
  intro h
  have hr₀ : 0 ≤ r' := h.r_nonneg
  have hr₁ : r' < 1 := h.r_lt_one
  let h₀ : ℝ := 2 + min (1 / 10) (2 * (s - 1))
  have hh₀_gt : 2 < h₀ := by
    have hpos : (0 : ℝ) < min (1 / 10) (2 * (s - 1)) :=
      lt_min (by norm_num) (by linarith)
    dsimp [h₀]
    linarith
  have hh₀_le : h₀ ≤ 21 / 10 := by
    have hle : min (1 / 10) (2 * (s - 1)) ≤ 1 / 10 := min_le_left _ _
    dsimp [h₀]
    linarith
  have hh₀_le_two_s : h₀ ≤ 2 * s := by
    have hle : min (1 / 10) (2 * (s - 1)) ≤ 2 * (s - 1) := min_le_right _ _
    dsimp [h₀]
    linarith
  let x : ℝ × ℝ := (-1, h₀)
  let y : ℝ × ℝ := (1, h₀)
  have hTx : strictBoundaryPopescuMap x =
      Set.Icc (-7 / 5) (-1 - (h₀ - 2) / 2) ×ˢ ({0} : Set ℝ) := by
    rw [strictBoundaryPopescuMap_apply]
    split_ifs with hx₁ hx₂
    · rfl
    · exfalso
      exact hx₁ ⟨rfl, hh₀_gt, hh₀_le⟩
    · exfalso
      exact hx₁ ⟨rfl, hh₀_gt, hh₀_le⟩
  have hTy : strictBoundaryPopescuMap y =
      Set.Icc (1 + (h₀ - 2) / 2) (7 / 5) ×ˢ ({0} : Set ℝ) := by
    rw [strictBoundaryPopescuMap_apply]
    split_ifs with hy₁ hy₂
    · exfalso
      norm_num [y] at hy₁
    · rfl
    · exfalso
      exact hy₂ ⟨rfl, hh₀_gt, hh₀_le⟩
  have hdist_xy : dist x y = 2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp [x, y]
    rw [sub_self, abs_zero]
    norm_num
  have hdist_yx : dist y x = 2 := by rw [dist_comm, hdist_xy]
  let w₀ : ℝ × ℝ := (-1 - (h₀ - 2) / 2, 0)
  let v₀ : ℝ × ℝ := (1 + (h₀ - 2) / 2, 0)
  have hw₀ : w₀ ∈ strictBoundaryPopescuMap x := by
    rw [hTx]
    dsimp [w₀]
    exact ⟨⟨by linarith [hh₀_le], le_rfl⟩, rfl⟩
  have hv₀ : v₀ ∈ strictBoundaryPopescuMap y := by
    rw [hTy]
    dsimp [v₀]
    exact ⟨⟨le_rfl, by linarith [hh₀_le]⟩, rfl⟩
  have hdist_yw₀ : dist y w₀ ≤ h₀ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp [y, w₀]
    rw [sub_zero, abs_of_pos (by linarith [hh₀_gt] : 0 < h₀)]
    refine max_le ?_ le_rfl
    rw [abs_of_pos (by linarith [hh₀_gt] : 0 < 1 - (-1 - (h₀ - 2) / 2))]
    linarith [hh₀_gt]
  have hcond : infDist y (strictBoundaryPopescuMap x) ≤ s * dist y x := by
    calc infDist y (strictBoundaryPopescuMap x)
        ≤ dist y w₀ := infDist_le_dist_of_mem hw₀
      _ ≤ h₀ := hdist_yw₀
      _ ≤ 2 * s := hh₀_le_two_s
      _ = s * dist y x := by rw [hdist_yx]; ring
  have hdist_xw₀ : dist x w₀ ≤ 21 / 10 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp [x, w₀]
    rw [sub_zero, abs_of_pos (by linarith [hh₀_gt] : 0 < h₀)]
    refine max_le ?_ hh₀_le
    rw [show (-1 : ℝ) - (-1 - (h₀ - 2) / 2) = (h₀ - 2) / 2 by ring,
      abs_of_pos (by linarith [hh₀_gt] : 0 < (h₀ - 2) / 2)]
    linarith [hh₀_le]
  have hdist_yv₀ : dist y v₀ ≤ 21 / 10 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp [y, v₀]
    rw [sub_zero, abs_of_pos (by linarith [hh₀_gt] : 0 < h₀)]
    refine max_le ?_ hh₀_le
    rw [show (1 : ℝ) - (1 + (h₀ - 2) / 2) = -((h₀ - 2) / 2) by ring, abs_neg,
      abs_of_pos (by linarith [hh₀_gt] : 0 < (h₀ - 2) / 2)]
    linarith [hh₀_le]
  have hdist_xv₀ : dist x v₀ ≤ 21 / 10 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp [x, v₀]
    rw [sub_zero, abs_of_pos (by linarith [hh₀_gt] : 0 < h₀)]
    refine max_le ?_ hh₀_le
    rw [show (-1 : ℝ) - (1 + (h₀ - 2) / 2) = -(2 + (h₀ - 2) / 2) by ring, abs_neg,
      abs_of_pos (by linarith [hh₀_gt] : 0 < 2 + (h₀ - 2) / 2)]
    linarith [hh₀_gt, hh₀_le]
  have hM_le : multivaluedCiricMax strictBoundaryPopescuMap x y ≤ 21 / 10 := by
    rw [multivaluedCiricMax_le_iff]
    have h1 : infDist x (strictBoundaryPopescuMap x) ≤ 21 / 10 :=
      (infDist_le_dist_of_mem hw₀).trans hdist_xw₀
    have h2 : infDist y (strictBoundaryPopescuMap y) ≤ 21 / 10 :=
      (infDist_le_dist_of_mem hv₀).trans hdist_yv₀
    have h3 : infDist x (strictBoundaryPopescuMap y) ≤ 21 / 10 :=
      (infDist_le_dist_of_mem hv₀).trans hdist_xv₀
    have h4 : infDist y (strictBoundaryPopescuMap x) ≤ 21 / 10 :=
      (infDist_le_dist_of_mem hw₀).trans (hdist_yw₀.trans hh₀_le)
    exact ⟨by linarith [hdist_xy], h1, h2, by linarith⟩
  have hu₀ : ((-7 / 5 : ℝ), (0 : ℝ)) ∈ strictBoundaryPopescuMap x := by
    rw [hTx]
    exact ⟨⟨le_rfl, by linarith [hh₀_le]⟩, rfl⟩
  have hH_ge : 12 / 5 ≤
      hausdorffDist (strictBoundaryPopescuMap x) (strictBoundaryPopescuMap y) := by
    have hdube :=
      (h.isClosedBoundedValued.isClosedBounded x).infDist_le_hausdorffDist_of_mem
        (h.isClosedBoundedValued.isClosedBounded y) hu₀
    refine le_trans ?_ hdube
    rw [hTy]
    have hy_ne : (Set.Icc (1 + (h₀ - 2) / 2) (7 / 5) ×ˢ ({0} : Set ℝ)).Nonempty :=
      (isClosedBounded_Icc_prod_singleton_zero (by linarith [hh₀_le])).nonempty
    refine (le_infDist hy_ne).mpr fun v ⟨⟨hv1, _⟩, _⟩ ↦ ?_
    rw [Prod.dist_eq, Real.dist_eq (-7 / 5 : ℝ)]
    have h1 : 12 / 5 ≤ |-7 / 5 - v.1| := by linarith [neg_le_abs (-7 / 5 - v.1), hh₀_gt]
    exact h1.trans (le_max_left _ _)
  have hcontr := h.hausdorffDist_le_mul hcond
  nlinarith

/-- Strict separation at $s = 1$ on $\mathcal{CL}(\mathbb{R} \times \mathbb{R})$: for every
$s > 1$ and every $r' \in \mathbb{R}$, `Papers.arxiv_2209_03404.strictBoundaryPopescuMap` does not
satisfy `IsClosedPopescuContractiveWith s r'`. -/
theorem not_isClosedPopescuContractiveWith_strictBoundaryPopescuMap_of_one_lt {s r' : ℝ}
    (hs : 1 < s) :
    ¬ IsClosedPopescuContractiveWith s r' strictBoundaryPopescuMap :=
  fun h ↦ not_isPopescuContractiveWith_strictBoundaryPopescuMap_of_one_lt hs
    ((isClosedPopescuContractiveWith_iff_of_cb
      isClosedBoundedValued_strictBoundaryPopescuMap).mp h)

end StrictBoundaryWitness

end Papers.arxiv_2209_03404
