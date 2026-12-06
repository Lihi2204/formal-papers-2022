module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Elena Fernández, Yolanda
   Hinojosa, "Hub Location with Protection under Link Failures", arXiv:2204.03707 (v1),
   https://arxiv.org/abs/2204.03707v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2204_03707.SingleBackupModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arc-Orientation Optimality and Clustered Link Failure Probabilities

Formalizes the variable-reduction optimality condition and the clustered edge failure-probability
reformulation from Section 3.1 (lines 355–386) of
`HLPF_Arxiv.tex` (`arXiv:2204.03707v1`).

## Main declarations

- `Papers.arxiv_2204_03707.preferArc`, `Papers.arxiv_2204_03707.orientArcRouting`,
  `Papers.arxiv_2204_03707.IsHlp1bpInlpFeasible.orient`,
  `Papers.arxiv_2204_03707.IsHlp1bpInlpFeasible.hlp1bpInlpObj_orient_le`,
  `Papers.arxiv_2204_03707.IsHlp1bpInlpFeasible.hlp1bpInlpObj_orient_lt`: Strict tie-breaking
  arc preference, off-diagonal arc-orientation operator, INLP feasibility preservation, monotonic
  expected-cost improvement, and strict improvement when reversing a strictly costlier active arc.
- `Papers.arxiv_2204_03707.exists_optimal_m1_oriented`,
  `Papers.arxiv_2204_03707.exists_optimal_m1_half_arcs`: Repaired optimality theorems for `(M1)`
  eliminating half of all off-diagonal routing and backup-probability variables.
- `Papers.arxiv_2204_03707.prop1LoopNetwork`,
  `Papers.arxiv_2204_03707.prop1LoopNetwork_optimal_uses_loop`,
  `Papers.arxiv_2204_03707.prop1_literal_counterexample_loop`,
  `Papers.arxiv_2204_03707.prop1TieNetwork`,
  `Papers.arxiv_2204_03707.prop1_literal_counterexample_tie`: Genuine discounted-cost hub
  networks refuting the literal `C^r_{kl} ≤ C^r_{lk}` formulation on diagonal loops and on
  equal-cost off-diagonal arcs.
- `Papers.arxiv_2204_03707.IsEdgeClusterPartition`, `Papers.arxiv_2204_03707.arcCluster`,
  `Papers.arxiv_2204_03707.IsClusteredProb`, `Papers.arxiv_2204_03707.IsClusteredXiFeasible`,
  `Papers.arxiv_2204_03707.canonicalClusteredXi`,
  `Papers.arxiv_2204_03707.IsClusteredXiFeasible.eq_canonicalClusteredXi`,
  `Papers.arxiv_2204_03707.clusteredCommodityCost`,
  `Papers.arxiv_2204_03707.clusteredMilpObj`,
  `Papers.arxiv_2204_03707.IsClusteredXiFeasible.clusteredMilpObj_eq_hlp1bpInlpObj`,
  `Papers.arxiv_2204_03707.IsClusteredXiFeasible.eq_xBar_of_unique`,
  `Papers.arxiv_2204_03707.hlp1bpInlpObj_of_uniform_prob`: Clustered failure-probability
  linearization, unique binary determination of `ξ`, objective equivalence, and single-cluster
  (`K = 1`) reduction.

## Source correspondence

- `HLPF_Arxiv.tex` Section 3.1 (lines 355–386): Proposition 3.1 (lines 356–364) and Remark 3.1
  (`Clustered sets of edges`, lines 367–386, constraints `(2)`–`(4)` at lines 375–379). Note that
  in Remark 3.1 line 368, the backup arc `(k, l)` in `ξ^r_{kls}` ranges over all `(k, l) ∈ A` for
  each cluster `s = 1, ..., K`, matching display line 372 and lines 375–379.

## Formalization Notes

- Proposition 3.1 (`HLPF_Arxiv.tex`, lines 356–358) literally asserts the existence of an optimal
  solution to `(HLPLF-1BP)` (`HLPF_Arxiv.tex:350`) satisfying
  `x^r_{lk} = \bar x^r_{lk} = P^r_{lk} = 0` for all `r ∈ R` and `(l, k) ∈ A` with
  `C^r_{kl} ≤ C^r_{lk}`. Because `A` contains loops `(k, k)` where
  `C^r_{kk} ≤ C^r_{kk}` holds trivially, this condition forces `x^r_{kk} = \bar x^r_{kk} = 0` for
  every `k ∈ V`, failing on `prop1LoopNetwork` where every optimal solution uses a loop
  (`prop1_literal_counterexample_loop`). Even when restricted to proper arcs `k ≠ l`, whenever
  `C^r_{kl} = C^r_{lk}` both inequalities hold simultaneously and forbid traversing `{k, l}` in
  either direction, failing on `prop1TieNetwork` (`prop1_literal_counterexample_tie`). Breaking
  ties consistently via a strict linear order (`preferArc`) repairs Proposition 3.1 while
  preserving its proof and variable-halving conclusion (`exists_optimal_m1_oriented`,
  `exists_optimal_m1_half_arcs`).
-/

public section

open Finset

namespace Papers.arxiv_2204_03707

universe u v w

/-! ### Part 1: Arc-orientation optimality reduction -/

section ArcOrientation

variable {V : Type u} {R : Type v}

/-- Strict tie-breaking preference on proper hub arcs `(k, l)`: arc `(k, l)` is preferred over its
reverse `(l, k)` for commodity `r` when it has strictly smaller routing cost, or equal routing
cost with `k < l`. -/
def preferArc [LinearOrder V] (N : HubNetwork V R) (r : R) (k l : V) : Prop :=
  arcRoutingCost N r k l < arcRoutingCost N r l k ∨
    (arcRoutingCost N r k l = arcRoutingCost N r l k ∧ k < l)

lemma preferArc_def [LinearOrder V] (N : HubNetwork V R) (r : R) (k l : V) :
    preferArc N r k l =
      (arcRoutingCost N r k l < arcRoutingCost N r l k ∨
        (arcRoutingCost N r k l = arcRoutingCost N r l k ∧ k < l)) := by
  rw [preferArc]

@[simp, grind =]
lemma preferArc_iff [LinearOrder V] (N : HubNetwork V R) (r : R) (k l : V) :
    preferArc N r k l ↔
      arcRoutingCost N r k l < arcRoutingCost N r l k ∨
        (arcRoutingCost N r k l = arcRoutingCost N r l k ∧ k < l) := by
  rw [preferArc_def]

/-- Arc preference is irreflexive on loops `(k, k)`. -/
theorem not_preferArc_self [LinearOrder V] (N : HubNetwork V R) (r : R) (k : V) :
    ¬ preferArc N r k k := by
  rw [preferArc_iff]
  rintro (hlt | ⟨-, hlt⟩) <;> exact lt_irrefl _ hlt

/-- Arc preference is asymmetric: `(k, l)` and `(l, k)` cannot both be preferred. -/
theorem preferArc_asymm [LinearOrder V] {N : HubNetwork V R} {r : R} {k l : V}
    (h : preferArc N r k l) : ¬ preferArc N r l k := by
  rw [preferArc_iff] at h ⊢
  rintro (hlt' | ⟨heq', hlk⟩)
  · rcases h with hlt | ⟨heq, -⟩
    · exact lt_asymm hlt hlt'
    · exact ne_of_lt hlt' heq.symm
  · rcases h with hlt | ⟨-, hkl⟩
    · exact ne_of_lt hlt heq'.symm
    · exact lt_asymm hkl hlk

theorem preferArc_ne [LinearOrder V] {N : HubNetwork V R} {r : R} {k l : V}
    (h : preferArc N r k l) : k ≠ l := by
  rintro rfl
  exact not_preferArc_self N r k h

/-- Any two distinct vertices `k ≠ l` have one orientation preferred over the other. -/
theorem preferArc_or_symm [LinearOrder V] (N : HubNetwork V R) (r : R) {k l : V} (hkl : k ≠ l) :
    preferArc N r k l ∨ preferArc N r l k := by
  simp only [preferArc_iff]
  rcases lt_trichotomy (arcRoutingCost N r k l) (arcRoutingCost N r l k) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_or_gt_of_ne hkl with hltV | hgtV
    · exact Or.inl (Or.inr ⟨heq, hltV⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hgtV⟩)
  · exact Or.inr (Or.inl hgt)

theorem preferArc_le [LinearOrder V] {N : HubNetwork V R} {r : R} {k l : V}
    (h : preferArc N r k l) : arcRoutingCost N r k l ≤ arcRoutingCost N r l k := by
  rcases (preferArc_iff N r k l).mp h with hlt | ⟨heq, -⟩
  · exact hlt.le
  · exact heq.le

/-- Off-diagonal arc-orientation operator redirecting any flow on a non-preferred proper arc
`(l, k)` onto its preferred opposite `(k, l)` while leaving diagonal loop flows `(k, k)`
unchanged. -/
noncomputable def orientArcRouting [LinearOrder V] (N : HubNetwork V R) (u : R → V → V → ℝ)
    (r : R) (k l : V) : ℝ :=
  if k = l then u r k l
  else @ite ℝ (preferArc N r k l) (Classical.propDecidable _) (u r k l + u r l k) 0

lemma orientArcRouting_def [LinearOrder V] (N : HubNetwork V R) (u : R → V → V → ℝ)
    (r : R) (k l : V) :
    orientArcRouting N u r k l =
      if k = l then u r k l
      else @ite ℝ (preferArc N r k l) (Classical.propDecidable _) (u r k l + u r l k) 0 := by
  rw [orientArcRouting]

@[simp]
lemma orientArcRouting_self [LinearOrder V] (N : HubNetwork V R) (u : R → V → V → ℝ)
    (r : R) (k : V) : orientArcRouting N u r k k = u r k k := by
  rw [orientArcRouting_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

lemma orientArcRouting_of_preferArc [LinearOrder V] {N : HubNetwork V R} (u : R → V → V → ℝ)
    {r : R} {k l : V} (h : preferArc N r k l) :
    orientArcRouting N u r k l = u r k l + u r l k := by
  rw [orientArcRouting_def, ite_eq_right_iff.mpr fun hkl ↦ absurd hkl (preferArc_ne h),
    @ite_eq_left_iff ℝ (preferArc N r k l) (Classical.propDecidable _) _ _ |>.mpr
      fun hn ↦ absurd h hn]

lemma orientArcRouting_of_preferArc_rev [LinearOrder V] {N : HubNetwork V R} (u : R → V → V → ℝ)
    {r : R} {k l : V} (h : preferArc N r k l) :
    orientArcRouting N u r l k = 0 := by
  rw [orientArcRouting_def, ite_eq_right_iff.mpr fun hlk ↦ absurd hlk.symm (preferArc_ne h),
    @ite_eq_right_iff ℝ (preferArc N r l k) (Classical.propDecidable _) _ _ |>.mpr
      fun hp ↦ absurd hp (preferArc_asymm h)]

/-- Whenever `(k, l)` is preferred over `(l, k)`, orienting `x` and `xBar` sets the reverse arc
variables and canonical backup failure probability on `(l, k)` to zero. -/
theorem orientArcRouting_eq_zero_of_preferArc [Fintype V] [DecidableEq V] [LinearOrder V]
    {N : HubNetwork V R} (x xBar : R → V → V → ℝ) {r : R} {k l : V} (h : preferArc N r k l) :
    orientArcRouting N x r l k = 0 ∧
      orientArcRouting N xBar r l k = 0 ∧
      canonicalBackupProb N (orientArcRouting N x) (orientArcRouting N xBar) r l k = 0 := by
  have hx0 := orientArcRouting_of_preferArc_rev x h
  have hxb0 := orientArcRouting_of_preferArc_rev xBar h
  refine ⟨hx0, hxb0, ?_⟩
  rw [canonicalBackupProb_def, hxb0, zero_mul]

private lemma orientArcRouting_add_swap [LinearOrder V] (N : HubNetwork V R) (u : R → V → V → ℝ)
    (r : R) (k l : V) :
    orientArcRouting N u r k l + orientArcRouting N u r l k = u r k l + u r l k := by
  by_cases hkl : k = l
  · subst hkl; simp
  · rcases preferArc_or_symm N r hkl with hp | hp
    · rw [orientArcRouting_of_preferArc u hp, orientArcRouting_of_preferArc_rev u hp, add_zero]
    · rw [orientArcRouting_of_preferArc_rev u hp, orientArcRouting_of_preferArc u hp]; ring

private lemma sum_sym2_orientArcRouting [Fintype V] [LinearOrder V] (N : HubNetwork V R)
    (u : R → V → V → ℝ) (g : Sym2 V → ℝ) (r : R) :
    (∑ k : V, ∑ l : V, g s(k, l) * orientArcRouting N u r k l) =
      ∑ k : V, ∑ l : V, g s(k, l) * u r k l := by
  have hsymm : ∀ v : V → V → ℝ,
      2 * (∑ k : V, ∑ l : V, g s(k, l) * v k l) =
        ∑ k : V, ∑ l : V, g s(k, l) * (v k l + v l k) := fun v ↦ by
    have hswap : (∑ k : V, ∑ l : V, g s(k, l) * v l k) = ∑ k : V, ∑ l : V, g s(k, l) * v k l := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by rw [Sym2.eq_swap]
    calc 2 * (∑ k : V, ∑ l : V, g s(k, l) * v k l)
        = (∑ k : V, ∑ l : V, g s(k, l) * v k l) + ∑ k : V, ∑ l : V, g s(k, l) * v l k := by
            linarith
      _ = ∑ k : V, ∑ l : V, g s(k, l) * (v k l + v l k) := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun k _ ↦ by
              rw [← sum_add_distrib]
              exact sum_congr rfl fun l _ ↦ (mul_add _ _ _).symm
  have h1 := hsymm (orientArcRouting N u r)
  have h2 := hsymm (u r)
  have h3 : (∑ k : V, ∑ l : V, g s(k, l) *
        (orientArcRouting N u r k l + orientArcRouting N u r l k)) =
      ∑ k : V, ∑ l : V, g s(k, l) * (u r k l + u r l k) :=
    sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by rw [orientArcRouting_add_swap]
  linarith

private lemma filter_sum_orientArcRouting [Fintype V] [DecidableEq V] [LinearOrder V]
    (N : HubNetwork V R) (u : R → V → V → ℝ) (r : R) (e₀ : Sym2 V) :
    (∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ e₀),
        N.p s(a.1, a.2) * orientArcRouting N u r a.1 a.2) =
      ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ e₀),
        N.p s(a.1, a.2) * u r a.1 a.2 := by
  let g : Sym2 V → ℝ := fun e ↦ if e ≠ e₀ then N.p e else 0
  have hconv : ∀ v : V → V → ℝ,
      (∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ e₀), N.p s(a.1, a.2) * v a.1 a.2) =
        ∑ k : V, ∑ l : V, g s(k, l) * v k l := fun v ↦ by
    rw [sum_filter, ← Fintype.sum_prod_type']
    refine sum_congr rfl fun a _ ↦ ?_
    dsimp only [g]
    split_ifs <;> simp
  rw [hconv, hconv, sum_sym2_orientArcRouting]

/-- Redirecting off-diagonal arcs toward `preferArc` preserves full `(HLPLF-1BP)` INLP
feasibility. -/
theorem IsHlp1bpInlpFeasible.orient [Fintype V] [DecidableEq V] [LinearOrder V]
    (N : HubNetwork V R) {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlp1bpInlpFeasible x xBar y z) :
    IsHlp1bpInlpFeasible (orientArcRouting N x) (orientArcRouting N xBar) y z := by
  rw [isHlp1bpInlpFeasible_iff_base, isHlp1bpBaseFeasible_iff]
  have hbin : ∀ {u : R → V → V → ℝ},
      (∀ r k l, Optimization.IsBinary (u r k l)) →
      (∀ r k l, k ≠ l → u r k l + u r l k ≤ 1) →
      ∀ r k l, Optimization.IsBinary (orientArcRouting N u r k l) := by
    intro u hubin hule r k l
    by_cases hkl : k = l
    · subst hkl; simpa using hubin r k k
    · rcases preferArc_or_symm N r hkl with hp | hp
      · rw [orientArcRouting_of_preferArc u hp]
        have hsum := hule r k l hkl
        rcases hubin r k l with h1 | h1 <;> rcases hubin r l k with h2 | h2
        · rw [h1, h2, add_zero]; exact Optimization.isBinary_zero
        · rw [h1, h2, zero_add]; exact Optimization.isBinary_one
        · rw [h1, h2, add_zero]; exact Optimization.isBinary_one
        · linarith
      · rw [orientArcRouting_of_preferArc_rev u hp]; exact Optimization.isBinary_zero
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r k l hkl ↦ ?_, fun r k ↦ ?_,
    h.hub_left, fun k l hkl ↦ h.hub_right hkl,
    hbin h.x_binary (fun r k l hkl ↦ by
      linarith [h.edge_nonloop r hkl, (h.xBar_binary r k l).nonneg,
        (h.xBar_binary r l k).nonneg, (h.y_binary s(k, l)).le_one]),
    hbin h.xBar_binary (fun r k l hkl ↦ by
      linarith [h.edge_nonloop r hkl, (h.x_binary r k l).nonneg,
        (h.x_binary r l k).nonneg, (h.y_binary s(k, l)).le_one]),
    h.z_binary, h.y_binary⟩
  · simpa using (sum_sym2_orientArcRouting N x (fun _ ↦ 1) r).trans (by simpa using h.sum_x r)
  · simpa using
      (sum_sym2_orientArcRouting N xBar (fun _ ↦ 1) r).trans (by simpa using h.sum_xBar r)
  · rw [orientArcRouting_add_swap N x r k l, add_assoc,
      orientArcRouting_add_swap N xBar r k l, ← add_assoc]
    exact h.edge_nonloop r hkl
  · simpa using h.edge_loop r k

private lemma pair_cost_orient_le [LinearOrder V] {N : HubNetwork V R} {u : R → V → V → ℝ}
    {r : R} (hu : ∀ k l : V, 0 ≤ u r k l) (k l : V) :
    arcRoutingCost N r k l * orientArcRouting N u r k l +
        arcRoutingCost N r l k * orientArcRouting N u r l k ≤
      arcRoutingCost N r k l * u r k l + arcRoutingCost N r l k * u r l k := by
  by_cases hkl : k = l
  · subst hkl; simp
  · rcases preferArc_or_symm N r hkl with hp | hp
    · rw [orientArcRouting_of_preferArc u hp, orientArcRouting_of_preferArc_rev u hp]
      nlinarith [preferArc_le hp, hu l k]
    · rw [orientArcRouting_of_preferArc_rev u hp, orientArcRouting_of_preferArc u hp]
      nlinarith [preferArc_le hp, hu k l]

private lemma weighted_cost_symm [Fintype V] (N : HubNetwork V R) (w : Sym2 V → ℝ) (r : R)
    (v : V → V → ℝ) :
    2 * (∑ k : V, ∑ l : V, arcRoutingCost N r k l * (w s(k, l) * v k l)) =
      ∑ k : V, ∑ l : V, w s(k, l) *
        (arcRoutingCost N r k l * v k l + arcRoutingCost N r l k * v l k) := by
  have hswap :
      (∑ k : V, ∑ l : V, arcRoutingCost N r l k * (w s(k, l) * v l k)) =
        ∑ k : V, ∑ l : V, arcRoutingCost N r k l * (w s(k, l) * v k l) := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by rw [Sym2.eq_swap]
  calc 2 * (∑ k : V, ∑ l : V, arcRoutingCost N r k l * (w s(k, l) * v k l))
      = (∑ k : V, ∑ l : V, arcRoutingCost N r k l * (w s(k, l) * v k l)) +
          ∑ k : V, ∑ l : V, arcRoutingCost N r l k * (w s(k, l) * v l k) := by linarith
    _ = ∑ k : V, ∑ l : V, w s(k, l) *
          (arcRoutingCost N r k l * v k l + arcRoutingCost N r l k * v l k) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun k _ ↦ by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun l _ ↦ by ring

private lemma weighted_cost_orient_le [Fintype V] [LinearOrder V] {N : HubNetwork V R}
    {u : R → V → V → ℝ} {w : Sym2 V → ℝ} {r : R}
    (hu : ∀ k l : V, 0 ≤ u r k l) (hw : ∀ e : Sym2 V, 0 ≤ w e) :
    (∑ k : V, ∑ l : V, arcRoutingCost N r k l * (w s(k, l) * orientArcRouting N u r k l)) ≤
      ∑ k : V, ∑ l : V, arcRoutingCost N r k l * (w s(k, l) * u r k l) := by
  have hle :
      (∑ k : V, ∑ l : V, w s(k, l) *
          (arcRoutingCost N r k l * orientArcRouting N u r k l +
            arcRoutingCost N r l k * orientArcRouting N u r l k)) ≤
        ∑ k : V, ∑ l : V, w s(k, l) *
          (arcRoutingCost N r k l * u r k l + arcRoutingCost N r l k * u r l k) :=
    sum_le_sum fun k _ ↦ sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left (pair_cost_orient_le hu k l) (hw s(k, l))
  linarith [weighted_cost_symm N w r (orientArcRouting N u r), weighted_cost_symm N w r (u r)]

private lemma backup_orient_le [Fintype V] [DecidableEq V] [LinearOrder V]
    {N : HubNetwork V R} (hp : N.ValidProbs)
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlp1bpInlpFeasible x xBar y z) (r : R) :
    (∑ k : V, ∑ l : V, arcRoutingCost N r k l *
        (orientArcRouting N xBar r k l *
          ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(k, l)),
            N.p s(a.1, a.2) * x r a.1 a.2)) ≤
      ∑ k : V, ∑ l : V, arcRoutingCost N r k l *
        (xBar r k l *
          ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(k, l)),
            N.p s(a.1, a.2) * x r a.1 a.2) := by
  let wBack : Sym2 V → ℝ := fun e ↦
    ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ e), N.p s(a.1, a.2) * x r a.1 a.2
  have hwBack : ∀ e : Sym2 V, 0 ≤ wBack e := fun e ↦
    sum_nonneg fun a _ ↦ mul_nonneg (hp.nonneg _) (h.x_binary r a.1 a.2).nonneg
  have hcomm : ∀ v : V → V → ℝ,
      (∑ k : V, ∑ l : V, arcRoutingCost N r k l * (v k l * wBack s(k, l))) =
        ∑ k : V, ∑ l : V, arcRoutingCost N r k l * (wBack s(k, l) * v k l) := fun v ↦
    sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring
  rw [hcomm (orientArcRouting N xBar r), hcomm (xBar r)]
  exact weighted_cost_orient_le (fun k l ↦ (h.xBar_binary r k l).nonneg) hwBack

/-- Orienting `(x, xBar)` toward `preferArc` never increases the `(HLPLF-1BP)` expected objective
value. -/
theorem IsHlp1bpInlpFeasible.hlp1bpInlpObj_orient_le [Fintype V] [DecidableEq V] [LinearOrder V]
    [Fintype R] {N : HubNetwork V R} (hp : N.ValidProbs)
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlp1bpInlpFeasible x xBar y z) :
    hlp1bpInlpObj N (orientArcRouting N x) (orientArcRouting N xBar) y z ≤
      hlp1bpInlpObj N x xBar y z := by
  rw [hlp1bpInlpObj_def, hlp1bpInlpObj_def]
  refine add_le_add le_rfl (sum_le_sum fun r _ ↦ ?_)
  simp only [mul_add, sum_add_distrib, filter_sum_orientArcRouting]
  exact add_le_add
    (weighted_cost_orient_le (fun k l ↦ (h.x_binary r k l).nonneg) hp.one_sub_nonneg)
    (backup_orient_le hp h r)

/-- If an INLP-feasible solution traverses a proper arc `(l₀, k₀)` (`x r₀ l₀ k₀ = 1`) whose
reverse `(k₀, l₀)` is strictly cheaper (`C^{r₀}_{k₀ l₀} < C^{r₀}_{l₀ k₀}`) on an edge that does
not fail almost surely (`p_{k₀ l₀} < 1`), orienting `(x, xBar)` strictly decreases the expected
cost. -/
theorem IsHlp1bpInlpFeasible.hlp1bpInlpObj_orient_lt [Fintype V] [DecidableEq V] [LinearOrder V]
    [Fintype R] {N : HubNetwork V R} (hp : N.ValidProbs)
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlp1bpInlpFeasible x xBar y z) {r₀ : R} {k₀ l₀ : V}
    (hx1 : x r₀ l₀ k₀ = 1) (hcost : arcRoutingCost N r₀ k₀ l₀ < arcRoutingCost N r₀ l₀ k₀)
    (hp_lt : N.p s(k₀, l₀) < 1) :
    hlp1bpInlpObj N (orientArcRouting N x) (orientArcRouting N xBar) y z <
      hlp1bpInlpObj N x xBar y z := by
  rw [hlp1bpInlpObj_def, hlp1bpInlpObj_def]
  refine add_lt_add_of_le_of_lt le_rfl (sum_lt_sum (fun r _ ↦ ?_) ⟨r₀, mem_univ r₀, ?_⟩)
  · simp only [mul_add, sum_add_distrib, filter_sum_orientArcRouting]
    exact add_le_add
      (weighted_cost_orient_le (fun k l ↦ (h.x_binary r k l).nonneg) hp.one_sub_nonneg)
      (backup_orient_le hp h r)
  · simp only [mul_add, sum_add_distrib, filter_sum_orientArcRouting]
    refine add_lt_add_of_lt_of_le ?_ (backup_orient_le hp h r₀)
    let wOrig : Sym2 V → ℝ := fun e ↦ 1 - N.p e
    have hpref : preferArc N r₀ k₀ l₀ := (preferArc_iff N r₀ k₀ l₀).mpr (Or.inl hcost)
    have hterm_lt :
        wOrig s(k₀, l₀) *
            (arcRoutingCost N r₀ k₀ l₀ * orientArcRouting N x r₀ k₀ l₀ +
              arcRoutingCost N r₀ l₀ k₀ * orientArcRouting N x r₀ l₀ k₀) <
          wOrig s(k₀, l₀) *
            (arcRoutingCost N r₀ k₀ l₀ * x r₀ k₀ l₀ +
              arcRoutingCost N r₀ l₀ k₀ * x r₀ l₀ k₀) := by
      rw [orientArcRouting_of_preferArc x hpref, orientArcRouting_of_preferArc_rev x hpref, hx1]
      have hwpos : 0 < wOrig s(k₀, l₀) := sub_pos.mpr hp_lt
      nlinarith
    have hsum_lt :
        (∑ k : V, ∑ l : V, wOrig s(k, l) *
            (arcRoutingCost N r₀ k l * orientArcRouting N x r₀ k l +
              arcRoutingCost N r₀ l k * orientArcRouting N x r₀ l k)) <
          ∑ k : V, ∑ l : V, wOrig s(k, l) *
            (arcRoutingCost N r₀ k l * x r₀ k l + arcRoutingCost N r₀ l k * x r₀ l k) :=
      sum_lt_sum
        (fun k _ ↦ sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
          (pair_cost_orient_le (fun a b ↦ (h.x_binary r₀ a b).nonneg) k l)
          (hp.one_sub_nonneg s(k, l)))
        ⟨k₀, mem_univ k₀, sum_lt_sum
          (fun l _ ↦ mul_le_mul_of_nonneg_left
            (pair_cost_orient_le (fun a b ↦ (h.x_binary r₀ a b).nonneg) k₀ l)
            (hp.one_sub_nonneg s(k₀, l)))
          ⟨l₀, mem_univ l₀, hterm_lt⟩⟩
    linarith [weighted_cost_symm N wOrig r₀ (orientArcRouting N x r₀),
      weighted_cost_symm N wOrig r₀ (x r₀)]

/-- Whenever the linearized MILP has a feasible solution on a linearly ordered vertex set, it
admits a globally optimal solution in which every reverse arc `(l, k)` of a preferred arc
`(k, l)` has `x r l k = xBar r l k = P r l k = 0`. -/
theorem exists_optimal_m1_oriented [Fintype V] [DecidableEq V] [Nonempty V] [LinearOrder V]
    [Fintype R] {N : HubNetwork V R} (hN : N.NonnegCosts) (hp : N.ValidProbs)
    (hex : ∃ x xBar y z P, IsM1MilpFeasible N x xBar y z P) :
    ∃ x xBar y z P, IsM1MilpFeasible N x xBar y z P ∧
      (∀ x' xBar' y' z' P', IsM1MilpFeasible N x' xBar' y' z' P' →
        m1MilpObj N x y z P ≤ m1MilpObj N x' y' z' P') ∧
      (∀ r : R, ∀ k l : V, preferArc N r k l →
        x r l k = 0 ∧ xBar r l k = 0 ∧ P r l k = 0) := by
  obtain ⟨x₀, xBar₀, y, z, P₀, hfeas₀, hopt₀⟩ := exists_optimal_m1_of_feasible hN hp hex
  let x := orientArcRouting N x₀
  let xBar := orientArcRouting N xBar₀
  let P := canonicalBackupProb N x xBar
  refine ⟨x, xBar, y, z, P, (hfeas₀.toInlp.orient N).canonicalBackupProb_m1Feasible hp,
    fun x' xBar' y' z' P' h' ↦ ?_,
    fun r k l hpref ↦ orientArcRouting_eq_zero_of_preferArc x₀ xBar₀ hpref⟩
  calc m1MilpObj N x y z P
      = hlp1bpInlpObj N x xBar y z := m1MilpObj_canonicalBackupProb N x xBar y z
    _ ≤ hlp1bpInlpObj N x₀ xBar₀ y z := hfeas₀.toInlp.hlp1bpInlpObj_orient_le hp
    _ ≤ m1MilpObj N x₀ y z P₀ := hfeas₀.hlp1bpInlpObj_le hN
    _ ≤ m1MilpObj N x' y' z' P' := hopt₀ x' xBar' y' z' P' h'

/-- Order-free variable-halving optimality theorem: without assuming an external linear order on
`V`, any feasible instance admits a globally optimal solution and a strict tournament orientation
`orient` on distinct vertices that zeroes all strictly costlier reverse arcs, breaks cost ties
along `orient`, and zeroes at least one direction of every proper edge `{k, l}` (`k ≠ l`). -/
theorem exists_optimal_m1_half_arcs [Fintype V] [DecidableEq V] [Nonempty V] [Fintype R]
    {N : HubNetwork V R} (hN : N.NonnegCosts) (hp : N.ValidProbs)
    (hex : ∃ x xBar y z P, IsM1MilpFeasible N x xBar y z P) :
    ∃ (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) (P : R → V → V → ℝ)
      (orient : V → V → Prop),
      IsM1MilpFeasible N x xBar y z P ∧
      (∀ x' xBar' y' z' P', IsM1MilpFeasible N x' xBar' y' z' P' →
        m1MilpObj N x y z P ≤ m1MilpObj N x' y' z' P') ∧
      ((∀ k : V, ¬ orient k k) ∧ ∀ k l : V, k ≠ l → (orient k l ↔ ¬ orient l k)) ∧
      (∀ r : R, ∀ k l : V, arcRoutingCost N r k l < arcRoutingCost N r l k →
        x r l k = 0 ∧ xBar r l k = 0 ∧ P r l k = 0) ∧
      (∀ r : R, ∀ k l : V, orient k l → arcRoutingCost N r k l = arcRoutingCost N r l k →
        x r l k = 0 ∧ xBar r l k = 0 ∧ P r l k = 0) ∧
      (∀ r : R, ∀ k l : V, k ≠ l →
        (x r k l = 0 ∧ xBar r k l = 0 ∧ P r k l = 0) ∨
          (x r l k = 0 ∧ xBar r l k = 0 ∧ P r l k = 0)) := by
  let e := Fintype.equivFin V
  let linV : LinearOrder V := LinearOrder.lift' e e.injective
  obtain ⟨x, xBar, y, z, P, hfeas, hopt, horient⟩ :=
    @exists_optimal_m1_oriented V R _ _ _ linV _ N hN hp hex
  refine ⟨x, xBar, y, z, P, fun k l ↦ e k < e l, hfeas, hopt,
    ⟨fun k ↦ lt_irrefl (e k), fun k l hkl ↦ ?_⟩,
    fun r k l hlt ↦ horient r k l ((@preferArc_iff V R linV N r k l).mpr (Or.inl hlt)),
    fun r k l hokl heq ↦ horient r k l ((@preferArc_iff V R linV N r k l).mpr (Or.inr ⟨heq, hokl⟩)),
    fun r k l hkl ↦ ?_⟩
  · constructor
    · exact lt_asymm
    · intro hnot
      rcases lt_or_gt_of_ne (e.injective.ne hkl) with hlt | hgt
      · exact hlt
      · exact absurd hgt hnot
  · rcases @preferArc_or_symm V R linV N r k l hkl with hp1 | hp2
    · exact Or.inr (horient r k l hp1)
    · exact Or.inl (horient r l k hp2)

end ArcOrientation

/-! ### Part 2: Counterexamples to the literal non-strict orientation claim -/

section Counterexamples

/-- Two-node discounted-cost hub network with zero loop activation costs and inter-hub edge cost
`10`, on which every optimal solution routes solely via loops. -/
noncomputable def prop1LoopNetwork : HubNetwork (Fin 2) Unit :=
  HubNetwork.ofDiscountedCosts (fun _ ↦ 0) (fun e ↦ if e.IsDiag then 0 else 10) (1 / 2)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun i j ↦ if i = j then 0 else 1) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ 1) (fun _ ↦ 1 / 5)

lemma prop1LoopNetwork_def :
    prop1LoopNetwork =
      HubNetwork.ofDiscountedCosts (fun _ ↦ 0) (fun e ↦ if e.IsDiag then 0 else 10) (1 / 2)
        (fun _ ↦ 1) (fun _ ↦ 1) (fun i j ↦ if i = j then 0 else 1) (fun _ ↦ 0) (fun _ ↦ 1)
        (fun _ ↦ 1) (fun _ ↦ 1 / 5) := by
  rw [prop1LoopNetwork]

/-- Nonnegativity of all link, routing, and demand parameters of `prop1LoopNetwork`. -/
theorem prop1LoopNetwork_nonnegCosts : prop1LoopNetwork.NonnegCosts := by
  rw [prop1LoopNetwork_def]
  exact HubNetwork.ofDiscountedCosts_nonnegCosts
    (fun e ↦ by split_ifs <;> norm_num) (by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun i j ↦ by split_ifs <;> norm_num) (fun _ ↦ by norm_num)

/-- Validity of link failure probabilities `p = 1/5 ∈ [0, 1]` on `prop1LoopNetwork`. -/
theorem prop1LoopNetwork_validProbs : prop1LoopNetwork.ValidProbs := by
  rw [HubNetwork.validProbs_iff, prop1LoopNetwork_def]
  intro _
  simp only [HubNetwork.ofDiscountedCosts_p, Set.mem_Icc]
  norm_num

private lemma prop1LoopNetwork_exists_cost_two :
    ∃ x xBar y z P, IsM1MilpFeasible prop1LoopNetwork x xBar y z P ∧
      m1MilpObj prop1LoopNetwork x y z P = 2 := by
  let H : Finset (Fin 2) := {0, 1}
  let E_H : Finset (Sym2 (Fin 2)) := {s(0, 0), s(1, 1)}
  let orig : Unit → Fin 2 × Fin 2 := fun _ ↦ (0, 0)
  let backup : Unit → Fin 2 × Fin 2 := fun _ ↦ (1, 1)
  have hcomb : IsComb1bpFeasible H E_H orig backup := by
    rw [isComb1bpFeasible_iff, isBackbone_iff]
    refine ⟨fun e he k _ ↦ by fin_cases k <;> decide, fun _ ↦ ?_⟩
    simp only [isSingleArcPath_iff, orig, backup, H, E_H]
    decide
  have hinlp := hcomb.to_inlp prop1LoopNetwork
  refine ⟨_, _, _, _, canonicalBackupProb prop1LoopNetwork _ _,
    hinlp.1.canonicalBackupProb_m1Feasible prop1LoopNetwork_validProbs, ?_⟩
  rw [m1MilpObj_canonicalBackupProb, hinlp.2, hlplf1bpCombCost_def, setupCost_def,
    prop1LoopNetwork_def]
  have hH : ∑ k ∈ H, (0 : ℝ) = 0 := by simp
  have hE : ∑ e ∈ E_H, (if e.IsDiag then (0 : ℝ) else 10) = 0 :=
    sum_eq_zero fun e he ↦ by
      simp only [E_H, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> simp
  simp only [HubNetwork.ofDiscountedCosts_f, HubNetwork.ofDiscountedCosts_h, hH, hE, add_zero,
    Fintype.sum_unique, expectedArcCost_def, HubNetwork.ofDiscountedCosts_p, arcRoutingCost_def,
    HubNetwork.ofDiscountedCosts_w, HubNetwork.ofDiscountedCosts_o, HubNetwork.ofDiscountedCosts_d,
    HubNetwork.ofDiscountedCosts_cBar, HubNetwork.ofDiscountedCosts_c, orig, backup]
  norm_num

/-- Feasibility of the linearized model on `prop1LoopNetwork`. -/
theorem prop1LoopNetwork_m1Feasible :
    ∃ x xBar y z P, IsM1MilpFeasible prop1LoopNetwork x xBar y z P := by
  obtain ⟨x, xBar, y, z, P, hfeas, -⟩ := prop1LoopNetwork_exists_cost_two
  exact ⟨x, xBar, y, z, P, hfeas⟩

/-- Every globally optimal solution on `prop1LoopNetwork` leaves the proper edge `{0, 1}`
inactive (`y s(0, 1) = 0`) and routes the commodity's original path across a loop (`x () k k = 1`
for some `k`). -/
theorem prop1LoopNetwork_optimal_uses_loop {x xBar : Unit → Fin 2 → Fin 2 → ℝ}
    {y : Sym2 (Fin 2) → ℝ} {z : Fin 2 → ℝ} {P : Unit → Fin 2 → Fin 2 → ℝ}
    (hfeas : IsM1MilpFeasible prop1LoopNetwork x xBar y z P)
    (hopt : ∀ x' xBar' y' z' P', IsM1MilpFeasible prop1LoopNetwork x' xBar' y' z' P' →
      m1MilpObj prop1LoopNetwork x y z P ≤ m1MilpObj prop1LoopNetwork x' y' z' P') :
    y s(0, 1) = 0 ∧ ∃ k : Fin 2, x () k k = 1 := by
  obtain ⟨x₀, xBar₀, y₀, z₀, P₀, hfeas₀, hcost₀⟩ := prop1LoopNetwork_exists_cost_two
  have hub_le : m1MilpObj prop1LoopNetwork x y z P ≤ 2 :=
    (hopt x₀ xBar₀ y₀ z₀ P₀ hfeas₀).trans_eq hcost₀
  have hf0 : ∑ k : Fin 2, prop1LoopNetwork.f k * z k = 0 := by simp [prop1LoopNetwork_def]
  have hr_nonneg :
      0 ≤ ∑ r : Unit, ∑ k : Fin 2, ∑ l : Fin 2,
        arcRoutingCost prop1LoopNetwork r k l *
          ((1 - prop1LoopNetwork.p s(k, l)) * x r k l + P r k l) :=
    sum_nonneg fun r _ ↦ sum_nonneg fun k _ ↦ sum_nonneg fun l _ ↦
      mul_nonneg (arcRoutingCost_nonneg prop1LoopNetwork_nonnegCosts r k l)
        (add_nonneg
          (mul_nonneg (prop1LoopNetwork_validProbs.one_sub_nonneg _)
            (hfeas.toInlp.x_binary r k l).nonneg)
          (hfeas.prob_nonneg r k l))
  have hh_nonneg : ∀ e : Sym2 (Fin 2), 0 ≤ prop1LoopNetwork.h e * y e := fun e ↦
    mul_nonneg ((prop1LoopNetwork.nonnegCosts_iff.mp prop1LoopNetwork_nonnegCosts).1 e)
      (hfeas.toInlp.y_binary e).nonneg
  have hy01_bound : 10 * y s(0, 1) ≤ m1MilpObj prop1LoopNetwork x y z P := by
    rw [m1MilpObj_def, hf0, zero_add]
    have hsingle := single_le_sum (fun e _ ↦ hh_nonneg e) (mem_univ (s(0, 1) : Sym2 (Fin 2)))
    have hh01 : prop1LoopNetwork.h s(0, 1) = 10 := by simp [prop1LoopNetwork_def]
    rw [hh01] at hsingle
    linarith
  have hy01 : y s(0, 1) = 0 :=
    (hfeas.toInlp.y_binary s(0, 1)).eq_zero_of_ne_one fun h1 ↦ by linarith
  refine ⟨hy01, ?_⟩
  have hnonloop := hfeas.toInlp.edge_nonloop () (by decide : (0 : Fin 2) ≠ 1)
  have hx01 : x () 0 1 = 0 := by
    linarith [hy01, (hfeas.toInlp.x_binary () 0 1).nonneg, (hfeas.toInlp.x_binary () 1 0).nonneg,
      (hfeas.toInlp.xBar_binary () 0 1).nonneg, (hfeas.toInlp.xBar_binary () 1 0).nonneg]
  have hx10 : x () 1 0 = 0 := by
    linarith [hy01, (hfeas.toInlp.x_binary () 0 1).nonneg, (hfeas.toInlp.x_binary () 1 0).nonneg,
      (hfeas.toInlp.xBar_binary () 0 1).nonneg, (hfeas.toInlp.xBar_binary () 1 0).nonneg]
  have hsum := hfeas.toInlp.sum_x ()
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
  rcases hfeas.toInlp.x_binary () 0 0 with h00 | h00
  · exact ⟨1, by linarith⟩
  · exact ⟨0, h00⟩

/-- Counterexample to the literal non-strict arc-elimination claim on `prop1LoopNetwork`:
imposing `x r l k = xBar r l k = P r l k = 0` for all `k, l` with `C^r_{kl} ≤ C^r_{lk}` rules out
all loops `(k, k)` and admits no optimal solution. -/
theorem prop1_literal_counterexample_loop :
    ¬ ∃ x xBar y z P, IsM1MilpFeasible prop1LoopNetwork x xBar y z P ∧
      (∀ x' xBar' y' z' P', IsM1MilpFeasible prop1LoopNetwork x' xBar' y' z' P' →
        m1MilpObj prop1LoopNetwork x y z P ≤ m1MilpObj prop1LoopNetwork x' y' z' P') ∧
      (∀ r k l, arcRoutingCost prop1LoopNetwork r k l ≤ arcRoutingCost prop1LoopNetwork r l k →
        x r l k = 0 ∧ xBar r l k = 0 ∧ P r l k = 0) := by
  rintro ⟨x, xBar, y, z, P, hfeas, hopt, hlit⟩
  obtain ⟨-, k, hxk⟩ := prop1LoopNetwork_optimal_uses_loop hfeas hopt
  have hzero := (hlit () k k le_rfl).1
  linarith

/-- Three-node discounted-cost hub network with symmetric routing costs between hubs `0` and `1`
and prohibitive set-up cost `100` outside `{s(0, 0), s(0, 1)}`. -/
noncomputable def prop1TieNetwork : HubNetwork (Fin 3) Unit :=
  HubNetwork.ofDiscountedCosts (fun k ↦ if k = 2 then 100 else 0)
    (fun e ↦ if e = s(0, 0) ∨ e = s(0, 1) then 0 else 100) (1 / 2) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun i j ↦ if i = j then 0 else 1) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1 / 5)

lemma prop1TieNetwork_def :
    prop1TieNetwork =
      HubNetwork.ofDiscountedCosts (fun k ↦ if k = 2 then 100 else 0)
        (fun e ↦ if e = s(0, 0) ∨ e = s(0, 1) then 0 else 100) (1 / 2) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun i j ↦ if i = j then 0 else 1) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 1)
        (fun _ ↦ 1 / 5) := by
  rw [prop1TieNetwork]

/-- Nonnegativity of all link, routing, and demand parameters of `prop1TieNetwork`. -/
theorem prop1TieNetwork_nonnegCosts : prop1TieNetwork.NonnegCosts := by
  rw [prop1TieNetwork_def]
  exact HubNetwork.ofDiscountedCosts_nonnegCosts
    (fun e ↦ by split_ifs <;> norm_num) (by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun i j ↦ by split_ifs <;> norm_num) (fun _ ↦ by norm_num)

/-- Validity of link failure probabilities `p = 1/5 ∈ [0, 1]` on `prop1TieNetwork`. -/
theorem prop1TieNetwork_validProbs : prop1TieNetwork.ValidProbs := by
  rw [HubNetwork.validProbs_iff, prop1TieNetwork_def]
  intro _
  simp only [HubNetwork.ofDiscountedCosts_p, Set.mem_Icc]
  norm_num

private lemma prop1TieNetwork_exists_cost_bound :
    ∃ x xBar y z P, IsM1MilpFeasible prop1TieNetwork x xBar y z P ∧
      m1MilpObj prop1TieNetwork x y z P = 31 / 10 := by
  let H : Finset (Fin 3) := {0, 1}
  let E_H : Finset (Sym2 (Fin 3)) := {s(0, 0), s(0, 1)}
  let orig : Unit → Fin 3 × Fin 3 := fun _ ↦ (0, 0)
  let backup : Unit → Fin 3 × Fin 3 := fun _ ↦ (0, 1)
  have hcomb : IsComb1bpFeasible H E_H orig backup := by
    rw [isComb1bpFeasible_iff, isBackbone_iff]
    refine ⟨fun e he k hk ↦ ?_, fun _ ↦ ?_⟩
    · simp only [E_H, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> simp only [Sym2.mem_iff] at hk <;>
        rcases hk with rfl | rfl <;> decide
    · simp only [isSingleArcPath_iff, orig, backup, H, E_H]
      decide
  have hinlp := hcomb.to_inlp prop1TieNetwork
  refine ⟨_, _, _, _, canonicalBackupProb prop1TieNetwork _ _,
    hinlp.1.canonicalBackupProb_m1Feasible prop1TieNetwork_validProbs, ?_⟩
  rw [m1MilpObj_canonicalBackupProb, hinlp.2, hlplf1bpCombCost_def, setupCost_def,
    prop1TieNetwork_def]
  have hH : ∑ k ∈ H, (if k = (2 : Fin 3) then (100 : ℝ) else 0) = 0 :=
    sum_eq_zero fun k hk ↦ by
      simp only [H, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp
  have hE : ∑ e ∈ E_H, (if e = s(0, 0) ∨ e = s(0, 1) then (0 : ℝ) else 100) = 0 :=
    sum_eq_zero fun e he ↦ by
      simp only [E_H, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> simp
  simp only [HubNetwork.ofDiscountedCosts_f, HubNetwork.ofDiscountedCosts_h, hH, hE, add_zero,
    Fintype.sum_unique, expectedArcCost_def, HubNetwork.ofDiscountedCosts_p, arcRoutingCost_def,
    HubNetwork.ofDiscountedCosts_w, HubNetwork.ofDiscountedCosts_o, HubNetwork.ofDiscountedCosts_d,
    HubNetwork.ofDiscountedCosts_cBar, HubNetwork.ofDiscountedCosts_c, orig, backup]
  norm_num

/-- Feasibility of the linearized model on `prop1TieNetwork`. -/
theorem prop1TieNetwork_m1Feasible :
    ∃ x xBar y z P, IsM1MilpFeasible prop1TieNetwork x xBar y z P := by
  obtain ⟨x, xBar, y, z, P, hfeas, -⟩ := prop1TieNetwork_exists_cost_bound
  exact ⟨x, xBar, y, z, P, hfeas⟩

/-- Off-diagonal counterexample to the literal non-strict arc-elimination claim on
`prop1TieNetwork`: even when restricted to proper arcs `k ≠ l`, equal opposite routing costs
`C^r_{01} = C^r_{10} = 7/2` force both directions of `{0, 1}` to zero, leaving no optimal
solution. -/
theorem prop1_literal_counterexample_tie :
    ¬ ∃ x xBar y z P, IsM1MilpFeasible prop1TieNetwork x xBar y z P ∧
      (∀ x' xBar' y' z' P', IsM1MilpFeasible prop1TieNetwork x' xBar' y' z' P' →
        m1MilpObj prop1TieNetwork x y z P ≤ m1MilpObj prop1TieNetwork x' y' z' P') ∧
      (∀ r k l, k ≠ l →
        arcRoutingCost prop1TieNetwork r k l ≤ arcRoutingCost prop1TieNetwork r l k →
          x r l k = 0 ∧ xBar r l k = 0 ∧ P r l k = 0) := by
  rintro ⟨x, xBar, y, z, P, hfeas, hopt, hlit⟩
  obtain ⟨x₀, xBar₀, y₀, z₀, P₀, hfeas₀, hcost₀⟩ := prop1TieNetwork_exists_cost_bound
  have hub_le : m1MilpObj prop1TieNetwork x y z P ≤ 31 / 10 :=
    (hopt x₀ xBar₀ y₀ z₀ P₀ hfeas₀).trans_eq hcost₀
  have hf_nonneg : 0 ≤ ∑ k : Fin 3, prop1TieNetwork.f k * z k :=
    sum_nonneg fun k _ ↦ mul_nonneg (by rw [prop1TieNetwork_def]; simp; split_ifs <;> norm_num)
      (hfeas.toInlp.z_binary k).nonneg
  have hr_nonneg :
      0 ≤ ∑ r : Unit, ∑ k : Fin 3, ∑ l : Fin 3,
        arcRoutingCost prop1TieNetwork r k l *
          ((1 - prop1TieNetwork.p s(k, l)) * x r k l + P r k l) :=
    sum_nonneg fun r _ ↦ sum_nonneg fun k _ ↦ sum_nonneg fun l _ ↦
      mul_nonneg (arcRoutingCost_nonneg prop1TieNetwork_nonnegCosts r k l)
        (add_nonneg
          (mul_nonneg (prop1TieNetwork_validProbs.one_sub_nonneg _)
            (hfeas.toInlp.x_binary r k l).nonneg)
          (hfeas.prob_nonneg r k l))
  have hh_nonneg : ∀ e : Sym2 (Fin 3), 0 ≤ prop1TieNetwork.h e * y e := fun e ↦
    mul_nonneg ((prop1TieNetwork.nonnegCosts_iff.mp prop1TieNetwork_nonnegCosts).1 e)
      (hfeas.toInlp.y_binary e).nonneg
  have hy_zero : ∀ e : Sym2 (Fin 3), e ≠ s(0, 0) → e ≠ s(0, 1) → y e = 0 := fun e he00 he01 ↦ by
    have hsingle := single_le_sum (fun e' _ ↦ hh_nonneg e') (mem_univ e)
    have hhe : prop1TieNetwork.h e = 100 := by simp [prop1TieNetwork_def, he00, he01]
    rw [hhe] at hsingle
    have h100 : 100 * y e ≤ m1MilpObj prop1TieNetwork x y z P := by
      rw [m1MilpObj_def]; linarith
    exact (hfeas.toInlp.y_binary e).eq_zero_of_ne_one fun h1 ↦ by linarith
  have htie : arcRoutingCost prop1TieNetwork () 0 1 = arcRoutingCost prop1TieNetwork () 1 0 := by
    simp only [arcRoutingCost_def, prop1TieNetwork_def, HubNetwork.ofDiscountedCosts_w,
      HubNetwork.ofDiscountedCosts_o, HubNetwork.ofDiscountedCosts_d,
      HubNetwork.ofDiscountedCosts_cBar, HubNetwork.ofDiscountedCosts_c]
    norm_num
  obtain ⟨hx10, hxb10, -⟩ := hlit () 0 1 (by decide) htie.le
  obtain ⟨hx01, hxb01, -⟩ := hlit () 1 0 (by decide) htie.symm.le
  have hall_zero : ∀ k l : Fin 3, (k, l) ≠ (0, 0) → x () k l = 0 ∧ xBar () k l = 0 := by
    intro k l hne
    by_cases he : s(k, l) = s(0, 0) ∨ s(k, l) = s(0, 1)
    · rcases he with he00 | he01
      · rcases Sym2.eq_iff.mp he00 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hne
      · rcases Sym2.eq_iff.mp he01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hx01, hxb01⟩
        · exact ⟨hx10, hxb10⟩
    · push Not at he
      have hy0 := hy_zero s(k, l) he.1 he.2
      by_cases hkl : k = l
      · subst hkl
        have hloop := hfeas.toInlp.edge_loop () k
        exact ⟨by linarith [(hfeas.toInlp.x_binary () k k).nonneg,
            (hfeas.toInlp.xBar_binary () k k).nonneg],
          by linarith [(hfeas.toInlp.x_binary () k k).nonneg,
            (hfeas.toInlp.xBar_binary () k k).nonneg]⟩
      · have hnl := hfeas.toInlp.edge_nonloop () hkl
        exact ⟨by linarith [(hfeas.toInlp.x_binary () k l).nonneg,
            (hfeas.toInlp.x_binary () l k).nonneg,
            (hfeas.toInlp.xBar_binary () k l).nonneg,
            (hfeas.toInlp.xBar_binary () l k).nonneg],
          by linarith [(hfeas.toInlp.x_binary () k l).nonneg,
            (hfeas.toInlp.x_binary () l k).nonneg,
            (hfeas.toInlp.xBar_binary () k l).nonneg,
            (hfeas.toInlp.xBar_binary () l k).nonneg]⟩
  have hx00 : x () 0 0 = 1 := by
    have hsum := hfeas.toInlp.sum_x ()
    rw [← Fintype.sum_prod_type', Fintype.sum_eq_single (0, 0)
      (fun p hp ↦ (hall_zero p.1 p.2 hp).1)] at hsum
    exact hsum
  have hxb00 : xBar () 0 0 = 1 := by
    have hsum := hfeas.toInlp.sum_xBar ()
    rw [← Fintype.sum_prod_type', Fintype.sum_eq_single (0, 0)
      (fun p hp ↦ (hall_zero p.1 p.2 hp).2)] at hsum
    exact hsum
  linarith [hfeas.toInlp.edge_loop () 0, (hfeas.toInlp.y_binary s(0, 0)).le_one]

end Counterexamples

/-! ### Part 3: Clustered sets of edges and failure-probability linearization -/

section ClusteredEdges

variable {V : Type u} {R : Type v} {S : Type w}

/-- A family `E_cluster : S → Finset (Sym2 V)` partitions the complete loop-enabled edge set
`Sym2 V` into pairwise disjoint edge clusters. -/
def IsEdgeClusterPartition (E_cluster : S → Finset (Sym2 V)) : Prop :=
  (Pairwise fun s₁ s₂ ↦ Disjoint (E_cluster s₁) (E_cluster s₂)) ∧
    ∀ e : Sym2 V, ∃ s : S, e ∈ E_cluster s

lemma isEdgeClusterPartition_def (E_cluster : S → Finset (Sym2 V)) :
    IsEdgeClusterPartition E_cluster =
      ((Pairwise fun s₁ s₂ ↦ Disjoint (E_cluster s₁) (E_cluster s₂)) ∧
        ∀ e : Sym2 V, ∃ s : S, e ∈ E_cluster s) := by
  rw [IsEdgeClusterPartition]

@[simp, grind =]
lemma isEdgeClusterPartition_iff (E_cluster : S → Finset (Sym2 V)) :
    IsEdgeClusterPartition E_cluster ↔
      (Pairwise fun s₁ s₂ ↦ Disjoint (E_cluster s₁) (E_cluster s₂)) ∧
        ∀ e : Sym2 V, ∃ s : S, e ∈ E_cluster s := by
  rw [isEdgeClusterPartition_def]

/-- Every edge `e : Sym2 V` belongs to a unique cluster under `IsEdgeClusterPartition`. -/
theorem IsEdgeClusterPartition.existsUnique_mem {E_cluster : S → Finset (Sym2 V)}
    (h : IsEdgeClusterPartition E_cluster) (e : Sym2 V) :
    ∃! s : S, e ∈ E_cluster s := by
  rcases (isEdgeClusterPartition_iff E_cluster).mp h with ⟨hdisj, hex⟩
  obtain ⟨s, hs⟩ := hex e
  refine ⟨s, hs, fun s' hs' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hne) hs' hs

/-- Directed arc cluster `A_s = {(k, l) ∈ V × V | {k, l} ∈ E_s}` induced by edge cluster `E_s`. -/
def arcCluster [Fintype V] [DecidableEq V] (E_cluster : S → Finset (Sym2 V)) (s : S) :
    Finset (V × V) :=
  univ.filter fun a ↦ s(a.1, a.2) ∈ E_cluster s

lemma arcCluster_def [Fintype V] [DecidableEq V] (E_cluster : S → Finset (Sym2 V)) (s : S) :
    arcCluster E_cluster s = univ.filter fun a ↦ s(a.1, a.2) ∈ E_cluster s := by
  rw [arcCluster]

@[simp, grind =]
lemma mem_arcCluster [Fintype V] [DecidableEq V] (E_cluster : S → Finset (Sym2 V)) (s : S)
    (a : V × V) : a ∈ arcCluster E_cluster s ↔ s(a.1, a.2) ∈ E_cluster s := by
  rw [arcCluster_def, mem_filter]
  simp

private lemma sum_arcCluster_eq [Fintype V] [DecidableEq V] [Fintype S]
    {E_cluster : S → Finset (Sym2 V)} (hpart : IsEdgeClusterPartition E_cluster)
    (f : V × V → ℝ) :
    (∑ s : S, ∑ a ∈ arcCluster E_cluster s, f a) = ∑ a : V × V, f a := by
  rcases (isEdgeClusterPartition_iff E_cluster).mp hpart with ⟨hdisj, hex⟩
  have hpdisj :
      Set.PairwiseDisjoint (↑(univ : Finset S)) (arcCluster E_cluster) := fun s₁ _ s₂ _ hne ↦
    Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦
      Finset.disjoint_left.mp (hdisj hne) ((mem_arcCluster E_cluster s₁ a).mp ha₁)
        ((mem_arcCluster E_cluster s₂ a).mp ha₂)
  have hbi : univ.biUnion (arcCluster E_cluster) = (univ : Finset (V × V)) := by
    ext a
    simp only [mem_biUnion, mem_univ, true_and, mem_arcCluster, iff_true]
    exact hex s(a.1, a.2)
  rw [← sum_biUnion hpdisj, hbi]

/-- Clustered failure-probability hypothesis: each cluster `s` has a common failure probability
`ρ s ∈ [0, 1]` shared by all edges `e ∈ E_cluster s`. -/
def IsClusteredProb (N : HubNetwork V R) (E_cluster : S → Finset (Sym2 V)) (ρ : S → ℝ) : Prop :=
  (∀ s : S, ρ s ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ s : S, ∀ e ∈ E_cluster s, N.p e = ρ s

lemma isClusteredProb_def (N : HubNetwork V R) (E_cluster : S → Finset (Sym2 V)) (ρ : S → ℝ) :
    IsClusteredProb N E_cluster ρ =
      ((∀ s : S, ρ s ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ s : S, ∀ e ∈ E_cluster s, N.p e = ρ s) := by
  rw [IsClusteredProb]

@[simp, grind =]
lemma isClusteredProb_iff (N : HubNetwork V R) (E_cluster : S → Finset (Sym2 V)) (ρ : S → ℝ) :
    IsClusteredProb N E_cluster ρ ↔
      (∀ s : S, ρ s ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ s : S, ∀ e ∈ E_cluster s, N.p e = ρ s := by
  rw [isClusteredProb_def]

/-- Clustered probabilities in `[0, 1]` over an edge partition imply `N.ValidProbs`. -/
theorem IsClusteredProb.validProbs {N : HubNetwork V R} {E_cluster : S → Finset (Sym2 V)}
    {ρ : S → ℝ} (hprob : IsClusteredProb N E_cluster ρ)
    (hpart : IsEdgeClusterPartition E_cluster) : N.ValidProbs := by
  rcases (isClusteredProb_iff N E_cluster ρ).mp hprob with ⟨hIcc, heq⟩
  rcases (isEdgeClusterPartition_iff E_cluster).mp hpart with ⟨-, hex⟩
  rw [N.validProbs_iff]
  intro e
  obtain ⟨s, hs⟩ := hex e
  rw [heq s e hs]
  exact hIcc s

/-- Linearization constraints determining the clustered backup indicators `ξ r k l s`. -/
def IsClusteredXiFeasible [Fintype V] [DecidableEq V] [Fintype S]
    (E_cluster : S → Finset (Sym2 V)) (x xBar : R → V → V → ℝ)
    (ξ : R → V → V → S → ℝ) : Prop :=
  (∀ r : R, ∀ k l : V, ∀ s : S,
    (∑ a ∈ arcCluster E_cluster s, x r a.1 a.2) + (xBar r k l - 1) ≤ ξ r k l s) ∧
  (∀ r : R, ∀ k l : V, ∑ s : S, ξ r k l s = xBar r k l) ∧
  (∀ r : R, ∀ k l : V, ∀ s : S, 0 ≤ ξ r k l s)

lemma isClusteredXiFeasible_def [Fintype V] [DecidableEq V] [Fintype S]
    (E_cluster : S → Finset (Sym2 V)) (x xBar : R → V → V → ℝ) (ξ : R → V → V → S → ℝ) :
    IsClusteredXiFeasible E_cluster x xBar ξ =
      ((∀ r : R, ∀ k l : V, ∀ s : S,
          (∑ a ∈ arcCluster E_cluster s, x r a.1 a.2) + (xBar r k l - 1) ≤ ξ r k l s) ∧
        (∀ r : R, ∀ k l : V, ∑ s : S, ξ r k l s = xBar r k l) ∧
        (∀ r : R, ∀ k l : V, ∀ s : S, 0 ≤ ξ r k l s)) := by
  rw [IsClusteredXiFeasible]

@[simp, grind =]
lemma isClusteredXiFeasible_iff [Fintype V] [DecidableEq V] [Fintype S]
    (E_cluster : S → Finset (Sym2 V)) (x xBar : R → V → V → ℝ) (ξ : R → V → V → S → ℝ) :
    IsClusteredXiFeasible E_cluster x xBar ξ ↔
      (∀ r : R, ∀ k l : V, ∀ s : S,
        (∑ a ∈ arcCluster E_cluster s, x r a.1 a.2) + (xBar r k l - 1) ≤ ξ r k l s) ∧
      (∀ r : R, ∀ k l : V, ∑ s : S, ξ r k l s = xBar r k l) ∧
      (∀ r : R, ∀ k l : V, ∀ s : S, 0 ≤ ξ r k l s) := by
  rw [isClusteredXiFeasible_def]

/-- Canonical bilinear expression for the clustered backup indicator `ξ^r_{kls}`, equal to the
product of `xBar r k l` and the total original-route indicator mass in `arcCluster E_cluster s`. -/
def canonicalClusteredXi [Fintype V] [DecidableEq V] (E_cluster : S → Finset (Sym2 V))
    (x xBar : R → V → V → ℝ) (r : R) (k l : V) (s : S) : ℝ :=
  xBar r k l * ∑ a ∈ arcCluster E_cluster s, x r a.1 a.2

lemma canonicalClusteredXi_def [Fintype V] [DecidableEq V] (E_cluster : S → Finset (Sym2 V))
    (x xBar : R → V → V → ℝ) (r : R) (k l : V) (s : S) :
    canonicalClusteredXi E_cluster x xBar r k l s =
      xBar r k l * ∑ a ∈ arcCluster E_cluster s, x r a.1 a.2 := by
  rw [canonicalClusteredXi]

private lemma sum_arcCluster_x_binary [Fintype V] [DecidableEq V]
    (E_cluster : S → Finset (Sym2 V)) {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (hinlp : IsHlp1bpInlpFeasible x xBar y z) (r : R) (s : S) :
    Optimization.IsBinary (∑ a ∈ arcCluster E_cluster s, x r a.1 a.2) ∧
      ((∑ a ∈ arcCluster E_cluster s, x r a.1 a.2) = 1 ↔
        ∃ a ∈ arcCluster E_cluster s, x r a.1 a.2 = 1) := by
  have hle1 : (∑ a ∈ arcCluster E_cluster s, x r a.1 a.2) ≤ 1 := by
    calc ∑ a ∈ arcCluster E_cluster s, x r a.1 a.2
        ≤ ∑ a : V × V, x r a.1 a.2 :=
          sum_le_univ_sum_of_nonneg fun a ↦ (hinlp.x_binary r a.1 a.2).nonneg
      _ = ∑ k : V, ∑ l : V, x r k l := Fintype.sum_prod_type' _
      _ = 1 := hinlp.sum_x r
  by_cases hex : ∃ a ∈ arcCluster E_cluster s, x r a.1 a.2 = 1
  · obtain ⟨a₀, ha₀, hx1⟩ := hex
    have hge1 : 1 ≤ ∑ a ∈ arcCluster E_cluster s, x r a.1 a.2 :=
      hx1 ▸ single_le_sum (fun a _ ↦ (hinlp.x_binary r a.1 a.2).nonneg) ha₀
    have heq1 : (∑ a ∈ arcCluster E_cluster s, x r a.1 a.2) = 1 := le_antisymm hle1 hge1
    rw [heq1]
    exact ⟨Optimization.isBinary_one, ⟨fun _ ↦ ⟨a₀, ha₀, hx1⟩, fun _ ↦ rfl⟩⟩
  · push Not at hex
    have heq0 : (∑ a ∈ arcCluster E_cluster s, x r a.1 a.2) = 0 :=
      sum_eq_zero fun a ha ↦ (hinlp.x_binary r a.1 a.2).eq_zero_of_ne_one (hex a ha)
    rw [heq0]
    refine ⟨Optimization.isBinary_zero, ⟨by norm_num, ?_⟩⟩
    rintro ⟨a, ha, hx1⟩
    exact absurd hx1 (hex a ha)

/-- For any INLP-feasible routing `(x, xBar, y, z)` and edge partition `E_cluster`,
`canonicalClusteredXi` satisfies all clustered linearization constraints. -/
theorem IsHlp1bpInlpFeasible.canonicalClusteredXi_feasible [Fintype V] [DecidableEq V] [Fintype S]
    {E_cluster : S → Finset (Sym2 V)} (hpart : IsEdgeClusterPartition E_cluster)
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (hinlp : IsHlp1bpInlpFeasible x xBar y z) :
    IsClusteredXiFeasible E_cluster x xBar (canonicalClusteredXi E_cluster x xBar) := by
  rw [isClusteredXiFeasible_iff]
  refine ⟨fun r k l s ↦ ?_, fun r k l ↦ ?_, fun r k l s ↦ ?_⟩
  · rw [canonicalClusteredXi_def]
    have hle1 := (sum_arcCluster_x_binary E_cluster hinlp r s).1.le_one
    rcases hinlp.xBar_binary r k l with h0 | h1
    · rw [h0, zero_mul]; linarith
    · rw [h1]; linarith
  · simp only [canonicalClusteredXi_def, ← mul_sum]
    rw [sum_arcCluster_eq hpart, Fintype.sum_prod_type', hinlp.sum_x r, mul_one]
  · rw [canonicalClusteredXi_def]
    exact mul_nonneg (hinlp.xBar_binary r k l).nonneg
      (sum_nonneg fun a _ ↦ (hinlp.x_binary r a.1 a.2).nonneg)

/-- Under `IsEdgeClusterPartition` and INLP feasibility, the linear constraints
`IsClusteredXiFeasible` uniquely determine `ξ = canonicalClusteredXi E_cluster x xBar` without
requiring an explicit integrality constraint on `ξ`. -/
theorem IsClusteredXiFeasible.eq_canonicalClusteredXi [Fintype V] [DecidableEq V] [Fintype S]
    {E_cluster : S → Finset (Sym2 V)} (hpart : IsEdgeClusterPartition E_cluster)
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (hinlp : IsHlp1bpInlpFeasible x xBar y z)
    {ξ : R → V → V → S → ℝ} (hxi : IsClusteredXiFeasible E_cluster x xBar ξ) :
    ξ = canonicalClusteredXi E_cluster x xBar := by
  rcases (isClusteredXiFeasible_iff E_cluster x xBar ξ).mp hxi with ⟨hlow, hsum, hnn⟩
  funext r k l s
  rw [canonicalClusteredXi_def]
  rcases hinlp.xBar_binary r k l with h0 | h1
  · have hsum0 : ∑ s' : S, ξ r k l s' = 0 := (hsum r k l).trans h0
    have hxi0 : ξ r k l s = 0 :=
      (sum_eq_zero_iff_of_nonneg fun s' _ ↦ hnn r k l s').mp hsum0 s (mem_univ s)
    rw [hxi0, h0, zero_mul]
  · rw [h1, one_mul]
    have hle : ∀ s' : S, (∑ a ∈ arcCluster E_cluster s', x r a.1 a.2) ≤ ξ r k l s' := fun s' ↦ by
      linarith [hlow r k l s']
    by_contra hne
    have hlt : (∑ a ∈ arcCluster E_cluster s, x r a.1 a.2) < ξ r k l s :=
      lt_of_le_of_ne (hle s) (Ne.symm hne)
    have hsum_lt :
        (∑ s' : S, ∑ a ∈ arcCluster E_cluster s', x r a.1 a.2) < ∑ s' : S, ξ r k l s' :=
      sum_lt_sum (fun s' _ ↦ hle s') ⟨s, mem_univ s, hlt⟩
    rw [sum_arcCluster_eq hpart, Fintype.sum_prod_type', hinlp.sum_x r, hsum r k l, h1] at hsum_lt
    exact lt_irrefl 1 hsum_lt

/-- Every `ξ` satisfying `IsClusteredXiFeasible` is automatically binary and equals `1` if and
only if the backup route uses `(k, l)` and the original route uses some arc in `arcCluster s`. -/
theorem IsClusteredXiFeasible.isBinary [Fintype V] [DecidableEq V] [Fintype S]
    {E_cluster : S → Finset (Sym2 V)} (hpart : IsEdgeClusterPartition E_cluster)
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (hinlp : IsHlp1bpInlpFeasible x xBar y z)
    {ξ : R → V → V → S → ℝ} (hxi : IsClusteredXiFeasible E_cluster x xBar ξ)
    (r : R) (k l : V) (s : S) :
    Optimization.IsBinary (ξ r k l s) ∧
      (ξ r k l s = 1 ↔ xBar r k l = 1 ∧ ∃ a ∈ arcCluster E_cluster s, x r a.1 a.2 = 1) := by
  rw [hxi.eq_canonicalClusteredXi hpart hinlp, canonicalClusteredXi_def]
  obtain ⟨hcbin, hcone⟩ := sum_arcCluster_x_binary E_cluster hinlp r s
  refine ⟨(hinlp.xBar_binary r k l).mul hcbin, ?_⟩
  rw [(hinlp.xBar_binary r k l).mul_eq_one_iff hcbin, hcone]

/-- Expected routing cost of commodity `r` expressed in terms of clustered failure probabilities
`ρ` and clustered backup variables `ξ`. -/
def clusteredCommodityCost [Fintype V] [DecidableEq V] [Fintype S]
    (E_cluster : S → Finset (Sym2 V)) (ρ : S → ℝ) (N : HubNetwork V R)
    (x : R → V → V → ℝ) (ξ : R → V → V → S → ℝ) (r : R) : ℝ :=
  ∑ s : S,
    ((1 - ρ s) * ∑ a ∈ arcCluster E_cluster s, arcRoutingCost N r a.1 a.2 * x r a.1 a.2 +
      ρ s * ∑ k : V, ∑ l : V, arcRoutingCost N r k l * ξ r k l s)

lemma clusteredCommodityCost_def [Fintype V] [DecidableEq V] [Fintype S]
    (E_cluster : S → Finset (Sym2 V)) (ρ : S → ℝ) (N : HubNetwork V R)
    (x : R → V → V → ℝ) (ξ : R → V → V → S → ℝ) (r : R) :
    clusteredCommodityCost E_cluster ρ N x ξ r =
      ∑ s : S,
        ((1 - ρ s) * ∑ a ∈ arcCluster E_cluster s, arcRoutingCost N r a.1 a.2 * x r a.1 a.2 +
          ρ s * ∑ k : V, ∑ l : V, arcRoutingCost N r k l * ξ r k l s) := by
  rw [clusteredCommodityCost]

/-- Total objective function of the clustered failure-probability MILP formulation. -/
def clusteredMilpObj [Fintype V] [DecidableEq V] [Fintype R] [Fintype S]
    (E_cluster : S → Finset (Sym2 V)) (ρ : S → ℝ) (N : HubNetwork V R)
    (x : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) (ξ : R → V → V → S → ℝ) : ℝ :=
  ∑ k : V, N.f k * z k + ∑ e : Sym2 V, N.h e * y e +
    ∑ r : R, clusteredCommodityCost E_cluster ρ N x ξ r

lemma clusteredMilpObj_def [Fintype V] [DecidableEq V] [Fintype R] [Fintype S]
    (E_cluster : S → Finset (Sym2 V)) (ρ : S → ℝ) (N : HubNetwork V R)
    (x : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) (ξ : R → V → V → S → ℝ) :
    clusteredMilpObj E_cluster ρ N x y z ξ =
      ∑ k : V, N.f k * z k + ∑ e : Sym2 V, N.h e * y e +
        ∑ r : R, clusteredCommodityCost E_cluster ρ N x ξ r := by
  rw [clusteredMilpObj]

private lemma x_eq_zero_of_xBar_one_same_edge [Fintype V] [DecidableEq V]
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (hinlp : IsHlp1bpInlpFeasible x xBar y z) {r : R} {k l a₁ a₂ : V}
    (hxb : xBar r k l = 1) (hsame : s(a₁, a₂) = s(k, l)) :
    x r a₁ a₂ = 0 := by
  rcases Sym2.eq_iff.mp hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hkl : a₁ = a₂
    · subst hkl
      linarith [hinlp.edge_loop r a₁, (hinlp.x_binary r a₁ a₁).nonneg,
        (hinlp.y_binary s(a₁, a₁)).le_one]
    · linarith [hinlp.edge_nonloop r hkl, (hinlp.x_binary r a₁ a₂).nonneg,
        (hinlp.x_binary r a₂ a₁).nonneg, (hinlp.xBar_binary r a₂ a₁).nonneg,
        (hinlp.y_binary s(a₁, a₂)).le_one]
  · by_cases hkl : a₂ = a₁
    · subst hkl
      linarith [hinlp.edge_loop r a₂, (hinlp.x_binary r a₂ a₂).nonneg,
        (hinlp.y_binary s(a₂, a₂)).le_one]
    · linarith [hinlp.edge_nonloop r hkl, (hinlp.x_binary r a₂ a₁).nonneg,
        (hinlp.x_binary r a₁ a₂).nonneg, (hinlp.xBar_binary r a₁ a₂).nonneg,
        (hinlp.y_binary s(a₂, a₁)).le_one]

/-- Probability-weighted cluster summation `∑ s, ρ s * ξ r k l s` recovers the exact backup
probability `canonicalBackupProb N x xBar r k l`. -/
theorem IsClusteredXiFeasible.sum_prob_eq_canonicalBackupProb [Fintype V] [DecidableEq V]
    [Fintype S] {N : HubNetwork V R} {E_cluster : S → Finset (Sym2 V)} {ρ : S → ℝ}
    (hpart : IsEdgeClusterPartition E_cluster) (hprob : IsClusteredProb N E_cluster ρ)
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (hinlp : IsHlp1bpInlpFeasible x xBar y z)
    {ξ : R → V → V → S → ℝ} (hxi : IsClusteredXiFeasible E_cluster x xBar ξ)
    (r : R) (k l : V) :
    ∑ s : S, ρ s * ξ r k l s = canonicalBackupProb N x xBar r k l := by
  rcases (isClusteredProb_iff N E_cluster ρ).mp hprob with ⟨-, hpeq⟩
  rw [hxi.eq_canonicalClusteredXi hpart hinlp, canonicalBackupProb_def]
  rcases hinlp.xBar_binary r k l with h0 | h1
  · simp [canonicalClusteredXi_def, h0]
  · simp only [canonicalClusteredXi_def, h1, one_mul, mul_sum]
    have hcl :
        (∑ s : S, ∑ a ∈ arcCluster E_cluster s, ρ s * x r a.1 a.2) =
          ∑ a : V × V, N.p s(a.1, a.2) * x r a.1 a.2 := by
      rw [← sum_arcCluster_eq hpart]
      exact sum_congr rfl fun s _ ↦ sum_congr rfl fun a ha ↦ by
        rw [hpeq s s(a.1, a.2) ((mem_arcCluster E_cluster s a).mp ha)]
    rw [hcl, sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs with hne
    · rfl
    · push Not at hne
      simp [x_eq_zero_of_xBar_one_same_edge hinlp h1 hne]

/-- Equivalence between the clustered MILP objective `clusteredMilpObj` and the exact INLP
objective `hlp1bpInlpObj` for any feasible clustered solution. -/
theorem IsClusteredXiFeasible.clusteredMilpObj_eq_hlp1bpInlpObj [Fintype V] [DecidableEq V]
    [Fintype R] [Fintype S] {N : HubNetwork V R} {E_cluster : S → Finset (Sym2 V)} {ρ : S → ℝ}
    (hpart : IsEdgeClusterPartition E_cluster) (hprob : IsClusteredProb N E_cluster ρ)
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (hinlp : IsHlp1bpInlpFeasible x xBar y z)
    {ξ : R → V → V → S → ℝ} (hxi : IsClusteredXiFeasible E_cluster x xBar ξ) :
    clusteredMilpObj E_cluster ρ N x y z ξ = hlp1bpInlpObj N x xBar y z := by
  rcases (isClusteredProb_iff N E_cluster ρ).mp hprob with ⟨-, hpeq⟩
  rw [clusteredMilpObj_def, ← m1MilpObj_canonicalBackupProb N x xBar y z, m1MilpObj_def]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [clusteredCommodityCost_def, sum_add_distrib]
  have horig :
      (∑ s : S, (1 - ρ s) *
          ∑ a ∈ arcCluster E_cluster s, arcRoutingCost N r a.1 a.2 * x r a.1 a.2) =
        ∑ k : V, ∑ l : V, arcRoutingCost N r k l * ((1 - N.p s(k, l)) * x r k l) := by
    simp_rw [mul_sum]
    have h1 :
        (∑ s : S, ∑ a ∈ arcCluster E_cluster s,
            (1 - ρ s) * (arcRoutingCost N r a.1 a.2 * x r a.1 a.2)) =
          ∑ s : S, ∑ a ∈ arcCluster E_cluster s,
            arcRoutingCost N r a.1 a.2 * ((1 - N.p s(a.1, a.2)) * x r a.1 a.2) :=
      sum_congr rfl fun s _ ↦ sum_congr rfl fun a ha ↦ by
        rw [hpeq s s(a.1, a.2) ((mem_arcCluster E_cluster s a).mp ha)]; ring
    rw [h1, sum_arcCluster_eq hpart]
    exact Fintype.sum_prod_type' fun k l ↦ arcRoutingCost N r k l * ((1 - N.p s(k, l)) * x r k l)
  have hback :
      (∑ s : S, ρ s * ∑ k : V, ∑ l : V, arcRoutingCost N r k l * ξ r k l s) =
        ∑ k : V, ∑ l : V, arcRoutingCost N r k l * canonicalBackupProb N x xBar r k l := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [← hxi.sum_prob_eq_canonicalBackupProb hpart hprob hinlp r k l, mul_sum]
    exact sum_congr rfl fun s _ ↦ by ring
  rw [horig, hback, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ (mul_add _ _ _).symm

/-- Single-cluster (`K = 1`) variable collapse: when `S` has a unique cluster index, the equality
constraint `∑ s, ξ r k l s = xBar r k l` reduces directly to `ξ r k l default = xBar r k l`. -/
theorem IsClusteredXiFeasible.eq_xBar_of_unique [Fintype V] [DecidableEq V] [Fintype S] [Unique S]
    {E_cluster : S → Finset (Sym2 V)} {x xBar : R → V → V → ℝ} {ξ : R → V → V → S → ℝ}
    (hxi : IsClusteredXiFeasible E_cluster x xBar ξ) (r : R) (k l : V) :
    ξ r k l default = xBar r k l := by
  have hsum := ((isClusteredXiFeasible_iff E_cluster x xBar ξ).mp hxi).2.1 r k l
  rwa [Fintype.sum_unique] at hsum

/-- Uniform failure-probability simplification: when every potential inter-hub edge fails with the
same probability `ρ`, the `(HLPLF-1BP)` expected objective simplifies directly to a linear
combination of `x` and `xBar` without auxiliary linearization variables. -/
theorem hlp1bpInlpObj_of_uniform_prob [Fintype V] [DecidableEq V] [Fintype R]
    {N : HubNetwork V R} {ρ : ℝ} (hp_unif : ∀ e : Sym2 V, N.p e = ρ)
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (hinlp : IsHlp1bpInlpFeasible x xBar y z) :
    hlp1bpInlpObj N x xBar y z =
      ∑ k : V, N.f k * z k + ∑ e : Sym2 V, N.h e * y e +
        ∑ r : R, ∑ k : V, ∑ l : V,
          arcRoutingCost N r k l * ((1 - ρ) * x r k l + ρ * xBar r k l) := by
  rw [← m1MilpObj_canonicalBackupProb N x xBar y z, m1MilpObj_def]
  congr 1
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [hp_unif s(k, l)]
  congr 2
  rw [canonicalBackupProb_def]
  rcases hinlp.xBar_binary r k l with h0 | h1
  · simp [h0]
  · rw [h1, one_mul, mul_one, sum_filter]
    have hfull :
        (∑ a : V × V, if s(a.1, a.2) ≠ s(k, l) then N.p s(a.1, a.2) * x r a.1 a.2 else 0) =
          ∑ a : V × V, ρ * x r a.1 a.2 := by
      refine sum_congr rfl fun a _ ↦ ?_
      split_ifs with hne
      · rw [hp_unif s(a.1, a.2)]
      · push Not at hne
        simp [x_eq_zero_of_xBar_one_same_edge hinlp h1 hne]
    rw [hfull, ← mul_sum, Fintype.sum_prod_type', hinlp.sum_x r, mul_one]

/-! ### Concrete three-cluster non-vacuity witness -/

/-- Three-cluster partition of `Sym2 (Fin 3)` into `{{0,0}, {1,1}}`, `{{0,1}, {2,2}}`, and
`{{0,2}, {1,2}}`. -/
def threeClusterEdges : Fin 3 → Finset (Sym2 (Fin 3)) :=
  ![{s(0, 0), s(1, 1)}, {s(0, 1), s(2, 2)}, {s(0, 2), s(1, 2)}]

lemma threeClusterEdges_def :
    threeClusterEdges = ![{s(0, 0), s(1, 1)}, {s(0, 1), s(2, 2)}, {s(0, 2), s(1, 2)}] := by
  rw [threeClusterEdges]

/-- Distinct failure probabilities `![1/10, 1/5, 3/10]` across the three edge clusters. -/
noncomputable def threeClusterRho : Fin 3 → ℝ := ![1 / 10, 1 / 5, 3 / 10]

lemma threeClusterRho_def : threeClusterRho = ![1 / 10, 1 / 5, 3 / 10] := by
  rw [threeClusterRho]

/-- Three-node multi-commodity discounted-cost hub network realizing the three-cluster failure
probabilities `threeClusterRho`. -/
noncomputable def threeClusterNetwork : HubNetwork (Fin 3) (Fin 2) :=
  HubNetwork.ofDiscountedCosts (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun i j ↦ if i = j then 0 else 1) ![0, 1] ![2, 0] ![1, 2]
    (fun e ↦ if e ∈ threeClusterEdges 0 then 1 / 10
      else if e ∈ threeClusterEdges 1 then 1 / 5 else 3 / 10)

lemma threeClusterNetwork_def :
    threeClusterNetwork =
      HubNetwork.ofDiscountedCosts (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun i j ↦ if i = j then 0 else 1) ![0, 1] ![2, 0] ![1, 2]
        (fun e ↦ if e ∈ threeClusterEdges 0 then 1 / 10
          else if e ∈ threeClusterEdges 1 then 1 / 5 else 3 / 10) := by
  rw [threeClusterNetwork]

/-- Joint non-vacuity witness on `Fin 3` with two commodities and three distinct cluster failure
probabilities `![1/10, 1/5, 3/10]` simultaneously instantiating `IsEdgeClusterPartition`,
`IsClusteredProb`, `IsHlp1bpInlpFeasible`, `IsClusteredXiFeasible`, and exact objective
agreement. -/
theorem threeCluster_nonvacuity :
    IsEdgeClusterPartition threeClusterEdges ∧
      IsClusteredProb threeClusterNetwork threeClusterEdges threeClusterRho ∧
      threeClusterNetwork.NonnegCosts ∧
      threeClusterNetwork.ValidProbs ∧
      ∃ x xBar y z ξ,
        IsHlp1bpInlpFeasible x xBar y z ∧
        IsClusteredXiFeasible threeClusterEdges x xBar ξ ∧
        clusteredMilpObj threeClusterEdges threeClusterRho threeClusterNetwork x y z ξ =
          hlp1bpInlpObj threeClusterNetwork x xBar y z := by
  have hpart : IsEdgeClusterPartition threeClusterEdges := by
    rw [isEdgeClusterPartition_iff]
    refine ⟨fun i j hij ↦ ?_, by decide⟩
    fin_cases i <;> fin_cases j <;> simp_all [threeClusterEdges_def]
  have hprob : IsClusteredProb threeClusterNetwork threeClusterEdges threeClusterRho := by
    rw [isClusteredProb_iff]
    refine ⟨fun s ↦ ?_, fun s e he ↦ ?_⟩
    · fin_cases s <;> simp [threeClusterRho_def] <;> norm_num
    · rw [threeClusterNetwork_def, HubNetwork.ofDiscountedCosts_p]
      have hs : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
      rcases hs with rfl | rfl | rfl
      · simp [threeClusterRho_def, he]
      · have h0 : e ∉ threeClusterEdges 0 :=
          Finset.disjoint_left.mp (((isEdgeClusterPartition_iff _).mp hpart).1 (by decide)) he
        simp [threeClusterRho_def, h0, he]
      · have h0 : e ∉ threeClusterEdges 0 :=
          Finset.disjoint_left.mp (((isEdgeClusterPartition_iff _).mp hpart).1 (by decide)) he
        have h1 : e ∉ threeClusterEdges 1 :=
          Finset.disjoint_left.mp (((isEdgeClusterPartition_iff _).mp hpart).1 (by decide)) he
        simp [threeClusterRho_def, h0, h1]
  have hnn : threeClusterNetwork.NonnegCosts := by
    rw [threeClusterNetwork_def]
    exact HubNetwork.ofDiscountedCosts_nonnegCosts
      (fun _ ↦ by norm_num) (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun i j ↦ by split_ifs <;> norm_num) (fun w ↦ by fin_cases w <;> norm_num)
  have hcomb :
      IsComb1bpFeasible ({0, 1, 2} : Finset (Fin 3))
        ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3)))
        (fun r : Fin 2 ↦ if r = 0 then ((0 : Fin 3), (1 : Fin 3)) else ((1 : Fin 3), (2 : Fin 3)))
        (fun r : Fin 2 ↦
          if r = 0 then ((1 : Fin 3), (2 : Fin 3)) else ((0 : Fin 3), (2 : Fin 3))) := by
    rw [isComb1bpFeasible_iff, isBackbone_iff]
    refine ⟨fun e _ k _ ↦ by fin_cases k <;> decide, fun r ↦ ?_⟩
    fin_cases r <;> simp only [isSingleArcPath_iff] <;> decide
  have hinlp := (hcomb.to_inlp threeClusterNetwork).1
  have hxi := hinlp.canonicalClusteredXi_feasible hpart
  exact ⟨hpart, hprob, hnn, hprob.validProbs hpart, _, _, _, _, _, hinlp, hxi,
    hxi.clusteredMilpObj_eq_hlp1bpInlpObj hpart hprob hinlp⟩

end ClusteredEdges

end Papers.arxiv_2204_03707
