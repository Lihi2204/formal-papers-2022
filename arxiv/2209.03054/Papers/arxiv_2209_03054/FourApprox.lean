module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Hellerstein, Thomas Lidbetter, R. Teal
   Witter, "A Local Search Algorithm for the Min-Sum Submodular Cover Problem",
   arXiv:2209.03054, https://arxiv.org/abs/2209.03054. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03054.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Min-Sum Submodular Cover: Observation 1, Lemma 1, LP Duality, and Theorem 1

This module formalizes Section 3.1 of Lisa Hellerstein, Thomas Lidbetter, and R. Teal Witter,
*A Local Search Algorithm for the Min-Sum Submodular Cover Problem* (`arXiv:2209.03054`):

* Observation 1 (`obs:ineq`): weighted-sum comparison inequality for sequences with equal total
  weight.
* Shared utility variables `b_{ij}` (`sharedUtility`), their symmetry, nonnegativity, and
  telescoping sum identities (`eq:identities`).
* Lemma 1 (`lemma:localrule`, `eq:constraint`): the local-optimality inequality (and its
  `Δ`-relaxed form used in Fact 1) derived using submodularity and second-order supermodularity.
* Explicit weak-duality proof of the Munagala et al. (2005) linear program bounds (`eq:lp4approx`
  and the per-round improvement LP in Fact 1) under standard Lean axioms.
* Theorem 1 (`thm:4approx`): if Algorithm 1 converges before terminating, its output is a
  4-approximation to Min-Sum Submodular Cover.

## Main definitions

* `Papers.arxiv_2209_03054.sharedUtility`: the generalized shared-utility variables `b_{ij}`
  between a local permutation `L` and an optimal permutation `O`.

## Main results

* `Papers.arxiv_2209_03054.observation_ineq`: Observation 1 (`obs:ineq`).
* `Papers.arxiv_2209_03054.lemma_localrule`: Lemma 1 (`lemma:localrule`, `eq:constraint`).
* `Papers.arxiv_2209_03054.lemma_localrule_relaxed`: `Δ`-relaxed local-rule inequality used
  for Fact 1.
* `Papers.arxiv_2209_03054.lp_dual_bound`, `Papers.arxiv_2209_03054.lp_four_approx_bound`:
  explicit dual feasible solution proving the Munagala et al. LP bounds (`eq:lp4approx`).
* `Papers.arxiv_2209_03054.isFourApprox_of_isInsertionLocalOpt`,
  `Papers.arxiv_2209_03054.isFourApprox_of_isMoveLocalOpt`,
  `Papers.arxiv_2209_03054.theorem_4approx`: Theorem 1 (`thm:4approx`).
-/

public section

namespace Papers.arxiv_2209_03054

open Cslib.Algorithms.Lean.Submodular

/-! ### Observation 1 (`obs:ineq`) -/

section Observation

/-- Generalized `Finset`-indexed form of Observation 1 (`obs:ineq`): if `C0 ≤ C r` and
`X r ≤ Y r` for all `r ∈ s`, and `X0 + ∑ r ∈ s, X r = Y0 + ∑ r ∈ s, Y r`, then
`C0 * X0 + ∑ r ∈ s, C r * X r ≤ C0 * Y0 + ∑ r ∈ s, C r * Y r`. -/
theorem observation_ineq_finset {ι : Type*} (s : Finset ι)
    (C0 X0 Y0 : ℝ) (C X Y : ι → ℝ)
    (hC : ∀ r ∈ s, C0 ≤ C r) (hXY : ∀ r ∈ s, X r ≤ Y r)
    (hsum : X0 + ∑ r ∈ s, X r = Y0 + ∑ r ∈ s, Y r) :
    C0 * X0 + ∑ r ∈ s, C r * X r ≤ C0 * Y0 + ∑ r ∈ s, C r * Y r := by
  have hdiff : X0 - Y0 = ∑ r ∈ s, (Y r - X r) := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hmul : C0 * (X0 - Y0) = ∑ r ∈ s, C0 * (Y r - X r) := by
    rw [hdiff, Finset.mul_sum]
  have hle : ∑ r ∈ s, C0 * (Y r - X r) ≤ ∑ r ∈ s, C r * (Y r - X r) :=
    Finset.sum_le_sum fun r hr =>
      mul_le_mul_of_nonneg_right (hC r hr) (sub_nonneg.mpr (hXY r hr))
  have hrhs : ∑ r ∈ s, C r * (Y r - X r) =
      (∑ r ∈ s, C r * Y r) - (∑ r ∈ s, C r * X r) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => mul_sub _ _ _
  linarith

/-- **Observation 1** (`obs:ineq`, Section 3.1): for sequences `X, Y, C : ℕ → ℝ` and `j, n : ℕ`,
if `C 0 ≤ C r` and `X r ≤ Y r` for all `r ∈ {j, ..., n}` and
`X 0 + ∑_{r=j}^n X r = Y 0 + ∑_{r=j}^n Y r`, then
`C 0 * X 0 + ∑_{r=j}^n C r * X r ≤ C 0 * Y 0 + ∑_{r=j}^n C r * Y r`.
Note that nonnegativity and `Y 0 ≤ X 0` (which follows from the remaining hypotheses) are not
needed, so this strictly generalizes Observation 1. -/
theorem observation_ineq (X Y C : ℕ → ℝ) (j n : ℕ)
    (hC : ∀ r ∈ Finset.Icc j n, C 0 ≤ C r)
    (hXY : ∀ r ∈ Finset.Icc j n, X r ≤ Y r)
    (hsum : X 0 + ∑ r ∈ Finset.Icc j n, X r = Y 0 + ∑ r ∈ Finset.Icc j n, Y r) :
    C 0 * X 0 + ∑ r ∈ Finset.Icc j n, C r * X r ≤
      C 0 * Y 0 + ∑ r ∈ Finset.Icc j n, C r * Y r :=
  observation_ineq_finset (Finset.Icc j n) (C 0) (X 0) (Y 0) C X Y hC hXY hsum

end Observation

/-! ### Shared Utility Variables `b_{ij}` and Telescoping Identities (`eq:identities`) -/

section SharedUtility

variable {n : ℕ}

private theorem sum_fin_sub_eq (g : ℕ → ℝ) :
    ∑ i : Fin n, (g (i.1 + 1) - g i.1) = g n - g 0 := by
  have hfin : ∑ i : Fin n, (g (i.1 + 1) - g i.1) = ∑ k ∈ Finset.Ico 0 n, (g (k + 1) - g k) := by
    refine Finset.sum_nbij (fun i => i.1) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Ico] at hk
      exact ⟨⟨k, hk.2⟩, by simp, rfl⟩
    · intro _ _; rfl
  rw [hfin, sum_range_sub_eq (Nat.zero_le n)]

private theorem sum_fin_ge_sub_eq (g : ℕ → ℝ) (j : Fin n) :
    (∑ r : Fin n with j.1 ≤ r.1, (g (r.1 + 1) - g r.1)) = g n - g j.1 := by
  have hfin : (∑ r : Fin n with j.1 ≤ r.1, (g (r.1 + 1) - g r.1)) =
      ∑ k ∈ Finset.Ico j.1 n, (g (k + 1) - g k) := by
    refine Finset.sum_nbij (fun r => r.1) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_Ico]
      exact ⟨hr, r.2⟩
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Ico] at hk
      refine ⟨⟨k, hk.2⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk.1
    · intro _ _; rfl
  rw [hfin, sum_range_sub_eq (le_of_lt j.2)]

/-- Generalized shared-utility variable `b_{ij}` from Lemma 1 (`lemma:localrule`):
`u(o_i | O_{i-1} ∪ L_{j-1}) - u(o_i | O_{i-1} ∪ L_{j-1} ∪ {l_j})`, using 0-indexed `i, j : Fin n`
where `O_{i-1} = prefixSet O i.1`, `o_i = O i`, `L_{j-1} = prefixSet L j.1`, `l_j = L j`. -/
def sharedUtility (u : Finset (Fin n) → ℝ) (L O : Equiv.Perm (Fin n)) (i j : Fin n) : ℝ :=
  marginalGain u (prefixSet O i.1 ∪ prefixSet L j.1) (O i) -
    marginalGain u (insert (L j) (prefixSet O i.1 ∪ prefixSet L j.1)) (O i)

/-- Symmetry of `sharedUtility` (second equality in Lemma 1):
`b_{ij} = u(l_j | O_{i-1} ∪ L_{j-1}) - u(l_j | O_{i-1} ∪ L_{j-1} ∪ {o_i})`. -/
theorem sharedUtility_eq_local (u : Finset (Fin n) → ℝ) (L O : Equiv.Perm (Fin n))
    (i j : Fin n) :
    sharedUtility u L O i j =
      marginalGain u (prefixSet O i.1 ∪ prefixSet L j.1) (L j) -
        marginalGain u (insert (O i) (prefixSet O i.1 ∪ prefixSet L j.1)) (L j) :=
  marginalGain_sub_insert_comm u (prefixSet O i.1 ∪ prefixSet L j.1) (O i) (L j)

/-- For monotone submodular `u`, every shared-utility variable `b_{ij}` is nonnegative. -/
theorem sharedUtility_nonneg {u : Finset (Fin n) → ℝ}
    (hu_mono : Monotone u) (hu_sub : IsSubmodular u)
    (L O : Equiv.Perm (Fin n)) (i j : Fin n) :
    0 ≤ sharedUtility u L O i j :=
  sub_nonneg.mpr (hu_sub.marginalGain_le_of_monotone hu_mono (O i) (Finset.subset_insert _ _))

/-- First identity of Equation (4) (`eq:identities`):
`∑_{i=1}^n b_{ij} = u(l_j | L_{j-1})`. -/
theorem sum_sharedUtility_opt (u : Finset (Fin n) → ℝ) (L O : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i : Fin n, sharedUtility u L O i j = marginalGain u (prefixSet L j.1) (L j) := by
  set g : ℕ → ℝ := fun k => -marginalGain u (prefixSet O k ∪ prefixSet L j.1) (L j)
  have hterm : ∑ i : Fin n, sharedUtility u L O i j = ∑ i : Fin n, (g (i.1 + 1) - g i.1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [g]
    rw [sharedUtility_eq_local, prefixSet_succ O i, Finset.insert_union]
    ring
  rw [hterm, sum_fin_sub_eq g]
  dsimp [g]
  rw [prefixSet_zero, Finset.empty_union, prefixSet_eq_univ O le_rfl,
    Finset.union_eq_left.mpr (Finset.subset_univ _),
    marginalGain_of_mem (Finset.mem_univ _)]
  ring

/-- Second identity of Equation (4) (`eq:identities`):
`∑_{r=j}^n b_{ir} = u(o_i | O_{i-1} ∪ L_{j-1})`. -/
theorem sum_sharedUtility_local_from (u : Finset (Fin n) → ℝ) (L O : Equiv.Perm (Fin n))
    (i j : Fin n) :
    ∑ r : Fin n with j.1 ≤ r.1, sharedUtility u L O i r =
      marginalGain u (prefixSet O i.1 ∪ prefixSet L j.1) (O i) := by
  set g : ℕ → ℝ := fun k => -marginalGain u (prefixSet O i.1 ∪ prefixSet L k) (O i)
  have hterm : (∑ r : Fin n with j.1 ≤ r.1, sharedUtility u L O i r) =
      ∑ r : Fin n with j.1 ≤ r.1, (g (r.1 + 1) - g r.1) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp [g]
    unfold sharedUtility
    rw [prefixSet_succ L r, Finset.union_insert]
    ring
  rw [hterm, sum_fin_ge_sub_eq g j]
  dsimp [g]
  rw [prefixSet_eq_univ L le_rfl, Finset.union_eq_right.mpr (Finset.subset_univ _),
    marginalGain_of_mem (Finset.mem_univ _)]
  ring

/-- Full local sum of shared utilities: `∑_{r=1}^n b_{ir} = u(o_i | O_{i-1})`. -/
theorem sum_sharedUtility_local (u : Finset (Fin n) → ℝ) (L O : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ r : Fin n, sharedUtility u L O i r = marginalGain u (prefixSet O i.1) (O i) := by
  set g : ℕ → ℝ := fun k => -marginalGain u (prefixSet O i.1 ∪ prefixSet L k) (O i)
  have hterm : ∑ r : Fin n, sharedUtility u L O i r = ∑ r : Fin n, (g (r.1 + 1) - g r.1) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp [g]
    unfold sharedUtility
    rw [prefixSet_succ L r, Finset.union_insert]
    ring
  rw [hterm, sum_fin_sub_eq g]
  dsimp [g]
  rw [prefixSet_zero, Finset.union_empty, prefixSet_eq_univ L le_rfl,
    Finset.union_eq_right.mpr (Finset.subset_univ _),
    marginalGain_of_mem (Finset.mem_univ _)]
  ring

/-- Third identity of Equation (4) (`eq:identities`):
`∑_{s ≠ i} b_{sr} = u(l_r | L_{r-1}) - b_{ir}`. -/
theorem sum_sharedUtility_opt_erase (u : Finset (Fin n) → ℝ) (L O : Equiv.Perm (Fin n))
    (i r : Fin n) :
    ∑ s ∈ Finset.univ.erase i, sharedUtility u L O s r =
      marginalGain u (prefixSet L r.1) (L r) - sharedUtility u L O i r := by
  have h := Finset.add_sum_erase Finset.univ (fun s => sharedUtility u L O s r) (Finset.mem_univ i)
  rw [sum_sharedUtility_opt] at h
  linarith

/-- Expressing `objective u c L` in terms of `sharedUtility`. -/
theorem objective_eq_sum_sharedUtility_local (u c : Finset (Fin n) → ℝ)
    (L O : Equiv.Perm (Fin n)) :
    objective u c L =
      ∑ r : Fin n, c (prefixSet L (r.1 + 1)) * ∑ s : Fin n, sharedUtility u L O s r := by
  rw [objective_eq_sum_marginalGain]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_sharedUtility_opt]

/-- Expressing `objective u c O` in terms of `sharedUtility`. -/
theorem objective_eq_sum_sharedUtility_opt (u c : Finset (Fin n) → ℝ)
    (L O : Equiv.Perm (Fin n)) :
    objective u c O =
      ∑ i : Fin n, c (prefixSet O (i.1 + 1)) * ∑ r : Fin n, sharedUtility u L O i r := by
  rw [objective_eq_sum_marginalGain]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_sharedUtility_local]

end SharedUtility

/-! ### Lemma 1 (`lemma:localrule`, `eq:constraint`) -/

section LocalRule

variable {n : ℕ}

private theorem sum_tail_marginalGain_insert (u : Finset (Fin n) → ℝ)
    (L : Equiv.Perm (Fin n)) (e j : Fin n) :
    marginalGain u (prefixSet L j.1) e +
      ∑ r : Fin n with j.1 ≤ r.1, marginalGain u (insert e (prefixSet L r.1)) (L r) =
      u Finset.univ - u (prefixSet L j.1) := by
  set g : ℕ → ℝ := fun k => u (insert e (prefixSet L k))
  have hterm : (∑ r : Fin n with j.1 ≤ r.1, marginalGain u (insert e (prefixSet L r.1)) (L r)) =
      ∑ r : Fin n with j.1 ≤ r.1, (g (r.1 + 1) - g r.1) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [marginalGain, g, prefixSet_succ L r, Finset.insert_comm (L r) e]
  rw [hterm, sum_fin_ge_sub_eq g j]
  dsimp [g]
  rw [prefixSet_eq_univ L le_rfl, Finset.insert_eq_of_mem (Finset.mem_univ e), marginalGain]
  ring

private theorem sum_tail_marginalGain (u : Finset (Fin n) → ℝ)
    (L : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ r : Fin n with j.1 ≤ r.1, marginalGain u (prefixSet L r.1) (L r) =
      u Finset.univ - u (prefixSet L j.1) := by
  set g : ℕ → ℝ := fun k => u (prefixSet L k)
  have hterm : (∑ r : Fin n with j.1 ≤ r.1, marginalGain u (prefixSet L r.1) (L r)) =
      ∑ r : Fin n with j.1 ≤ r.1, (g (r.1 + 1) - g r.1) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [marginalGain, g, prefixSet_succ L r]
  rw [hterm, sum_fin_ge_sub_eq g j]
  dsimp [g]
  rw [prefixSet_eq_univ L le_rfl]

/-- `Δ`-relaxed form of **Lemma 1** (`lemma:localrule`, `eq:constraint`): if every insertion
pseudo-neighbor improves on `L` by at most `Δ ≥ 0`, then for every permutation `O` and all
`i, j : Fin n`, the shared-utility constraint holds up to additive slack `Δ`. Setting `Δ = 0`
recovers Lemma 1; setting `Δ = objective u c L - objective u c (localSearchStep u c L)` yields
the LP constraint used in Fact 1. -/
theorem lemma_localrule_relaxed {u c : Finset (Fin n) → ℝ}
    (hu_mono : Monotone u) (hu_sup : IsSecondOrderSupermodular u)
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    (L O : Equiv.Perm (Fin n)) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hins : ∀ p j : Fin n, j < p → objective u c L ≤ Δ + pseudoObjective u c L (L p) j)
    (i j : Fin n) :
    ∑ r : Fin n with j.1 ≤ r.1, c (prefixSet L (r.1 + 1)) * ∑ s : Fin n, sharedUtility u L O s r ≤
      Δ + (c {O i} + c (prefixSet L j.1)) *
          (∑ r : Fin n with j.1 ≤ r.1, sharedUtility u L O i r) +
        ∑ r : Fin n with j.1 ≤ r.1, (c {O i} + c (prefixSet L (r.1 + 1))) *
          ∑ s ∈ Finset.univ.erase i, sharedUtility u L O s r := by
  -- Step 1: obtain the Δ-relaxed insertion inequality (`eq:actualrule`) for inserting `O i` at `j`.
  have hactual_full : objective u c L ≤ Δ + pseudoObjective u c L (O i) j := by
    set p : Fin n := L.symm (O i)
    have hLp : L p = O i := Equiv.apply_symm_apply L (O i)
    rw [← hLp]
    by_cases hjp : j < p
    · exact hins p j hjp
    · have hpj : p ≤ j := le_of_not_gt hjp
      linarith [objective_le_pseudoObjective_of_le hu_mono hc_mod hc_nonneg L hpj]
  have hobj_split := objective_split_at u c L j
  have hactual :
      (∑ r : Fin n with j.1 ≤ r.1,
        c (prefixSet L (r.1 + 1)) * marginalGain u (prefixSet L r.1) (L r)) ≤
      Δ + (c {O i} + c (prefixSet L j.1)) * marginalGain u (prefixSet L j.1) (O i) +
        ∑ r : Fin n with j.1 ≤ r.1,
          (c {O i} + c (prefixSet L (r.1 + 1))) *
            marginalGain u (insert (O i) (prefixSet L r.1)) (L r) := by
    rw [pseudoObjective_eq] at hactual_full
    linarith
  -- Step 2: compare RHS of (`eq:actualrule`) with RHS of (`eq:localrule`) via Observation 1.
  have hc_mono : Monotone c := hc_mod.monotone_of_nonneg hc_nonneg
  have hobs :
      (c {O i} + c (prefixSet L j.1)) * marginalGain u (prefixSet L j.1) (O i) +
        ∑ r : Fin n with j.1 ≤ r.1,
          (c {O i} + c (prefixSet L (r.1 + 1))) *
            marginalGain u (insert (O i) (prefixSet L r.1)) (L r) ≤
      (c {O i} + c (prefixSet L j.1)) *
          marginalGain u (prefixSet O i.1 ∪ prefixSet L j.1) (O i) +
        ∑ r : Fin n with j.1 ≤ r.1,
          (c {O i} + c (prefixSet L (r.1 + 1))) *
            (marginalGain u (prefixSet L r.1) (L r) - sharedUtility u L O i r) := by
    refine observation_ineq_finset (Finset.univ.filter fun r : Fin n => j.1 ≤ r.1)
      (c {O i} + c (prefixSet L j.1))
      (marginalGain u (prefixSet L j.1) (O i))
      (marginalGain u (prefixSet O i.1 ∪ prefixSet L j.1) (O i))
      (fun r => c {O i} + c (prefixSet L (r.1 + 1)))
      (fun r => marginalGain u (insert (O i) (prefixSet L r.1)) (L r))
      (fun r => marginalGain u (prefixSet L r.1) (L r) - sharedUtility u L O i r)
      ?_ ?_ ?_
    · -- Cost monotonicity (`eq:monotone`)
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact add_le_add le_rfl (hc_mono (prefixSet_mono L (by omega)))
    · -- Second-order supermodularity (`eq:supmod`)
      intro r _
      have hsup := hu_sup.secondDiff_antitone
        (A := prefixSet L r.1) (B := prefixSet O i.1 ∪ prefixSet L r.1)
        Finset.subset_union_right (L r) (O i)
      rw [← sharedUtility_eq_local u L O i r] at hsup
      linarith
    · -- Total marginal utility conservation (`eq:algebra`)
      rw [sum_tail_marginalGain_insert, Finset.sum_sub_distrib, sum_tail_marginalGain,
        sum_sharedUtility_local_from]
      ring
  -- Step 3: rewrite all terms via Equation (4) (`eq:identities`).
  have hL : (∑ r : Fin n with j.1 ≤ r.1,
      c (prefixSet L (r.1 + 1)) * ∑ s : Fin n, sharedUtility u L O s r) =
      ∑ r : Fin n with j.1 ≤ r.1,
        c (prefixSet L (r.1 + 1)) * marginalGain u (prefixSet L r.1) (L r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_sharedUtility_opt]
  have hR1 : (∑ r : Fin n with j.1 ≤ r.1, sharedUtility u L O i r) =
      marginalGain u (prefixSet O i.1 ∪ prefixSet L j.1) (O i) :=
    sum_sharedUtility_local_from u L O i j
  have hR2 : (∑ r : Fin n with j.1 ≤ r.1,
      (c {O i} + c (prefixSet L (r.1 + 1))) *
        ∑ s ∈ Finset.univ.erase i, sharedUtility u L O s r) =
      ∑ r : Fin n with j.1 ≤ r.1,
        (c {O i} + c (prefixSet L (r.1 + 1))) *
          (marginalGain u (prefixSet L r.1) (L r) - sharedUtility u L O i r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_sharedUtility_opt_erase]
  rw [hL, hR1, hR2]
  linarith

/-- **Lemma 1** (`lemma:localrule`, `eq:constraint`, Section 3.1): if `u` is monotone and
second-order supermodular, `c` is modular and nonnegative, and `L` is locally optimal with respect
to insertions (in particular, with respect to moves), then for every permutation `O` and all
`i, j : Fin n`,
`∑_{r ≥ j} c(L_r) ∑_s b_{sr} ≤ (c(o_i) + c(L_{j-1})) ∑_{r ≥ j} b_{ir} +
 ∑_{r ≥ j} (c(o_i) + c(L_r)) ∑_{s ≠ i} b_{sr}`. -/
theorem lemma_localrule {u c : Finset (Fin n) → ℝ}
    (hu_mono : Monotone u) (hu_sup : IsSecondOrderSupermodular u)
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    {L : Equiv.Perm (Fin n)} (hopt : IsInsertionLocalOpt u c L)
    (O : Equiv.Perm (Fin n)) (i j : Fin n) :
    ∑ r : Fin n with j.1 ≤ r.1, c (prefixSet L (r.1 + 1)) * ∑ s : Fin n, sharedUtility u L O s r ≤
      (c {O i} + c (prefixSet L j.1)) *
          (∑ r : Fin n with j.1 ≤ r.1, sharedUtility u L O i r) +
        ∑ r : Fin n with j.1 ≤ r.1, (c {O i} + c (prefixSet L (r.1 + 1))) *
          ∑ s ∈ Finset.univ.erase i, sharedUtility u L O s r := by
  have h := lemma_localrule_relaxed hu_mono hu_sup hc_mod hc_nonneg L O le_rfl
    (fun _ _ hqp => by simpa using hopt.le hqp) i j
  simpa using h

end LocalRule

/-! ### Munagala et al. Linear Program Dual Bound (`eq:lp4approx`) and Theorem 1 (`thm:4approx`) -/

section FourApprox

variable {n : ℕ}

private theorem simplified_lp_constraint {c : Finset (Fin n) → ℝ}
    (L O : Equiv.Perm (Fin n)) (b : Fin n → Fin n → ℝ) (Δ : ℝ) (i j : Fin n)
    (h : ∑ r : Fin n with j.1 ≤ r.1, c (prefixSet L (r.1 + 1)) * ∑ s : Fin n, b s r ≤
      Δ + (c {O i} + c (prefixSet L j.1)) * (∑ r : Fin n with j.1 ≤ r.1, b i r) +
        ∑ r : Fin n with j.1 ≤ r.1,
          (c {O i} + c (prefixSet L (r.1 + 1))) * ∑ s ∈ Finset.univ.erase i, b s r) :
    (∑ r : Fin n with j.1 ≤ r.1, (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1)) * b i r) -
      c {O i} * (∑ r : Fin n with j.1 ≤ r.1, ∑ s : Fin n, b s r) ≤ Δ := by
  have hsplit : ∀ r : Fin n, ∑ s : Fin n, b s r = b i r + ∑ s ∈ Finset.univ.erase i, b s r :=
    fun r => (Finset.add_sum_erase Finset.univ (fun s => b s r) (Finset.mem_univ i)).symm
  have hLHS : (∑ r : Fin n with j.1 ≤ r.1, c (prefixSet L (r.1 + 1)) * ∑ s : Fin n, b s r) =
      (∑ r : Fin n with j.1 ≤ r.1, c (prefixSet L (r.1 + 1)) * b i r) +
      (∑ r : Fin n with j.1 ≤ r.1, c (prefixSet L (r.1 + 1)) *
        ∑ s ∈ Finset.univ.erase i, b s r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hsplit r, mul_add]
  have hRHS2 : (∑ r : Fin n with j.1 ≤ r.1,
      (c {O i} + c (prefixSet L (r.1 + 1))) * ∑ s ∈ Finset.univ.erase i, b s r) =
      c {O i} * (∑ r : Fin n with j.1 ≤ r.1, ∑ s ∈ Finset.univ.erase i, b s r) +
      (∑ r : Fin n with j.1 ≤ r.1, c (prefixSet L (r.1 + 1)) *
        ∑ s ∈ Finset.univ.erase i, b s r) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  have htot : (∑ r : Fin n with j.1 ≤ r.1, ∑ s : Fin n, b s r) =
      (∑ r : Fin n with j.1 ≤ r.1, b i r) +
      (∑ r : Fin n with j.1 ≤ r.1, ∑ s ∈ Finset.univ.erase i, b s r) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => hsplit r
  have hdiff : (∑ r : Fin n with j.1 ≤ r.1,
      (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1)) * b i r) =
      (∑ r : Fin n with j.1 ≤ r.1, c (prefixSet L (r.1 + 1)) * b i r) -
      c (prefixSet L j.1) * (∑ r : Fin n with j.1 ≤ r.1, b i r) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hLHS, hRHS2, add_mul] at h
  rw [hdiff, htot, mul_add]
  linarith

/-- Explicit weak-duality bound for the Munagala et al. linear program (`eq:lp4approx` and the
per-round improvement LP in Fact 1): for any nonnegative matrix `b : Fin n → Fin n → ℝ` and
`Δ ≥ 0` satisfying the relaxed local-rule constraints for all `i, j : Fin n`,
`∑_r c(L_r) ∑_s b_{sr} ≤ 4 * ∑_i c(O_i) ∑_r b_{ir} + 2n * Δ`. -/
theorem lp_dual_bound {c : Finset (Fin n) → ℝ}
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    (L O : Equiv.Perm (Fin n)) (b : Fin n → Fin n → ℝ)
    (hb_nonneg : ∀ i r, 0 ≤ b i r) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hconstraint : ∀ i j : Fin n,
      ∑ r : Fin n with j.1 ≤ r.1, c (prefixSet L (r.1 + 1)) * ∑ s : Fin n, b s r ≤
        Δ + (c {O i} + c (prefixSet L j.1)) * (∑ r : Fin n with j.1 ≤ r.1, b i r) +
          ∑ r : Fin n with j.1 ≤ r.1,
            (c {O i} + c (prefixSet L (r.1 + 1))) * ∑ s ∈ Finset.univ.erase i, b s r) :
    (∑ r : Fin n, c (prefixSet L (r.1 + 1)) * ∑ s : Fin n, b s r) ≤
      4 * (∑ i : Fin n, c (prefixSet O (i.1 + 1)) * ∑ r : Fin n, b i r) + 2 * (n : ℝ) * Δ := by
  classical
  have hc_mono : Monotone c := hc_mod.monotone_of_nonneg hc_nonneg
  -- Define dual multipliers `w i j ∈ {0, 1}` supported on the first index `j` where
  -- `2 * c(O_i) < c(L_j)`.
  let S : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j : Fin n => 2 * c (prefixSet O (i.1 + 1)) < c (prefixSet L (j.1 + 1))
  let w : Fin n → Fin n → ℝ := fun i j =>
    if h : (S i).Nonempty then if j = (S i).min' h then 1 else 0 else 0
  have hw_nonneg : ∀ i j, 0 ≤ w i j := by
    intro i j
    dsimp only [w]
    split_ifs <;> norm_num
  have hw_row_sum : ∀ i, ∑ j : Fin n, w i j ≤ 1 := by
    intro i
    dsimp only [w]
    split_ifs with h
    · simp
    · simp
  have hw_total : ∑ i : Fin n, ∑ j : Fin n, w i j ≤ (n : ℝ) := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, w i j ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => hw_row_sum i
      _ = (n : ℝ) := by simp
  -- Step 1: Lower bound on the positive dual coefficient for each `(i, r)`.
  have hpos : ∀ i r : Fin n,
      c (prefixSet L (r.1 + 1)) - 2 * c (prefixSet O (i.1 + 1)) ≤
        ∑ j : Fin n with j.1 ≤ r.1,
          w i j * (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1)) := by
    intro i r
    by_cases hlt : 2 * c (prefixSet O (i.1 + 1)) < c (prefixSet L (r.1 + 1))
    · have hrS : r ∈ S i := by simp [S, hlt]
      have hne : (S i).Nonempty := ⟨r, hrS⟩
      set j0 : Fin n := (S i).min' hne
      have hj0_le : j0 ≤ r := Finset.min'_le (S i) r hrS
      have hj0_mem : j0 ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ r.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.le_def.mp hj0_le
      have hsum_eq :
          (∑ j : Fin n with j.1 ≤ r.1,
            w i j * (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1))) =
          c (prefixSet L (r.1 + 1)) - c (prefixSet L j0.1) := by
        rw [Finset.sum_eq_single j0]
        · simp [w, hne, j0]
        · intro j _ hjne
          simp [w, hne, j0, hjne]
        · intro hnot
          exact absurd hj0_mem hnot
      have hj0_bound : c (prefixSet L j0.1) ≤ 2 * c (prefixSet O (i.1 + 1)) := by
        by_cases hj0z : j0.1 = 0
        · rw [hj0z, prefixSet_zero, hc_mod.map_empty]
          linarith [hc_nonneg (prefixSet O (i.1 + 1))]
        · set jprev : Fin n := ⟨j0.1 - 1, by omega⟩
          have hjprev_lt : jprev < j0 := Fin.lt_def.mpr (by dsimp [jprev]; omega)
          have hnotS : jprev ∉ S i := fun hmem =>
            not_le_of_gt hjprev_lt (Finset.min'_le (S i) jprev hmem)
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotS
          have hval : jprev.1 + 1 = j0.1 := by dsimp [jprev]; omega
          rwa [hval] at hnotS
      rw [hsum_eq]
      linarith
    · have hge : c (prefixSet L (r.1 + 1)) - 2 * c (prefixSet O (i.1 + 1)) ≤ 0 := by linarith
      refine hge.trans (Finset.sum_nonneg fun j hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact mul_nonneg (hw_nonneg i j)
        (sub_nonneg.mpr (hc_mono (prefixSet_mono L (by omega))))
  -- Step 2: Upper bound on the negative dual coefficient for each `r`.
  have hneg : ∀ r : Fin n,
      (∑ j : Fin n with j.1 ≤ r.1, ∑ s : Fin n, w s j * c {O s}) ≤
        (1 / 2) * c (prefixSet L (r.1 + 1)) := by
    intro r
    let T : Finset (Fin n) :=
      Finset.univ.filter fun s : Fin n => 2 * c (prefixSet O (s.1 + 1)) < c (prefixSet L (r.1 + 1))
    have hswap : (∑ j : Fin n with j.1 ≤ r.1, ∑ s : Fin n, w s j * c {O s}) =
        ∑ s : Fin n, (∑ j : Fin n with j.1 ≤ r.1, w s j) * c {O s} := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
    have hzero_off : ∀ s ∈ Finset.univ, s ∉ T →
        (∑ j : Fin n with j.1 ≤ r.1, w s j) * c {O s} = 0 := by
      intro s _ hsT
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hsT
      have hsum0 : ∑ j : Fin n with j.1 ≤ r.1, w s j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        dsimp only [w]
        split_ifs with hne heq
        · exfalso
          have hmin : (S s).min' hne ∈ S s := Finset.min'_mem (S s) hne
          rw [← heq] at hmin
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmin
          have hmono : c (prefixSet L (j.1 + 1)) ≤ c (prefixSet L (r.1 + 1)) :=
            hc_mono (prefixSet_mono L (by omega))
          linarith
        · rfl
        · rfl
      rw [hsum0, zero_mul]
    have hle_T : (∑ s : Fin n, (∑ j : Fin n with j.1 ≤ r.1, w s j) * c {O s}) ≤
        ∑ s ∈ T, c {O s} := by
      rw [← Finset.sum_subset (Finset.subset_univ T) hzero_off]
      refine Finset.sum_le_sum fun s _ => ?_
      have hwle : ∑ j : Fin n with j.1 ≤ r.1, w s j ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j _ _ => hw_nonneg s j).trans (hw_row_sum s)
      have hc0 : 0 ≤ c {O s} := hc_nonneg {O s}
      nlinarith
    have hT_le : ∑ s ∈ T, c {O s} ≤ (1 / 2) * c (prefixSet L (r.1 + 1)) := by
      by_cases hT : T.Nonempty
      · set sMax : Fin n := T.max' hT
        have hsMax_mem : sMax ∈ T := Finset.max'_mem T hT
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hsMax_mem
        have himg_sub : T.image O ⊆ prefixSet O (sMax.1 + 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
          have hs_le : s ≤ sMax := Finset.le_max' T s hs
          exact apply_mem_prefixSet_of_lt O (by have := Fin.le_def.mp hs_le; omega)
        have hsum_img : ∑ s ∈ T, c {O s} = ∑ x ∈ T.image O, c {x} :=
          (Finset.sum_image (f := fun x => c {x}) fun a _ b _ h => O.injective h).symm
        calc
          ∑ s ∈ T, c {O s} = ∑ x ∈ T.image O, c {x} := hsum_img
          _ ≤ ∑ x ∈ prefixSet O (sMax.1 + 1), c {x} :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun x _ _ => hc_nonneg {x}
          _ = c (prefixSet O (sMax.1 + 1)) := (hc_mod.eq_sum _).symm
          _ ≤ (1 / 2) * c (prefixSet L (r.1 + 1)) := by linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty]
        linarith [hc_nonneg (prefixSet L (r.1 + 1))]
    rw [hswap]
    exact hle_T.trans hT_le
  -- Step 3: Combine Step 1 and Step 2, weight by `b i r ≥ 0`, and reindex to the primal sum.
  have hpointwise : ∀ i r : Fin n,
      (1 / 2) * (c (prefixSet L (r.1 + 1)) - 4 * c (prefixSet O (i.1 + 1))) * b i r ≤
        ((∑ j : Fin n with j.1 ≤ r.1,
            w i j * (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1))) -
          (∑ j : Fin n with j.1 ≤ r.1, ∑ s : Fin n, w s j * c {O s})) * b i r := by
    intro i r
    exact mul_le_mul_of_nonneg_right (by linarith [hpos i r, hneg r]) (hb_nonneg i r)
  have hsum_ineq :
      ∑ i : Fin n, ∑ r : Fin n,
        (1 / 2) * (c (prefixSet L (r.1 + 1)) - 4 * c (prefixSet O (i.1 + 1))) * b i r ≤
      ∑ i : Fin n, ∑ r : Fin n,
        ((∑ j : Fin n with j.1 ≤ r.1,
            w i j * (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1))) -
          (∑ j : Fin n with j.1 ≤ r.1, ∑ s : Fin n, w s j * c {O s})) * b i r :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => hpointwise i r
  -- Compute LHS of `hsum_ineq`
  have hLHS_eval :
      (∑ i : Fin n, ∑ r : Fin n,
        (1 / 2) * (c (prefixSet L (r.1 + 1)) - 4 * c (prefixSet O (i.1 + 1))) * b i r) =
      (1 / 2) * ((∑ r : Fin n, c (prefixSet L (r.1 + 1)) * ∑ s : Fin n, b s r) -
        4 * (∑ i : Fin n, c (prefixSet O (i.1 + 1)) * ∑ r : Fin n, b i r)) := by
    have hA : (∑ i : Fin n, ∑ r : Fin n, c (prefixSet L (r.1 + 1)) * b i r) =
        ∑ r : Fin n, c (prefixSet L (r.1 + 1)) * ∑ s : Fin n, b s r := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    have hB : (∑ i : Fin n, ∑ r : Fin n, c (prefixSet O (i.1 + 1)) * b i r) =
        ∑ i : Fin n, c (prefixSet O (i.1 + 1)) * ∑ r : Fin n, b i r :=
      Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hC : (∑ i : Fin n, ∑ r : Fin n,
        (1 / 2) * (c (prefixSet L (r.1 + 1)) - 4 * c (prefixSet O (i.1 + 1))) * b i r) =
        (1 / 2) * (∑ i : Fin n, ∑ r : Fin n, c (prefixSet L (r.1 + 1)) * b i r) -
        2 * (∑ i : Fin n, ∑ r : Fin n, c (prefixSet O (i.1 + 1)) * b i r) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
    rw [hC, hA, hB]
    ring
  -- Reindex the two double sums on the RHS of `hsum_ineq`
  have hRHS1 :
      (∑ i : Fin n, ∑ r : Fin n,
        (∑ j : Fin n with j.1 ≤ r.1,
          w i j * (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1))) * b i r) =
      ∑ i : Fin n, ∑ j : Fin n, w i j *
        (∑ r : Fin n with j.1 ≤ r.1,
          (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1)) * b i r) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      ∑ r : Fin n, (∑ j : Fin n with j.1 ≤ r.1,
          w i j * (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1))) * b i r
          = ∑ r : Fin n, ∑ j : Fin n,
              if j.1 ≤ r.1 then
                w i j * ((c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1)) * b i r)
              else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul, mul_assoc]
      _ = ∑ j : Fin n, ∑ r : Fin n,
            if j.1 ≤ r.1 then
              w i j * ((c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1)) * b i r)
            else 0 := Finset.sum_comm
      _ = ∑ j : Fin n, w i j *
            (∑ r : Fin n with j.1 ≤ r.1,
              (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1)) * b i r) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  have hRHS2 :
      (∑ i : Fin n, ∑ r : Fin n,
        (∑ j : Fin n with j.1 ≤ r.1, ∑ s : Fin n, w s j * c {O s}) * b i r) =
      ∑ i : Fin n, ∑ j : Fin n, w i j *
        (c {O i} * ∑ r : Fin n with j.1 ≤ r.1, ∑ s : Fin n, b s r) := by
    calc
      ∑ i : Fin n, ∑ r : Fin n,
          (∑ j : Fin n with j.1 ≤ r.1, ∑ s : Fin n, w s j * c {O s}) * b i r
          = ∑ r : Fin n, (∑ j : Fin n with j.1 ≤ r.1, ∑ s : Fin n, w s j * c {O s}) *
              (∑ i : Fin n, b i r) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ r : Fin n, ∑ j : Fin n,
            if j.1 ≤ r.1 then (∑ s : Fin n, w s j * c {O s}) * (∑ i : Fin n, b i r) else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
      _ = ∑ j : Fin n, ∑ r : Fin n,
            if j.1 ≤ r.1 then (∑ s : Fin n, w s j * c {O s}) * (∑ i : Fin n, b i r) else 0 :=
            Finset.sum_comm
      _ = ∑ j : Fin n, (∑ s : Fin n, w s j * c {O s}) *
            (∑ r : Fin n with j.1 ≤ r.1, ∑ i : Fin n, b i r) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      _ = ∑ j : Fin n, ∑ s : Fin n, w s j *
            (c {O s} * ∑ r : Fin n with j.1 ≤ r.1, ∑ i : Fin n, b i r) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ i : Fin n, ∑ j : Fin n, w i j *
            (c {O i} * ∑ r : Fin n with j.1 ≤ r.1, ∑ s : Fin n, b s r) :=
            Finset.sum_comm
  have hRHS_eval :
      (∑ i : Fin n, ∑ r : Fin n,
        ((∑ j : Fin n with j.1 ≤ r.1,
            w i j * (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1))) -
          (∑ j : Fin n with j.1 ≤ r.1, ∑ s : Fin n, w s j * c {O s})) * b i r) =
      ∑ i : Fin n, ∑ j : Fin n, w i j *
        ((∑ r : Fin n with j.1 ≤ r.1,
            (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1)) * b i r) -
          c {O i} * (∑ r : Fin n with j.1 ≤ r.1, ∑ s : Fin n, b s r)) := by
    have hsub1 :
        (∑ i : Fin n, ∑ r : Fin n,
          ((∑ j : Fin n with j.1 ≤ r.1,
              w i j * (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1))) -
            (∑ j : Fin n with j.1 ≤ r.1, ∑ s : Fin n, w s j * c {O s})) * b i r) =
        (∑ i : Fin n, ∑ r : Fin n,
          (∑ j : Fin n with j.1 ≤ r.1,
            w i j * (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1))) * b i r) -
        (∑ i : Fin n, ∑ r : Fin n,
          (∑ j : Fin n with j.1 ≤ r.1, ∑ s : Fin n, w s j * c {O s}) * b i r) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hsub1, hRHS1, hRHS2]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hprimal :
      ∑ i : Fin n, ∑ j : Fin n, w i j *
        ((∑ r : Fin n with j.1 ≤ r.1,
            (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1)) * b i r) -
          c {O i} * (∑ r : Fin n with j.1 ≤ r.1, ∑ s : Fin n, b s r)) ≤
      (n : ℝ) * Δ := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, w i j *
          ((∑ r : Fin n with j.1 ≤ r.1,
              (c (prefixSet L (r.1 + 1)) - c (prefixSet L j.1)) * b i r) -
            c {O i} * (∑ r : Fin n with j.1 ≤ r.1, ∑ s : Fin n, b s r))
          ≤ ∑ i : Fin n, ∑ j : Fin n, w i j * Δ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left
                (simplified_lp_constraint L O b Δ i j (hconstraint i j))
                (hw_nonneg i j)
      _ = (∑ i : Fin n, ∑ j : Fin n, w i j) * Δ := by
            simp_rw [← Finset.sum_mul]
      _ ≤ (n : ℝ) * Δ := mul_le_mul_of_nonneg_right hw_total hΔ
  rw [hLHS_eval, hRHS_eval] at hsum_ineq
  linarith

/-- Specialization of `lp_dual_bound` to `Δ = 0`, establishing the 4-approximation LP bound
(`eq:lp4approx`, Proof of Theorem 1). -/
theorem lp_four_approx_bound {c : Finset (Fin n) → ℝ}
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    (L O : Equiv.Perm (Fin n)) (b : Fin n → Fin n → ℝ)
    (hb_nonneg : ∀ i r, 0 ≤ b i r)
    (hconstraint : ∀ i j : Fin n,
      ∑ r : Fin n with j.1 ≤ r.1, c (prefixSet L (r.1 + 1)) * ∑ s : Fin n, b s r ≤
        (c {O i} + c (prefixSet L j.1)) * (∑ r : Fin n with j.1 ≤ r.1, b i r) +
          ∑ r : Fin n with j.1 ≤ r.1,
            (c {O i} + c (prefixSet L (r.1 + 1))) * ∑ s ∈ Finset.univ.erase i, b s r) :
    (∑ r : Fin n, c (prefixSet L (r.1 + 1)) * ∑ s : Fin n, b s r) ≤
      4 * (∑ i : Fin n, c (prefixSet O (i.1 + 1)) * ∑ r : Fin n, b i r) := by
  have h := lp_dual_bound hc_mod hc_nonneg L O b hb_nonneg le_rfl
    (fun i j => by simpa using hconstraint i j)
  linarith

/-- Any insertion-locally-optimal permutation is a 4-approximation to Min-Sum Submodular Cover
(Proof of Theorem 1, Section 3.1). -/
theorem isFourApprox_of_isInsertionLocalOpt {u c : Finset (Fin n) → ℝ}
    (hu_mono : Monotone u) (hu_sub : IsSubmodular u) (hu_sup : IsSecondOrderSupermodular u)
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    {L : Equiv.Perm (Fin n)} (hopt : IsInsertionLocalOpt u c L) :
    IsApprox u c 4 L := by
  rw [isApprox_iff]
  intro O
  rw [objective_eq_sum_sharedUtility_local u c L O, objective_eq_sum_sharedUtility_opt u c L O]
  exact lp_four_approx_bound hc_mod hc_nonneg L O (sharedUtility u L O)
    (sharedUtility_nonneg hu_mono hu_sub L O)
    (lemma_localrule hu_mono hu_sup hc_mod hc_nonneg hopt O)

/-- Any move-locally-optimal permutation is a 4-approximation to Min-Sum Submodular Cover. -/
theorem isFourApprox_of_isMoveLocalOpt {u c : Finset (Fin n) → ℝ}
    (hu_mono : Monotone u) (hu_sub : IsSubmodular u) (hu_sup : IsSecondOrderSupermodular u)
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    {L : Equiv.Perm (Fin n)} (hopt : IsMoveLocalOpt u c L) :
    IsApprox u c 4 L :=
  isFourApprox_of_isInsertionLocalOpt hu_mono hu_sub hu_sup hc_mod hc_nonneg
    (hopt.toInsertionLocalOpt hu_mono hc_mod hc_nonneg)

/-- **Theorem 1** (`thm:4approx`, Section 3): for any monotone, submodular, second-order
supermodular utility function `u` and nonnegative modular cost function `c`, if Algorithm 1
(`localSearch`) converges before terminating within `T` iterations, then the permutation it
returns is a 4-approximation to Min-Sum Submodular Cover. -/
theorem theorem_4approx {u c : Finset (Fin n) → ℝ}
    (hu_mono : Monotone u) (hu_sub : IsSubmodular u) (hu_sup : IsSecondOrderSupermodular u)
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    {T : ℕ} {π : Equiv.Perm (Fin n)} (hconv : LocalSearchConverges u c T π) :
    IsApprox u c 4 (localSearch u c T π) :=
  isFourApprox_of_isMoveLocalOpt hu_mono hu_sub hu_sup hc_mod hc_nonneg
    (isMoveLocalOpt_of_localSearchConverges hconv)

end FourApprox

end Papers.arxiv_2209_03054
