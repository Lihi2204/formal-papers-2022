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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2209_03054.FourApprox
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Min-Sum Submodular Cover: Fact 3, Theorem 4, Appendix B, and Theorem 2

This module formalizes Section 3.2 and Appendix B (`app:mainproof`) of Lisa Hellerstein, Thomas
Lidbetter, and R. Teal Witter, *A Local Search Algorithm for the Min-Sum Submodular Cover Problem*
(`arXiv:2209.03054`):

* **Fact 3** (`fact:improvement`): one round of Algorithm 1 on an `M`-approximate permutation
  either certifies move-local optimality or reduces the approximation ratio to at most
  `M - (M - 4) / (2n)` (and indeed achieves `(M - (M - 4) / (2n))`-approximation unconditionally).
* **Theorem 4** (`thm:cost`, Non-Decreasing Cost): any permutation ordering elements in
  non-decreasing order of singleton cost `c({i})` is an `n`-approximation — proved both under the
  general monotone/subadditive hypotheses noted in Section 3.2 and specialized to modular costs.
* **Appendix B** (`app:mainproof`): closed-form solution of the recurrence `T(ℓ)` and proof that
  `2n log(d / ε)` rounds suffice to reach a `(4 + ε)`-approximation from a `d`-approximate
  starting permutation.
* **Theorem 2** (`thm:4epsapprox`): Algorithm 1 produces a `(4 + ε)`-approximate permutation
  within `⌈2n log(d / ε)⌉₊` rounds (and in particular after `⌈2n³ log(d / ε)⌉₊` iterations as
  written in Algorithm 1 and Theorem 2), and within `⌈2n log(n / ε)⌉₊` rounds when initialized
  with a non-decreasing cost permutation.

## Main definitions

* `Papers.arxiv_2209_03054.IsNonDecreasingCost`: predicate for permutations ordered in
  non-decreasing order of `c({π(i)})`.
* `Papers.arxiv_2209_03054.appendixRecurrence`: the recurrence `T(ℓ)` from Appendix B.

## Main results

* `Papers.arxiv_2209_03054.localSearchStep_progress`: exact per-round potential progress bound.
* `Papers.arxiv_2209_03054.fact_improvement`: Fact 3 (`fact:improvement`).
* `Papers.arxiv_2209_03054.theorem_cost_subadditive`, `Papers.arxiv_2209_03054.theorem_cost`:
  Theorem 4 (`thm:cost`) for subadditive and modular cost functions.
* `Papers.arxiv_2209_03054.appendixRecurrence_closed_form`,
  `Papers.arxiv_2209_03054.mul_log_div_sub_one_ge_one`,
  `Papers.arxiv_2209_03054.appendixRecurrence_ge_of_rounds`: Appendix B (`app:mainproof`).
* `Papers.arxiv_2209_03054.theorem_4epsapprox_of_rounds`,
  `Papers.arxiv_2209_03054.theorem_4epsapprox`,
  `Papers.arxiv_2209_03054.theorem_4epsapprox_from_nonDecreasingCost`: Theorem 2
  (`thm:4epsapprox`) and its non-decreasing-cost initialization corollary.
-/

public section

namespace Papers.arxiv_2209_03054

open Cslib.Algorithms.Lean.Submodular

/-! ### Fact 3 (`fact:improvement`): Per-Round Local Search Progress -/

section Improvement

variable {n : ℕ}

/-- Exact per-round progress inequality from the Munagala et al. LP dual bound:
for any permutation `π` and any reference permutation `σ`, one round of Algorithm 1 satisfies
`obj(π) - 4 * obj(σ) ≤ 2n * (obj(π) - obj(localSearchStep u c π))`. -/
theorem localSearchStep_progress {u c : Finset (Fin n) → ℝ}
    (hu_mono : Monotone u) (hu_sub : IsSubmodular u) (hu_sup : IsSecondOrderSupermodular u)
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    (π σ : Equiv.Perm (Fin n)) :
    objective u c π - 4 * objective u c σ ≤
      2 * (n : ℝ) * (objective u c π - objective u c (localSearchStep u c π)) := by
  set Δ : ℝ := objective u c π - objective u c (localSearchStep u c π)
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (objective_localSearchStep_le u c π)
  have hins : ∀ p j : Fin n, j < p → objective u c π ≤ Δ + pseudoObjective u c π (π p) j := by
    intro p j hjp
    have h1 := objective_localSearchStep_le_movePerm u c π p j
    have h2 := objective_movePerm_le_pseudoObjective hu_mono hc_mod hc_nonneg π hjp
    linarith
  have hbound := lp_dual_bound hc_mod hc_nonneg π σ (sharedUtility u π σ)
    (sharedUtility_nonneg hu_mono hu_sub π σ) hΔ
    (lemma_localrule_relaxed hu_mono hu_sup hc_mod hc_nonneg π σ hΔ hins)
  rw [← objective_eq_sum_sharedUtility_local u c π σ,
    ← objective_eq_sum_sharedUtility_opt u c π σ] at hbound
  linarith

/-- One-round contraction of the excess above `4 * obj(σ)`:
`obj(localSearchStep u c π) - 4 * obj(σ) ≤ (1 - 1 / (2n)) * (obj(π) - 4 * obj(σ))`. -/
theorem localSearchStep_excess_le {u c : Finset (Fin n) → ℝ}
    (hn : 0 < n)
    (hu_mono : Monotone u) (hu_sub : IsSubmodular u) (hu_sup : IsSecondOrderSupermodular u)
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    (π σ : Equiv.Perm (Fin n)) :
    objective u c (localSearchStep u c π) - 4 * objective u c σ ≤
      (1 - 1 / (2 * (n : ℝ))) * (objective u c π - 4 * objective u c σ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hprog := localSearchStep_progress hu_mono hu_sub hu_sup hc_mod hc_nonneg π σ
  have hdiv : (objective u c π - 4 * objective u c σ) / (2 * (n : ℝ)) ≤
      objective u c π - objective u c (localSearchStep u c π) :=
    (div_le_iff₀ h2n).mpr (by linarith)
  have hident : (1 - 1 / (2 * (n : ℝ))) * (objective u c π - 4 * objective u c σ) =
      (objective u c π - 4 * objective u c σ) -
        (objective u c π - 4 * objective u c σ) / (2 * (n : ℝ)) := by
    ring
  linarith

/-- **Fact 3** (`fact:improvement`, Section 3.2): if `0 < n` and `π` is an `M`-approximation to
Min-Sum Submodular Cover, then one round of Algorithm 1 yields an `(M - (M - 4) / (2n))`-
approximation (and returns `π` unchanged if and only if `π` is move-locally optimal). -/
theorem fact_improvement {u c : Finset (Fin n) → ℝ}
    (hn : 0 < n)
    (hu_mono : Monotone u) (hu_sub : IsSubmodular u) (hu_sup : IsSecondOrderSupermodular u)
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    {M : ℝ} {π : Equiv.Perm (Fin n)} (hM : IsApprox u c M π) :
    IsApprox u c (M - (M - 4) / (2 * (n : ℝ))) (localSearchStep u c π) := by
  rw [isApprox_iff]
  intro σ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hfactor : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    have hle : 1 / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hexcess := localSearchStep_excess_le hn hu_mono hu_sub hu_sup hc_mod hc_nonneg π σ
  have hMσ : objective u c π - 4 * objective u c σ ≤ (M - 4) * objective u c σ := by
    linarith [hM.le σ]
  have hmul : (1 - 1 / (2 * (n : ℝ))) * (objective u c π - 4 * objective u c σ) ≤
      (1 - 1 / (2 * (n : ℝ))) * ((M - 4) * objective u c σ) :=
    mul_le_mul_of_nonneg_left hMσ hfactor
  have hident : 4 * objective u c σ + (1 - 1 / (2 * (n : ℝ))) * ((M - 4) * objective u c σ) =
      (M - (M - 4) / (2 * (n : ℝ))) * objective u c σ := by
    ring
  linarith

/-- Explicit dichotomy wording of **Fact 3** (`fact:improvement`): one round of Algorithm 1 either
establishes move-local optimality of `π` or yields a strictly improving permutation that is an
`(M - (M - 4) / (2n))`-approximation. -/
theorem fact_improvement_dichotomy {u c : Finset (Fin n) → ℝ}
    (hn : 0 < n)
    (hu_mono : Monotone u) (hu_sub : IsSubmodular u) (hu_sup : IsSecondOrderSupermodular u)
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    {M : ℝ} {π : Equiv.Perm (Fin n)} (hM : IsApprox u c M π) :
    IsMoveLocalOpt u c π ∨
      (localSearchStep u c π ≠ π ∧
        IsApprox u c (M - (M - 4) / (2 * (n : ℝ))) (localSearchStep u c π)) := by
  by_cases hopt : IsMoveLocalOpt u c π
  · exact Or.inl hopt
  · refine Or.inr ⟨?_, fact_improvement hn hu_mono hu_sub hu_sup hc_mod hc_nonneg hM⟩
    intro heq
    exact hopt ((localSearchStep_eq_self_iff u c π).mp heq)

/-- Multi-round contraction of the excess above `4 * obj(σ)` after `t` iterations of Algorithm 1:
`obj(localSearch u c t π) - 4 * obj(σ) ≤ (1 - 1 / (2n))^t * (obj(π) - 4 * obj(σ))`. -/
theorem localSearch_excess_le {u c : Finset (Fin n) → ℝ}
    (hn : 0 < n)
    (hu_mono : Monotone u) (hu_sub : IsSubmodular u) (hu_sup : IsSecondOrderSupermodular u)
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    (π σ : Equiv.Perm (Fin n)) (t : ℕ) :
    objective u c (localSearch u c t π) - 4 * objective u c σ ≤
      (1 - 1 / (2 * (n : ℝ))) ^ t * (objective u c π - 4 * objective u c σ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hfactor : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    have hle : 1 / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  induction t with
  | zero => simp
  | succ k ih =>
    rw [localSearch_succ_right, pow_succ', mul_assoc]
    exact (localSearchStep_excess_le hn hu_mono hu_sub hu_sup hc_mod hc_nonneg
      (localSearch u c k π) σ).trans (mul_le_mul_of_nonneg_left ih hfactor)

end Improvement

/-! ### Theorem 4 (`thm:cost`): Non-Decreasing Cost Permutation -/

section NonDecreasingCost

variable {n : ℕ}

/-- A permutation `π` is a non-decreasing cost permutation (Section 3, line 400) if
`c({π(i)}) ≤ c({π(j)})` whenever `i ≤ j`. -/
def IsNonDecreasingCost (c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≤ j → c {π i} ≤ c {π j}

/-- Characterization of `IsNonDecreasingCost`. -/
theorem isNonDecreasingCost_iff {c : Finset (Fin n) → ℝ} {π : Equiv.Perm (Fin n)} :
    IsNonDecreasingCost c π ↔ ∀ i j : Fin n, i ≤ j → c {π i} ≤ c {π j} :=
  Iff.rfl

/-- Every cost function admits a non-decreasing cost permutation (via `Tuple.sort`). -/
theorem exists_isNonDecreasingCost (c : Finset (Fin n) → ℝ) :
    ∃ π : Equiv.Perm (Fin n), IsNonDecreasingCost c π := by
  refine ⟨Tuple.sort (fun i : Fin n => c {i}), ?_⟩
  intro i j hij
  exact Tuple.monotone_sort (fun x : Fin n => c {x}) hij

private theorem sum_Ico_partition (f : ℕ → ℝ) (m : ℕ → ℕ) (K : ℕ)
    (hm : ∀ i < K, m i ≤ m (i + 1)) :
    ∑ i ∈ Finset.range K, ∑ k ∈ Finset.Ico (m i) (m (i + 1)), f k =
      ∑ k ∈ Finset.Ico (m 0) (m K), f k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => hm i (Nat.lt_succ_of_lt hi))]
    have hm0 : m 0 ≤ m K := by
      clear ih
      induction K with
      | zero => exact le_rfl
      | succ r ihr =>
        exact (ihr (fun i hi => hm i (by omega))).trans (hm r (by omega))
    exact Finset.sum_Ico_consecutive f hm0 (hm K (Nat.lt_succ_self K))

private theorem prefixSet_image_perm (π σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (prefixSet (σ.trans π.symm) k).image π = prefixSet σ k := by
  ext x
  simp only [Finset.mem_image, mem_prefixSet_iff, Equiv.symm_trans_apply, Equiv.symm_symm]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨π.symm x, by simpa using hx, Equiv.apply_symm_apply π x⟩

private theorem objective_relabel (u c : Finset (Fin n) → ℝ) (π σ : Equiv.Perm (Fin n)) :
    objective (fun S => u (S.image π)) (fun S => c (S.image π)) (σ.trans π.symm) =
      objective u c σ := by
  rw [objective_eq_sum_sub, objective_eq_sum_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prefixSet_image_perm, prefixSet_image_perm]

private theorem theorem_cost_subadditive_id {u c : Finset (Fin n) → ℝ}
    (hu_mono : Monotone u)
    (hc_mono : Monotone c) (hc_sub : IsSubadditive c) (hc0 : c ∅ = 0)
    (hc_ord : ∀ i j : Fin n, i ≤ j → c {i} ≤ c {j})
    (O : Equiv.Perm (Fin n)) :
    objective u c (1 : Equiv.Perm (Fin n)) ≤ (n : ℝ) * objective u c O := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [objective_eq_sum_sub]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hne : ∀ k : ℕ, 0 < k → (prefixSet O k).Nonempty := by
    intro k hk
    exact ⟨O ⟨0, hn⟩, apply_mem_prefixSet_of_lt O hk⟩
  -- Define `m k = (max (prefixSet O k)) + 1` for `k ≥ 1` and `m 0 = 0`, matching `S'_j = [max S_j]`
  let m : ℕ → ℕ := fun k =>
    if hk : 0 < k then ((prefixSet O k).max' (hne k hk)).1 + 1 else 0
  let S' : ℕ → Finset (Fin n) := fun k => prefixSet (1 : Equiv.Perm (Fin n)) (m k)
  have hm0 : m 0 = 0 := by simp [m]
  have hmn : m n = n := by
    have hpos : 0 < n := hn
    simp only [m, hpos, ↓reduceDIte]
    have huniv : prefixSet O n = Finset.univ := prefixSet_eq_univ O le_rfl
    have hmax : (prefixSet O n).max' (hne n hpos) = ⟨n - 1, by omega⟩ := by
      apply le_antisymm
      · exact Fin.le_def.mpr (by dsimp; have := ((prefixSet O n).max' (hne n hpos)).2; omega)
      · exact Finset.le_max' (prefixSet O n) ⟨n - 1, by omega⟩
          (by rw [huniv]; exact Finset.mem_univ _)
    rw [hmax]
    dsimp
    omega
  have hm_mono : ∀ a b : ℕ, a ≤ b → m a ≤ m b := by
    intro a b hab
    by_cases ha : 0 < a
    · have hb : 0 < b := lt_of_lt_of_le ha hab
      simp only [m, ha, hb, ↓reduceDIte]
      have hmem : (prefixSet O a).max' (hne a ha) ∈ prefixSet O b :=
        prefixSet_mono O hab (Finset.max'_mem _ _)
      have hle := Finset.le_max' (prefixSet O b) _ hmem
      have hval := Fin.le_def.mp hle
      omega
    · have ha0 : a = 0 := by omega
      subst ha0
      simp [m]
  have hO_sub_S' : ∀ k : ℕ, prefixSet O k ⊆ S' k := by
    intro k x hx
    by_cases hk : 0 < k
    · have hle : x ≤ (prefixSet O k).max' (hne k hk) := Finset.le_max' (prefixSet O k) x hx
      have hval := Fin.le_def.mp hle
      rw [mem_prefixSet_iff]
      have hsymm : ((1 : Equiv.Perm (Fin n)).symm x).1 = x.1 := rfl
      rw [hsymm]
      simp only [m, hk, ↓reduceDIte]
      omega
    · have hk0 : k = 0 := by omega
      subst hk0
      simp at hx
  have hS'_0 : S' 0 = ∅ := by simp [S', hm0]
  have hS'_n : S' n = Finset.univ := by
    simp only [S', hmn]
    exact prefixSet_eq_univ (1 : Equiv.Perm (Fin n)) le_rfl
  -- Step 1: `objective u c 1 ≤ ∑ j : Fin n, c (S' (j + 1)) * (u (S' (j + 1)) - u (S' j))`.
  have hstep1 : objective u c (1 : Equiv.Perm (Fin n)) ≤
      ∑ j : Fin n, c (S' (j.1 + 1)) * (u (S' (j.1 + 1)) - u (S' j.1)) := by
    have hL : objective u c (1 : Equiv.Perm (Fin n)) =
        ∑ k ∈ Finset.Ico (m 0) (m n),
          c (prefixSet (1 : Equiv.Perm (Fin n)) (k + 1)) *
            (u (prefixSet (1 : Equiv.Perm (Fin n)) (k + 1)) -
              u (prefixSet (1 : Equiv.Perm (Fin n)) k)) := by
      rw [objective_eq_sum_sub, hm0, hmn]
      refine Finset.sum_nbij (fun i => i.1) ?_ ?_ ?_ ?_
      · intro i _; simp
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨⟨k, hk.2⟩, by simp, rfl⟩
      · intro _ _; rfl
    have hR : (∑ j : Fin n, c (S' (j.1 + 1)) * (u (S' (j.1 + 1)) - u (S' j.1))) =
        ∑ i ∈ Finset.range n,
          c (S' (i + 1)) * (u (S' (i + 1)) - u (S' i)) := by
      refine Finset.sum_nbij (fun j => j.1) ?_ ?_ ?_ ?_
      · intro j _; simp [Finset.mem_range]
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨⟨k, hk⟩, by simp, rfl⟩
      · intro _ _; rfl
    rw [hL, hR, ← sum_Ico_partition _ m n (fun i _ => hm_mono i (i + 1) (Nat.le_succ i))]
    refine Finset.sum_le_sum fun i _ => ?_
    have htel : u (S' (i + 1)) - u (S' i) =
        ∑ k ∈ Finset.Ico (m i) (m (i + 1)),
          (u (prefixSet (1 : Equiv.Perm (Fin n)) (k + 1)) -
            u (prefixSet (1 : Equiv.Perm (Fin n)) k)) :=
      (sum_range_sub_eq (g := fun k => u (prefixSet (1 : Equiv.Perm (Fin n)) k))
        (hm_mono i (i + 1) (Nat.le_succ i))).symm
    rw [htel, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have hc_le : c (prefixSet (1 : Equiv.Perm (Fin n)) (k + 1)) ≤ c (S' (i + 1)) :=
      hc_mono (prefixSet_mono (1 : Equiv.Perm (Fin n)) (by omega))
    have hu_nn : 0 ≤ u (prefixSet (1 : Equiv.Perm (Fin n)) (k + 1)) -
        u (prefixSet (1 : Equiv.Perm (Fin n)) k) :=
      sub_nonneg.mpr (hu_mono (prefixSet_mono (1 : Equiv.Perm (Fin n)) (Nat.le_succ k)))
    exact mul_le_mul_of_nonneg_right hc_le hu_nn
  -- Step 2: `∑ j, c(S'_{j+1}) (u(S'_{j+1}) - u(S'_j)) ≤ ∑ j, c(S'_{j+1}) (u(O_{j+1}) - u(O_j))`.
  have hstep2 :
      (∑ j : Fin n, c (S' (j.1 + 1)) * (u (S' (j.1 + 1)) - u (S' j.1))) ≤
      ∑ j : Fin n, c (S' (j.1 + 1)) * (u (prefixSet O (j.1 + 1)) - u (prefixSet O j.1)) := by
    rw [sum_chain_summation_by_parts (fun k => c (S' k)) (fun k => u (S' k)) (by rw [hS'_0, hc0]),
      sum_chain_summation_by_parts (fun k => c (S' k)) (fun k => u (prefixSet O k))
        (by rw [hS'_0, hc0])]
    rw [hS'_n, prefixSet_eq_univ O le_rfl]
    refine Finset.sum_le_sum fun j _ => ?_
    have hc_diff : 0 ≤ c (S' (j.1 + 1)) - c (S' j.1) :=
      sub_nonneg.mpr (hc_mono (prefixSet_mono (1 : Equiv.Perm (Fin n))
        (hm_mono j.1 (j.1 + 1) (Nat.le_succ j.1))))
    have hu_le : u Finset.univ - u (S' j.1) ≤ u Finset.univ - u (prefixSet O j.1) :=
      sub_le_sub_left (hu_mono (hO_sub_S' j.1)) _
    exact mul_le_mul_of_nonneg_left hu_le hc_diff
  -- Step 3: For each `j : Fin n`, `c (S' (j + 1)) ≤ n * c (prefixSet O (j + 1))`.
  have hcost_bound : ∀ j : Fin n, c (S' (j.1 + 1)) ≤ (n : ℝ) * c (prefixSet O (j.1 + 1)) := by
    intro j
    have hpos : 0 < j.1 + 1 := Nat.succ_pos j.1
    set xMax : Fin n := (prefixSet O (j.1 + 1)).max' (hne (j.1 + 1) hpos)
    have hxMax_mem : xMax ∈ prefixSet O (j.1 + 1) := Finset.max'_mem _ _
    have hxMax_le : c {xMax} ≤ c (prefixSet O (j.1 + 1)) :=
      hc_mono (Finset.singleton_subset_iff.mpr hxMax_mem)
    have hxMax_nn : 0 ≤ c {xMax} := by
      rw [← hc0]
      exact hc_mono (Finset.empty_subset _)
    have hcard_le : ((S' (j.1 + 1)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (S' (j.1 + 1))).trans (by simp)
    calc
      c (S' (j.1 + 1)) ≤ ∑ x ∈ S' (j.1 + 1), c {x} := hc_sub.le_sum_singleton hc0 _
      _ ≤ ∑ _x ∈ S' (j.1 + 1), c {xMax} := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [mem_prefixSet_iff] at hx
        have hsymm : ((1 : Equiv.Perm (Fin n)).symm x).1 = x.1 := rfl
        rw [hsymm] at hx
        simp only [m, hpos, ↓reduceDIte] at hx
        exact hc_ord x xMax (Fin.le_def.mpr (by omega))
      _ = ((S' (j.1 + 1)).card : ℝ) * c {xMax} := by simp
      _ ≤ (n : ℝ) * c {xMax} := mul_le_mul_of_nonneg_right hcard_le hxMax_nn
      _ ≤ (n : ℝ) * c (prefixSet O (j.1 + 1)) :=
        mul_le_mul_of_nonneg_left hxMax_le (Nat.cast_nonneg n)
  -- Step 4: Conclude by combining Steps 1–3.
  have hstep3 :
      (∑ j : Fin n, c (S' (j.1 + 1)) * (u (prefixSet O (j.1 + 1)) - u (prefixSet O j.1))) ≤
      (n : ℝ) * objective u c O := by
    rw [objective_eq_sum_sub, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hu_nn : 0 ≤ u (prefixSet O (j.1 + 1)) - u (prefixSet O j.1) :=
      sub_nonneg.mpr (hu_mono (prefixSet_mono O (Nat.le_succ j.1)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcost_bound j) hu_nn
  exact (hstep1.trans hstep2).trans hstep3

/-- **Theorem 4** (`thm:cost`, general subadditive version from Section 3.2, lines 854–859):
for any monotone utility function `u` and any monotone, subadditive, normalized cost function `c`,
any non-decreasing cost permutation is an `n`-approximation to Min-Sum Submodular Cover. -/
theorem theorem_cost_subadditive {u c : Finset (Fin n) → ℝ}
    (hu_mono : Monotone u)
    (hc_mono : Monotone c) (hc_sub : IsSubadditive c) (hc0 : c ∅ = 0)
    {π : Equiv.Perm (Fin n)} (hord : IsNonDecreasingCost c π) :
    IsApprox u c (n : ℝ) π := by
  rw [isApprox_iff]
  intro O
  set u' : Finset (Fin n) → ℝ := fun S => u (S.image π)
  set c' : Finset (Fin n) → ℝ := fun S => c (S.image π)
  have hu'_mono : Monotone u' := fun A B hAB => hu_mono (Finset.image_subset_image hAB)
  have hc'_mono : Monotone c' := fun A B hAB => hc_mono (Finset.image_subset_image hAB)
  have hc'_sub : IsSubadditive c' := by
    rw [isSubadditive_iff]
    intro A B
    dsimp only [c']
    rw [Finset.image_union]
    exact hc_sub.le_add _ _
  have hc'_0 : c' ∅ = 0 := by simp [c', hc0]
  have hc'_ord : ∀ i j : Fin n, i ≤ j → c' {i} ≤ c' {j} := by
    intro i j hij
    simpa [c'] using isNonDecreasingCost_iff.mp hord i j hij
  have h1 : objective u' c' (1 : Equiv.Perm (Fin n)) = objective u c π := by
    have h := objective_relabel u c π π
    rw [Equiv.self_trans_symm] at h
    exact h
  have h2 : objective u' c' (O.trans π.symm) = objective u c O :=
    objective_relabel u c π O
  have hmain := theorem_cost_subadditive_id hu'_mono hc'_mono hc'_sub hc'_0 hc'_ord (O.trans π.symm)
  rw [h1, h2] at hmain
  exact hmain

/-- **Theorem 4 (Non-Decreasing Cost)** (`thm:cost`, Section 3.2):
for any monotone utility function `u` and any nonnegative modular cost function `c`, a permutation
ordering the elements of `Fin n` in non-decreasing order of `c({i})` is an `n`-approximation to
Min-Sum Submodular Cover. -/
theorem theorem_cost {u c : Finset (Fin n) → ℝ}
    (hu_mono : Monotone u) (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    {π : Equiv.Perm (Fin n)} (hord : IsNonDecreasingCost c π) :
    IsApprox u c (n : ℝ) π :=
  theorem_cost_subadditive hu_mono (hc_mod.monotone_of_nonneg hc_nonneg)
    (hc_mod.subadditive fun i => hc_nonneg {i}) hc_mod.map_empty hord

end NonDecreasingCost

/-! ### Appendix B (`app:mainproof`) and Theorem 2 (`thm:4epsapprox`) -/

section Convergence

variable {n : ℕ}

/-- The recurrence relation `T(ℓ)` from Appendix B (`app:mainproof`, lines 1018–1025):
`T(0) = 4 + ε` and `T(ℓ) = (2n / (2n - 1)) T(ℓ - 1) - 4 / (2n - 1)`. -/
noncomputable def appendixRecurrence (n : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => 4 + ε
  | l + 1 =>
      (2 * (n : ℝ) / (2 * (n : ℝ) - 1)) * appendixRecurrence n ε l - 4 / (2 * (n : ℝ) - 1)

@[simp]
theorem appendixRecurrence_zero (n : ℕ) (ε : ℝ) : appendixRecurrence n ε 0 = 4 + ε := by
  unfold appendixRecurrence
  rfl

/-- Closed form of the Appendix B recurrence (`app:mainproof`, line 1030):
`T(ℓ) = ε * (2n / (2n - 1)) ^ ℓ + 4` for `n > 0`. -/
theorem appendixRecurrence_closed_form (hn : 0 < n) (ε : ℝ) (l : ℕ) :
    appendixRecurrence n ε l = ε * (2 * (n : ℝ) / (2 * (n : ℝ) - 1)) ^ l + 4 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
  induction l with
  | zero =>
    rw [appendixRecurrence_zero]
    ring
  | succ k ih =>
    unfold appendixRecurrence
    rw [ih, pow_succ]
    field_simp [hden]
    ring

/-- Analytic inequality from Appendix B (`app:mainproof`, line 1047):
for every `x > 1`, `1 ≤ x * log (x / (x - 1))`. -/
theorem mul_log_div_sub_one_ge_one {x : ℝ} (hx : 1 < x) :
    1 ≤ x * Real.log (x / (x - 1)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hpos : 0 < (x - 1) / x := div_pos hx1 hx0
  have hexp : (x - 1) / x ≤ Real.exp (-(1 / x)) := by
    have h := Real.add_one_le_exp (-(1 / x))
    have heq : -(1 / x) + 1 = (x - 1) / x := by
      field_simp [ne_of_gt hx0]
      ring
    linarith
  have hlog : Real.log ((x - 1) / x) ≤ -(1 / x) := by
    calc
      Real.log ((x - 1) / x) ≤ Real.log (Real.exp (-(1 / x))) :=
        Real.log_le_log hpos hexp
      _ = -(1 / x) := Real.log_exp _
  have hinv : Real.log (x / (x - 1)) = -Real.log ((x - 1) / x) := by
    rw [← Real.log_inv, inv_div]
  have hdiv : 1 / x ≤ Real.log (x / (x - 1)) := by linarith
  calc
    (1 : ℝ) = x * (1 / x) := by field_simp [ne_of_gt hx0]
    _ ≤ x * Real.log (x / (x - 1)) := mul_le_mul_of_nonneg_left hdiv (le_of_lt hx0)

/-- Appendix B round bound (`app:mainproof`, line 1051):
for `n > 0`, `ε > 0`, `d > 0`, and any integer `l ≥ 2n * log (d / ε)`, we have
`d ≤ appendixRecurrence n ε l`. -/
theorem appendixRecurrence_ge_of_rounds (hn : 0 < n) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    {l : ℕ} (hl : 2 * (n : ℝ) * Real.log (d / ε) ≤ (l : ℝ)) :
    d ≤ appendixRecurrence n ε l := by
  rw [appendixRecurrence_closed_form hn]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h2n_gt : (1 : ℝ) < 2 * (n : ℝ) := by linarith
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have hratio_pos : (0 : ℝ) < 2 * (n : ℝ) / (2 * (n : ℝ) - 1) := by
    exact div_pos h2n_pos (by linarith)
  have hratio_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) / (2 * (n : ℝ) - 1) := by
    rw [one_le_div (by linarith)]
    linarith
  by_cases hde : d ≤ ε
  · have hpow : (1 : ℝ) ≤ (2 * (n : ℝ) / (2 * (n : ℝ) - 1)) ^ l := one_le_pow₀ hratio_ge1
    nlinarith
  · push Not at hde
    have hlog_pos : 0 < Real.log (d / ε) := Real.log_pos ((one_lt_div hε).mpr hde)
    have hlog_step : 1 / (2 * (n : ℝ)) ≤ Real.log (2 * (n : ℝ) / (2 * (n : ℝ) - 1)) := by
      have h := mul_log_div_sub_one_ge_one h2n_gt
      exact (div_le_iff₀ h2n_pos).mpr (by linarith)
    have hexp_arg : Real.log (d / ε) ≤ (l : ℝ) * Real.log (2 * (n : ℝ) / (2 * (n : ℝ) - 1)) := by
      calc
        Real.log (d / ε) = (2 * (n : ℝ) * Real.log (d / ε)) * (1 / (2 * (n : ℝ))) := by
          field_simp [ne_of_gt h2n_pos]
        _ ≤ (l : ℝ) * (1 / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hl (by positivity)
        _ ≤ (l : ℝ) * Real.log (2 * (n : ℝ) / (2 * (n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hlog_step (Nat.cast_nonneg l)
    have hpow_eq : (2 * (n : ℝ) / (2 * (n : ℝ) - 1)) ^ l =
        Real.exp ((l : ℝ) * Real.log (2 * (n : ℝ) / (2 * (n : ℝ) - 1))) := by
      rw [Real.exp_nat_mul, Real.exp_log hratio_pos]
    have hpow_ge : d / ε ≤ (2 * (n : ℝ) / (2 * (n : ℝ) - 1)) ^ l := by
      rw [hpow_eq, ← Real.exp_log (div_pos hd hε)]
      exact Real.exp_le_exp.mpr hexp_arg
    have hmul : d ≤ ε * (2 * (n : ℝ) / (2 * (n : ℝ) - 1)) ^ l := by
      have := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hε)
      rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at this
    linarith

/-- Sharp round bound for **Theorem 2** (`thm:4epsapprox` + Appendix B `app:mainproof`):
for `n > 0`, `ε > 0`, a `d`-approximate initial permutation `π`, and any iteration budget `T : ℕ`
satisfying `2n * log (d / ε) ≤ T`, Algorithm 1 (`localSearch u c T π`) outputs a `(4 + ε)`-
approximation (whether or not it converges early). -/
theorem theorem_4epsapprox_of_rounds {u c : Finset (Fin n) → ℝ}
    (hn : 0 < n)
    (hu_mono : Monotone u) (hu_sub : IsSubmodular u) (hu_sup : IsSecondOrderSupermodular u)
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    {ε d : ℝ} (hε : 0 < ε)
    {π : Equiv.Perm (Fin n)} (hd : IsApprox u c d π)
    {T : ℕ} (hT : 2 * (n : ℝ) * Real.log (d / ε) ≤ (T : ℝ)) :
    IsApprox u c (4 + ε) (localSearch u c T π) := by
  by_cases hd_le : d ≤ 4 + ε
  · exact (hd.mono hd_le hu_mono hc_nonneg).of_objective_le (objective_localSearch_le u c T π)
  · push Not at hd_le
    have hd_pos : 0 < d := by linarith
    have hd4_pos : 0 < d - 4 := by linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
    have hbase_nn : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
      have : 1 / (2 * (n : ℝ)) ≤ 1 := (div_le_one h2n_pos).mpr (by linarith)
      linarith
    have hbase_exp : 1 - 1 / (2 * (n : ℝ)) ≤ Real.exp (-(1 / (2 * (n : ℝ)))) := by
      have h := Real.add_one_le_exp (-(1 / (2 * (n : ℝ))))
      linarith
    have hpow_le : (1 - 1 / (2 * (n : ℝ))) ^ T ≤ ε / d := by
      calc
        (1 - 1 / (2 * (n : ℝ))) ^ T
            ≤ (Real.exp (-(1 / (2 * (n : ℝ))))) ^ T := pow_le_pow_left₀ hbase_nn hbase_exp T
        _ = Real.exp (-((T : ℝ) / (2 * (n : ℝ)))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        _ ≤ Real.exp (-Real.log (d / ε)) := by
          refine Real.exp_le_exp.mpr ?_
          have hdiv : Real.log (d / ε) ≤ (T : ℝ) / (2 * (n : ℝ)) :=
            (le_div_iff₀ h2n_pos).mpr (by linarith)
          linarith
        _ = ε / d := by
          rw [Real.exp_neg, Real.exp_log (div_pos hd_pos hε), inv_div]
    rw [isApprox_iff]
    intro σ
    have hobj_nn : 0 ≤ objective u c σ := objective_nonneg hu_mono hc_nonneg σ
    have hexcess := localSearch_excess_le hn hu_mono hu_sub hu_sup hc_mod hc_nonneg π σ T
    have hinit : objective u c π - 4 * objective u c σ ≤ (d - 4) * objective u c σ := by
      linarith [hd.le σ]
    have h1 : objective u c (localSearch u c T π) - 4 * objective u c σ ≤
        (1 - 1 / (2 * (n : ℝ))) ^ T * ((d - 4) * objective u c σ) :=
      hexcess.trans (mul_le_mul_of_nonneg_left hinit (pow_nonneg hbase_nn T))
    have h2 : (1 - 1 / (2 * (n : ℝ))) ^ T * ((d - 4) * objective u c σ) ≤
        (ε / d) * ((d - 4) * objective u c σ) :=
      mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (le_of_lt hd4_pos) hobj_nn)
    have h3 : (ε / d) * (d - 4) ≤ ε := by
      have heq : (ε / d) * (d - 4) = ε - 4 * ε / d := by
        field_simp [ne_of_gt hd_pos]
      have h4 : 0 ≤ 4 * ε / d := by positivity
      linarith
    have h4 : (ε / d) * ((d - 4) * objective u c σ) ≤ ε * objective u c σ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 hobj_nn
    linarith

/-- **Theorem 2** (`thm:4epsapprox`, Section 3): for `n > 0`, `ε > 0`, monotone submodular
second-order supermodular `u`, nonnegative modular `c`, and a `d`-approximate initial permutation
`π`, running Algorithm 1 for `⌈2 n³ log (d / ε)⌉₊` iterations returns a `(4 + ε)`-approximation
to Min-Sum Submodular Cover. -/
theorem theorem_4epsapprox {u c : Finset (Fin n) → ℝ}
    (hn : 0 < n)
    (hu_mono : Monotone u) (hu_sub : IsSubmodular u) (hu_sup : IsSecondOrderSupermodular u)
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    {ε d : ℝ} (hε : 0 < ε)
    {π : Equiv.Perm (Fin n)} (hd : IsApprox u c d π) :
    IsApprox u c (4 + ε) (localSearch u c ⌈2 * (n : ℝ) ^ 3 * Real.log (d / ε)⌉₊ π) := by
  by_cases hd_le : d ≤ 4 + ε
  · exact (hd.mono hd_le hu_mono hc_nonneg).of_objective_le (objective_localSearch_le u c _ π)
  · push Not at hd_le
    have hlog_nn : 0 ≤ Real.log (d / ε) :=
      Real.log_nonneg (le_of_lt ((one_lt_div hε).mpr (by linarith)))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hcube : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    have hT : 2 * (n : ℝ) * Real.log (d / ε) ≤
        (⌈2 * (n : ℝ) ^ 3 * Real.log (d / ε)⌉₊ : ℝ) := by
      calc
        2 * (n : ℝ) * Real.log (d / ε) ≤ 2 * (n : ℝ) ^ 3 * Real.log (d / ε) := by nlinarith
        _ ≤ (⌈2 * (n : ℝ) ^ 3 * Real.log (d / ε)⌉₊ : ℝ) := Nat.le_ceil _
    exact theorem_4epsapprox_of_rounds hn hu_mono hu_sub hu_sup hc_mod hc_nonneg hε hd hT

/-- Corollary combining **Theorem 2** and **Theorem 4** (Introduction & Proof of Theorem 2):
initializing Algorithm 1 with any non-decreasing cost permutation produces a `(4 + ε)`-
approximation within `⌈2n log (n / ε)⌉₊` rounds (and hence `O(n³ log (n / ε))` time). -/
theorem theorem_4epsapprox_from_nonDecreasingCost {u c : Finset (Fin n) → ℝ}
    (hn : 0 < n)
    (hu_mono : Monotone u) (hu_sub : IsSubmodular u) (hu_sup : IsSecondOrderSupermodular u)
    (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    {ε : ℝ} (hε : 0 < ε)
    {π : Equiv.Perm (Fin n)} (hord : IsNonDecreasingCost c π) :
    IsApprox u c (4 + ε) (localSearch u c ⌈2 * (n : ℝ) * Real.log ((n : ℝ) / ε)⌉₊ π) :=
  theorem_4epsapprox_of_rounds hn hu_mono hu_sub hu_sup hc_mod hc_nonneg hε
    (theorem_cost hu_mono hc_mod hc_nonneg hord) (Nat.le_ceil _)

end Convergence

end Papers.arxiv_2209_03054
