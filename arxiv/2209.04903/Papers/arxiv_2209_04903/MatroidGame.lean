module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Cores of Games via
   Total Dual Integrality, with Applications to Perfect Graphs and Polymatroids",
   arXiv:2209.04903, https://arxiv.org/abs/2209.04903. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Loop
public import PaperLib.Combinatorics.Matroid.Rank
public import Papers.arxiv_2209_04903.TUMAndTDI

import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Matroid Independent Set Game and Polymatroid Total Dual Integrality

This module formalizes Section 5 of Vijay V. Vazirani, *Cores of Games via Total Dual
Integrality, with Applications to Perfect Graphs and Polymatroids* (`arXiv:2209.04903`),
under standard Lean axioms:

- **Preliminaries & Definition 12** (`\label{def.matroid-game}`, `main.tex:746-756`): matroid
  rank submodularity (`matroid_rk_submodular`, reusing `PaperLib.Combinatorics.Matroid.Rank`),
  maximum-weight independent set worth (`matroidWorth`, `matroidWorthOn`), and the Edmonds
  greedy primal–dual construction (`exists_greedy_primal_dual`).
- **Polymatroid LP & TDI** (`\label{eq.matroid-primal}`,
  `main.tex:757-775`): explicit greedy telescoping dual (`matroidGreedyDual`), total dual
  integrality of the polymatroid constraint system (`matroidLP_isTDINonneg`, `matroidLP_isTDI`),
  integrality of the extreme points of the polymatroid (`extremePoints_polymatroid`), and exact
  primal-dual strong duality for arbitrary nonnegative real weights.
- **Top-down allocation, Definition 13, Theorem 4, and Corollary 2** (`main.tex:783-840`):
  - Formalization notes & compiling counterexamples:
    1. `matroid_literal_unweighted_sat_counterexample` shows that the literal unweighted
       satisfaction `∑ S, y S` in `main.tex:795, 802` fails both directions of Theorem 4 on the
       loopless uniform matroid `U_{2,2}` with unit weights; the proof in `main.tex:822, 826`
       uses the rank-weighted dual objective `∑ S, r(S) * y_S` and `∑ S', r(S') * z_{S'}`.
    2. `matroid_loop_counterexample` shows that even under rank-weighted satisfaction, a loop `e`
       with positive weight `w e > 0` breaks the `(⇒)` direction of Theorem 4.
  - Sharp repaired characterizations:
    - `isMatroidDualOptimal_imp_inMatroidCore`: every optimal dual solution lies in the
      rank-weighted core for *every* finite matroid (even with loops) and `0 ≤ w`.
    - `inMatroidCore_iff_isMatroidDualOptimal` (sharp condition `∀ e, M.IsLoop e → w e = 0`) and
      `inMatroidCore_iff_isMatroidDualOptimal_of_loopless` (for `[M.Loopless]`).
    - `matroidCore_nonempty` (Corollary 2): the rank-weighted core is nonempty for every finite
      matroid and nonnegative weight function.
-/

public section

namespace Papers.arxiv_2209_04903

open Matrix

/-! ## Preliminaries and Definition 12: The Matroid Independent Set Game -/

/-- Submodularity of the matroid rank function (`main.tex:747`):
`r(S ∩ T) + r(S ∪ T) ≤ r(S) + r(T)`, directly reusing `PaperLib.Combinatorics.Matroid.Rank`. -/
theorem matroid_rk_submodular {U : Type*} [Finite U] [DecidableEq U] (M : Matroid U)
    (S T : Finset U) :
    M.rk ((S ∩ T : Finset U) : Set U) + M.rk ((S ∪ T : Finset U) : Set U) ≤
      M.rk (S : Set U) + M.rk (T : Set U) := by
  have : M.RankFinite := inferInstance
  simpa only [Finset.coe_inter, Finset.coe_union] using M.rk_submod (S : Set U) (T : Set U)

/-- Worth of sub-coalition `T ⊆ U` in the matroid independent set game: maximum total weight of
an independent set `I ⊆ T` (`main.tex:753-756`, `main.tex:810`). -/
noncomputable def matroidWorthOn {U : Type*} (M : Matroid U) (w : U → ℝ) (T : Finset U) : ℝ := by
  classical
  let ind : Finset (Finset U) := T.powerset.filter fun I : Finset U ↦ M.Indep (I : Set U)
  have hne : ind.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  exact ind.sup' hne fun I ↦ ∑ e ∈ I, w e

/-- **Definition 12** (`\label{def.matroid-game}`, `main.tex:753-756`): the worth of the matroid
independent set game, equal to the weight of a maximum-weight independent set in `M`. -/
noncomputable def matroidWorth {U : Type*} [Fintype U] (M : Matroid U) (w : U → ℝ) : ℝ :=
  matroidWorthOn M w Finset.univ

/-- Every independent set `I ⊆ T` has total weight at most `matroidWorthOn M w T`. -/
theorem sum_le_matroidWorthOn {U : Type*} {M : Matroid U} {w : U → ℝ} {T I : Finset U}
    (hIT : I ⊆ T) (hI : M.Indep (I : Set U)) :
    ∑ e ∈ I, w e ≤ matroidWorthOn M w T := by
  classical
  unfold matroidWorthOn
  exact Finset.le_sup' (fun S : Finset U ↦ ∑ e ∈ S, w e)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIT, hI⟩)

/-- There exists an independent set `I ⊆ T` attaining `matroidWorthOn M w T`. -/
theorem exists_indep_eq_matroidWorthOn {U : Type*} (M : Matroid U) (w : U → ℝ) (T : Finset U) :
    ∃ I : Finset U, I ⊆ T ∧ M.Indep (I : Set U) ∧ ∑ e ∈ I, w e = matroidWorthOn M w T := by
  classical
  unfold matroidWorthOn
  obtain ⟨I, hI, hEq⟩ := Finset.exists_mem_eq_sup'
    (s := T.powerset.filter fun I : Finset U ↦ M.Indep (I : Set U))
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
    (fun I : Finset U ↦ ∑ e ∈ I, w e)
  obtain ⟨hpow, hind⟩ := Finset.mem_filter.mp hI
  exact ⟨I, Finset.mem_powerset.mp hpow, hind, hEq.symm⟩

/-- For a nonloop `e` with `0 ≤ w e`, `matroidWorthOn M w {e} = w e` (`main.tex:831`). -/
theorem matroidWorthOn_singleton_of_nonloop {U : Type*} {M : Matroid U} {w : U → ℝ} {e : U}
    (he : M.IsNonloop e) (hw : 0 ≤ w e) :
    matroidWorthOn M w {e} = w e := by
  apply le_antisymm
  · obtain ⟨I, hIsub, -, hEq⟩ := exists_indep_eq_matroidWorthOn M w {e}
    rw [← hEq]
    rcases Finset.subset_singleton_iff.mp hIsub with rfl | rfl
    · simpa using hw
    · simp
  · have hind : M.Indep (({e} : Finset U) : Set U) := by simpa using he.indep
    simpa using sum_le_matroidWorthOn (Finset.Subset.refl {e}) hind

/-- For a loop `e`, `matroidWorthOn M w {e} = 0`. -/
theorem matroidWorthOn_singleton_of_loop {U : Type*} {M : Matroid U} {w : U → ℝ} {e : U}
    (he : M.IsLoop e) :
    matroidWorthOn M w {e} = 0 := by
  obtain ⟨I, hIsub, hIind, hEq⟩ := exists_indep_eq_matroidWorthOn M w {e}
  rw [← hEq]
  rcases Finset.subset_singleton_iff.mp hIsub with rfl | rfl
  · simp
  · exfalso
    have : M.Indep ({e} : Set U) := by simpa using hIind
    exact he.dep.not_indep this

/-! ## Primal & Dual LPs (`eq.matroid-primal`, `eq.matroid-dual`) and Weak Duality -/

/-- The polymatroid polytope defined by LP (`\label{eq.matroid-primal}`, `main.tex:759-767`). -/
def polymatroid {U : Type*} (M : Matroid U) : Set (U → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ ∀ S : Finset U, ∑ e ∈ S, x e ≤ (M.rk (S : Set U) : ℝ)}

/-- The subset–element `0/1` incidence matrix of `U`. -/
def subsetIncidenceMatrix {U : Type*} [DecidableEq U] : Matrix (Finset U) U ℤ :=
  Matrix.of fun S e ↦ if e ∈ S then 1 else 0

/-- Dual feasibility for LP (`\label{eq.matroid-dual}`, `main.tex:769-775`). -/
def IsMatroidDualFeasible {U : Type*} [Fintype U] [DecidableEq U]
    (w : U → ℝ) (y : Finset U → ℝ) : Prop :=
  (∀ S, 0 ≤ y S) ∧ ∀ e : U, w e ≤ ∑ S : Finset U, if e ∈ S then y S else 0

/-- Dual optimality for LP (`\label{eq.matroid-dual}`, `main.tex:769-775`). -/
def IsMatroidDualOptimal {U : Type*} [Fintype U] [DecidableEq U] (M : Matroid U) (w : U → ℝ)
    (y : Finset U → ℝ) : Prop :=
  IsMatroidDualFeasible w y ∧
    ∀ y', IsMatroidDualFeasible w y' →
      ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y S ≤
        ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y' S

/-- Weak duality for LP and LP. -/
theorem matroidLP_weak_duality {U : Type*} [Fintype U] [DecidableEq U] {M : Matroid U} {w : U → ℝ}
    {x : U → ℝ} {y : Finset U → ℝ}
    (hx : x ∈ polymatroid M) (hy : IsMatroidDualFeasible w y) :
    ∑ e : U, w e * x e ≤ ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y S := by
  calc
    ∑ e : U, w e * x e ≤ ∑ e : U, (∑ S : Finset U, if e ∈ S then y S else 0) * x e :=
      Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (hy.2 e) (hx.1 e)
    _ = ∑ e : U, ∑ S : Finset U, if e ∈ S then y S * x e else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
    _ = ∑ S : Finset U, ∑ e : U, if e ∈ S then y S * x e else 0 := Finset.sum_comm
    _ = ∑ S : Finset U, (∑ e ∈ S, x e) * y S := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun e : U ↦ e ∈ S) = S := by ext e; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
    _ ≤ ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y S :=
      Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right (hx.2 S) (hy.1 S)

/-- Weak duality on any sub-coalition `T ⊆ U`: any nonnegative subset allocation `z` covering
every `e ∈ T` bounds `matroidWorthOn M w T` by `∑ S, M.rk S * z S`. -/
private lemma matroidWorthOn_le_of_dual {U : Type*} [Fintype U] [DecidableEq U]
    {M : Matroid U} {w : U → ℝ} {T : Finset U} {z : Finset U → ℝ}
    (hz0 : ∀ S, 0 ≤ z S)
    (hzcov : ∀ e ∈ T, w e ≤ ∑ S : Finset U, if e ∈ S then z S else 0) :
    matroidWorthOn M w T ≤ ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * z S := by
  have : M.RankFinite := inferInstance
  obtain ⟨I, hIT, hIind, hIeq⟩ := exists_indep_eq_matroidWorthOn M w T
  rw [← hIeq]
  calc
    ∑ e ∈ I, w e ≤ ∑ e ∈ I, ∑ S : Finset U, if e ∈ S then z S else 0 :=
      Finset.sum_le_sum fun e he ↦ hzcov e (hIT he)
    _ = ∑ S : Finset U, ∑ e ∈ I, if e ∈ S then z S else 0 := Finset.sum_comm
    _ ≤ ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * z S := by
      refine Finset.sum_le_sum fun S _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hIS_ind : M.Indep ((I.filter fun e ↦ e ∈ S : Finset U) : Set U) :=
        hIind.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      have hIS_sub : ((I.filter fun e ↦ e ∈ S : Finset U) : Set U) ⊆ (S : Set U) := by
        intro e he
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      have hcard_le : (I.filter fun e ↦ e ∈ S).card ≤ M.rk (S : Set U) := by
        have h1 : (I.filter fun e ↦ e ∈ S).card =
            M.rk ((I.filter fun e ↦ e ∈ S : Finset U) : Set U) := by
          rw [hIS_ind.rk_eq_ncard, Set.ncard_coe_finset]
        rw [h1]
        exact M.rk_mono hIS_sub
      have hcardR : ((I.filter fun e ↦ e ∈ S).card : ℝ) ≤ (M.rk (S : Set U) : ℝ) := by
        exact_mod_cast hcard_le
      exact mul_le_mul_of_nonneg_right hcardR (hz0 S)

/-! ## Greedy Algorithm, Explicit Optimal Dual, TDI, and Polymatroid Integrality -/

private lemma abel_summation {n : ℕ} (r : ℕ → ℝ) (hr0 : r 0 = 0) (v : Fin n → ℝ) :
    (∑ j : Fin n, r (j.val + 1) *
        (if h : j.val + 1 < n then v j - v ⟨j.val + 1, h⟩ else v j)) =
      ∑ j : Fin n, v j * (r (j.val + 1) - r j.val) := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      simp [hr0]
      ring
    | succ k =>
      let v' : Fin (k + 1) → ℝ := fun j ↦ v j.castSucc
      have hih := ih v'
      conv_lhs => rw [Fin.sum_univ_castSucc]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      have hlastL : (if h : (Fin.last (k + 1)).val + 1 < k + 2 then
          v (Fin.last (k + 1)) - v ⟨(Fin.last (k + 1)).val + 1, h⟩
          else v (Fin.last (k + 1))) = v (Fin.last (k + 1)) := by
        simp
      rw [hlastL]
      have hsplit : (∑ j : Fin (k + 1), r (j.castSucc.val + 1) *
          (if h : j.castSucc.val + 1 < k + 2 then
            v j.castSucc - v ⟨j.castSucc.val + 1, h⟩ else v j.castSucc)) =
          (∑ j : Fin (k + 1), r (j.val + 1) *
            (if h : j.val + 1 < k + 1 then v' j - v' ⟨j.val + 1, h⟩ else v' j)) -
          r (k + 1) * v (Fin.last (k + 1)) := by
        have hstep : ∀ j : Fin (k + 1),
            r (j.castSucc.val + 1) *
              (if h : j.castSucc.val + 1 < k + 2 then
                v j.castSucc - v ⟨j.castSucc.val + 1, h⟩ else v j.castSucc) =
            r (j.val + 1) *
              (if h : j.val + 1 < k + 1 then v' j - v' ⟨j.val + 1, h⟩ else v' j) -
            if j = Fin.last k then r (k + 1) * v (Fin.last (k + 1)) else 0 := by
          intro j
          have hjlt : j.val + 1 < k + 2 := by omega
          simp only [Fin.val_castSucc, hjlt, ↓reduceDIte]
          by_cases hjk : j.val + 1 < k + 1
          · have hne : j ≠ Fin.last k := by
              intro h; subst h; simp at hjk
            simp only [hjk, ↓reduceDIte, hne, ↓reduceIte, sub_zero, v']
            rfl
          · have hjeq : j = Fin.last k := Fin.ext (by simp; omega)
            subst hjeq
            simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, v']
            have hlast : (⟨k + 1, hjlt⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext rfl
            rw [hlast]
            ring
        rw [Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_sub_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsplit, hih]
      simp only [Fin.val_last, Fin.val_castSucc, v']
      ring

private lemma telescope_tail_sum {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, if i.val ≤ j.val then
      (if h : j.val + 1 < n then v j - v ⟨j.val + 1, h⟩ else v j) else 0) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases m with
    | zero =>
      fin_cases i
      simp
    | succ k =>
      by_cases hi : i = Fin.last (k + 1)
      · subst hi
        rw [Fin.sum_univ_castSucc]
        have hprev : ∑ j : Fin (k + 1), (if (Fin.last (k + 1)).val ≤ j.castSucc.val then
            (if h : j.castSucc.val + 1 < k + 2 then
              v j.castSucc - v ⟨j.castSucc.val + 1, h⟩ else v j.castSucc) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hnot : ¬ (k + 1 ≤ j.val) := by omega
          simp [hnot]
        rw [hprev, zero_add]
        simp
      · have hilt : i.val < k + 1 := by
          have := i.isLt
          have hne : i.val ≠ k + 1 := fun h ↦ hi (Fin.ext h)
          omega
        let i' : Fin (k + 1) := ⟨i.val, hilt⟩
        let v' : Fin (k + 1) → ℝ := fun j ↦ v j.castSucc
        have hih := ih v' i'
        rw [Fin.sum_univ_castSucc]
        have hlast : (if i.val ≤ (Fin.last (k + 1)).val then
            (if h : (Fin.last (k + 1)).val + 1 < k + 2 then
              v (Fin.last (k + 1)) - v ⟨(Fin.last (k + 1)).val + 1, h⟩
              else v (Fin.last (k + 1))) else 0) = v (Fin.last (k + 1)) := by
          simp [le_of_lt hilt]
        rw [hlast]
        have hsplit : (∑ j : Fin (k + 1), if i.val ≤ j.castSucc.val then
            (if h : j.castSucc.val + 1 < k + 2 then
              v j.castSucc - v ⟨j.castSucc.val + 1, h⟩ else v j.castSucc) else 0) =
            (∑ j : Fin (k + 1), if i'.val ≤ j.val then
              (if h : j.val + 1 < k + 1 then v' j - v' ⟨j.val + 1, h⟩ else v' j) else 0) -
            v (Fin.last (k + 1)) := by
          have hstep : ∀ j : Fin (k + 1),
              (if i.val ≤ j.castSucc.val then
                (if h : j.castSucc.val + 1 < k + 2 then
                  v j.castSucc - v ⟨j.castSucc.val + 1, h⟩ else v j.castSucc) else 0) =
              (if i'.val ≤ j.val then
                (if h : j.val + 1 < k + 1 then v' j - v' ⟨j.val + 1, h⟩ else v' j) else 0) -
              (if j = Fin.last k then v (Fin.last (k + 1)) else 0) := by
            intro j
            have hjlt : j.val + 1 < k + 2 := by omega
            simp only [Fin.val_castSucc, hjlt, ↓reduceDIte]
            by_cases hjk : j.val + 1 < k + 1
            · have hne : j ≠ Fin.last k := fun h ↦ by subst h; simp at hjk
              simp only [hjk, ↓reduceDIte, hne, ↓reduceIte, sub_zero, i', v']
              rfl
            · have hjeq : j = Fin.last k := Fin.ext (by simp; omega)
              subst hjeq
              have hik : i.val ≤ k := by omega
              have hlasteq : (⟨k + 1, hjlt⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext rfl
              simp only [Fin.val_last, hik, ↓reduceIte, lt_self_iff_false, ↓reduceDIte, i', v',
                hlasteq]
          rw [Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_sub_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsplit, hih]
        have hvi : v' i' = v i := by
          dsimp only [v', i']
          congr 1
        rw [hvi]
        ring

/-- **Edmonds Greedy Primal–Dual Construction** (`main.tex:749`, `main.tex:767`): for any finite
matroid `M` on `U` and any real weight vector `w : U → ℝ`, sorting `U` by decreasing weight
produces a greedy independent set `I` and an explicit nonnegative telescoping dual
`y : Finset U → ℝ` such that `IsMatroidDualFeasible w y` and `∑ S, M.rk S * y S = ∑ e ∈ I, w e`.
When `w` is integer-valued, `y` is integer-valued. -/
theorem exists_greedy_primal_dual {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matroid U) (w : U → ℝ) :
    ∃ (I : Finset U) (y : Finset U → ℝ),
      M.Indep (I : Set U) ∧
      IsMatroidDualFeasible w y ∧
      (∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y S = ∑ e ∈ I, w e) ∧
      ((∀ e, ∃ k : ℤ, w e = (k : ℝ)) → ∀ S, ∃ z : ℤ, 0 ≤ z ∧ y S = (z : ℝ)) := by
  have : M.RankFinite := inferInstance
  let n := Fintype.card U
  let eFin : Fin n ≃ U := (Fintype.equivFin U).symm
  let perm : Equiv.Perm (Fin n) := Tuple.sortDesc (w ∘ eFin)
  let σ : Fin n ≃ U := perm.trans eFin
  have hσ_anti : Antitone (w ∘ σ) := Tuple.antitone_sortDesc (w ∘ eFin)
  let pref : ℕ → Finset U := fun k ↦ Finset.univ.filter fun e ↦ (σ.symm e).val < k
  have hpref0 : pref 0 = ∅ := by ext e; simp [pref]
  have hpref_succ : ∀ j : Fin n, pref (j.val + 1) = insert (σ j) (pref j.val) := by
    intro j
    ext e
    simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hlt
      by_cases heq : (σ.symm e).val = j.val
      · left
        have : σ.symm e = j := Fin.ext heq
        exact σ.symm_apply_eq.mp this
      · right; omega
    · rintro (rfl | hlt)
      · simp
      · omega
  have hnotmem_pref : ∀ j : Fin n, σ j ∉ pref j.val := by
    intro j hmem
    simp [pref] at hmem
  have hpref_card : ∀ k ≤ n, (pref k).card = k := by
    intro k hk
    induction k with
    | zero => simp [hpref0]
    | succ m ih =>
      have hm : m < n := hk
      let j : Fin n := ⟨m, hm⟩
      rw [hpref_succ j, Finset.card_insert_of_notMem (hnotmem_pref j), ih (Nat.le_of_lt hm)]
  have hpref_inj : Function.Injective (fun j : Fin n ↦ pref (j.val + 1)) := by
    intro j₁ j₂ heq
    have hc := congrArg Finset.card heq
    rw [hpref_card (j₁.val + 1) j₁.isLt, hpref_card (j₂.val + 1) j₂.isLt] at hc
    exact Fin.ext (Nat.succ.inj hc)
  -- Step 1: Prove by induction that the greedy prefix set `I_k` is a basis of `pref k`.
  let Ipref : ℕ → Finset U := fun k ↦
    (Finset.univ.filter fun j : Fin n ↦
      j.val < k ∧ M.rk (pref j.val : Set U) < M.rk (pref (j.val + 1) : Set U)).image σ
  have hIpref : ∀ k ≤ n, M.Indep (Ipref k : Set U) ∧ Ipref k ⊆ pref k ∧
      (Ipref k).card = M.rk (pref k : Set U) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : Ipref 0 = ∅ := by ext e; simp [Ipref]
      simp [h0, hpref0]
    | succ m ih =>
      have hm : m < n := hk
      let j : Fin n := ⟨m, hm⟩
      obtain ⟨hInd, hSub, hCard⟩ := ih (Nat.le_of_lt hm)
      have hBasis : M.IsBasis' (Ipref m : Set U) (pref m : Set U) := by
        rw [M.isBasis'_iff_indep_encard_eq_of_finite (Finset.finite_toSet _)]
        refine ⟨Finset.coe_subset.mpr hSub, hInd, ?_⟩
        rw [Set.encard_coe_eq_coe_finsetCard, hCard, M.cast_rk_eq (M.isRkFinite_set _)]
      have hstep_rk : M.rk (pref (m + 1) : Set U) ≤ M.rk (pref m : Set U) + 1 := by
        rw [hpref_succ j, Finset.coe_insert]
        exact M.rk_insert_le (M.isRkFinite_set _) (σ j)
      have hmono_rk : M.rk (pref m : Set U) ≤ M.rk (pref (m + 1) : Set U) := by
        rw [hpref_succ j, Finset.coe_insert]
        exact M.rk_mono (Set.subset_insert _ _)
      by_cases hinc : M.rk (pref m : Set U) < M.rk (pref (m + 1) : Set U)
      · have hrk_eq : M.rk (pref (m + 1) : Set U) = M.rk (pref m : Set U) + 1 := by omega
        have hI_eq : Ipref (m + 1) = insert (σ j) (Ipref m) := by
          ext e
          simp only [Ipref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert]
          constructor
          · rintro ⟨j', ⟨hj'lt, hj'rk⟩, rfl⟩
            by_cases hj'm : j'.val = m
            · left; congr 1; exact Fin.ext hj'm
            · right; exact ⟨j', ⟨by omega, hj'rk⟩, rfl⟩
          · rintro (rfl | ⟨j', ⟨hj'lt, hj'rk⟩, rfl⟩)
            · exact ⟨j, ⟨Nat.lt_succ_self m, hinc⟩, rfl⟩
            · exact ⟨j', ⟨Nat.lt_succ_of_lt hj'lt, hj'rk⟩, rfl⟩
        have hnotmemI : σ j ∉ Ipref m := fun h ↦ hnotmem_pref j (hSub h)
        have hcard_ins : (insert (σ j) (Ipref m)).card = M.rk (pref (m + 1) : Set U) := by
          rw [Finset.card_insert_of_notMem hnotmemI, hCard, hrk_eq]
        have heRk_ins : M.eRk ((insert (σ j) (Ipref m) : Finset U) : Set U) =
            ((insert (σ j) (Ipref m) : Finset U) : Set U).encard := by
          rw [Finset.coe_insert, hBasis.eRk_eq_eRk_insert (σ j), ← Finset.coe_insert,
            ← hpref_succ j, ← M.cast_rk_eq (M.isRkFinite_set _), ← hcard_ins,
            ← Finset.coe_insert, Set.encard_coe_eq_coe_finsetCard]
        have hInd_ins : M.Indep ((insert (σ j) (Ipref m) : Finset U) : Set U) :=
          M.indep_iff_eRk_eq_encard.mpr heRk_ins
        rw [hI_eq]
        refine ⟨hInd_ins, ?_, hcard_ins⟩
        rw [hpref_succ j]
        exact Finset.insert_subset_insert (σ j) hSub
      · have hrk_eq : M.rk (pref (m + 1) : Set U) = M.rk (pref m : Set U) := by omega
        have hI_eq : Ipref (m + 1) = Ipref m := by
          ext e
          simp only [Ipref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j', ⟨hj'lt, hj'rk⟩, rfl⟩
            have hj'ne : j'.val ≠ m := by
              intro h
              have : j' = j := Fin.ext h
              subst this
              exact hinc hj'rk
            exact ⟨j', ⟨by omega, hj'rk⟩, rfl⟩
          · rintro ⟨j', ⟨hj'lt, hj'rk⟩, rfl⟩
            exact ⟨j', ⟨Nat.lt_succ_of_lt hj'lt, hj'rk⟩, rfl⟩
        rw [hI_eq, hrk_eq]
        refine ⟨hInd, hSub.trans ?_, hCard⟩
        rw [hpref_succ j]
        exact Finset.subset_insert _ _
  -- Step 2: Restrict `Ipref n` to positive-weight elements.
  let I : Finset U := (Finset.univ.filter fun j : Fin n ↦
    0 < w (σ j) ∧ M.rk (pref j.val : Set U) < M.rk (pref (j.val + 1) : Set U)).image σ
  have hI_sub : I ⊆ Ipref n := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_, _, hrk⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, j.isLt, hrk⟩, rfl⟩
  have hI_ind : M.Indep (I : Set U) :=
    (hIpref n le_rfl).1.subset (Finset.coe_subset.mpr hI_sub)
  -- Step 3: Define the nonnegative antitone truncated weights `wPos` and telescoping dual `y`.
  let wPos : Fin n → ℝ := fun j ↦ max (w (σ j)) 0
  have hwPos_anti : Antitone wPos := fun i j hij ↦ max_le_max_right 0 (hσ_anti hij)
  have hwPos_nonneg : ∀ j : Fin n, 0 ≤ wPos j := fun j ↦ le_max_right _ _
  let α : Fin n → ℝ := fun j ↦
    if h : j.val + 1 < n then wPos j - wPos ⟨j.val + 1, h⟩ else wPos j
  have hα_nonneg : ∀ j : Fin n, 0 ≤ α j := fun j ↦ by
    dsimp only [α]
    split_ifs with h
    · exact sub_nonneg.mpr (hwPos_anti (show j ≤ ⟨j.val + 1, h⟩ from Nat.le_succ j.val))
    · exact hwPos_nonneg j
  let y : Finset U → ℝ := fun S ↦ ∑ j : Fin n, if S = pref (j.val + 1) then α j else 0
  have hy_nonneg : ∀ S : Finset U, 0 ≤ y S := fun S ↦
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hα_nonneg j; exact le_rfl]
  have hy_cover : ∀ e : U, w e ≤ ∑ S : Finset U, if e ∈ S then y S else 0 := by
    intro e
    let i : Fin n := σ.symm e
    have hei : σ i = e := σ.apply_symm_apply e
    have hsum : (∑ S : Finset U, if e ∈ S then y S else 0) =
        ∑ j : Fin n, if i.val ≤ j.val then α j else 0 := by
      calc
        (∑ S : Finset U, if e ∈ S then y S else 0) =
            ∑ S : Finset U, ∑ j : Fin n,
              if e ∈ S ∧ S = pref (j.val + 1) then α j else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          dsimp only [y]
          split_ifs with heS
          · refine Finset.sum_congr rfl fun j _ ↦ by simp [heS]
          · symm; refine Finset.sum_eq_zero fun j _ ↦ by simp [heS]
        _ = ∑ j : Fin n, ∑ S : Finset U,
              if e ∈ S ∧ S = pref (j.val + 1) then α j else 0 := Finset.sum_comm
        _ = ∑ j : Fin n, if i.val ≤ j.val then α j else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmem_iff : e ∈ pref (j.val + 1) ↔ i.val ≤ j.val := by
            simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, i]
            omega
          rw [Finset.sum_eq_single (pref (j.val + 1))]
          · simp [hmem_iff]
          · intro S _ hne
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, telescope_tail_sum wPos i]
    simp [wPos, hei]
  -- Step 4: Match dual objective with primal greedy weight via Abel summation.
  have hdual_eq_primal : ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y S = ∑ e ∈ I, w e := by
    have hL : ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y S =
        ∑ j : Fin n, (M.rk (pref (j.val + 1) : Set U) : ℝ) * α j := by
      calc
        ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y S =
            ∑ S : Finset U, ∑ j : Fin n,
              if S = pref (j.val + 1) then (M.rk (S : Set U) : ℝ) * α j else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          dsimp only [y]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        _ = ∑ j : Fin n, ∑ S : Finset U,
              if S = pref (j.val + 1) then (M.rk (S : Set U) : ℝ) * α j else 0 := Finset.sum_comm
        _ = ∑ j : Fin n, (M.rk (pref (j.val + 1) : Set U) : ℝ) * α j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single (pref (j.val + 1))]
          · simp
          · intro S _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : ∑ e ∈ I, w e =
        ∑ j : Fin n, wPos j *
          ((M.rk (pref (j.val + 1) : Set U) : ℝ) - (M.rk (pref j.val : Set U) : ℝ)) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ σ.injective h), Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hstep_rk : M.rk (pref (j.val + 1) : Set U) ≤ M.rk (pref j.val : Set U) + 1 := by
        rw [hpref_succ j, Finset.coe_insert]
        exact M.rk_insert_le (M.isRkFinite_set _) (σ j)
      have hmono_rk : M.rk (pref j.val : Set U) ≤ M.rk (pref (j.val + 1) : Set U) := by
        rw [hpref_succ j, Finset.coe_insert]
        exact M.rk_mono (Set.subset_insert _ _)
      by_cases hpos : 0 < w (σ j)
      · have hwj : wPos j = w (σ j) := max_eq_left hpos.le
        by_cases hinc : M.rk (pref j.val : Set U) < M.rk (pref (j.val + 1) : Set U)
        · have hrk : M.rk (pref (j.val + 1) : Set U) = M.rk (pref j.val : Set U) + 1 := by omega
          simp [hpos, hwj, hrk]
        · have hrk : M.rk (pref (j.val + 1) : Set U) = M.rk (pref j.val : Set U) := by omega
          simp [hpos, hrk]
      · have hwj : wPos j = 0 := max_eq_right (le_of_not_gt hpos)
        simp [hpos, hwj]
    rw [hL, hR]
    exact abel_summation (fun k ↦ (M.rk (pref k : Set U) : ℝ)) (by simp [hpref0]) wPos
  -- Step 5: Integrality of `y` when `w` is integer-valued.
  have hy_int : (∀ e, ∃ k : ℤ, w e = (k : ℝ)) → ∀ S, ∃ z : ℤ, 0 ≤ z ∧ y S = (z : ℝ) := by
    intro hwInt S
    have hα_int : ∀ j : Fin n, ∃ z : ℤ, 0 ≤ z ∧ α j = (z : ℝ) := by
      intro j
      obtain ⟨k₁, hk₁⟩ := hwInt (σ j)
      have hwPos_int : ∀ j' : Fin n, ∃ z : ℤ, 0 ≤ z ∧ wPos j' = (z : ℝ) := by
        intro j'
        obtain ⟨k, hk⟩ := hwInt (σ j')
        refine ⟨max k 0, le_max_right _ _, ?_⟩
        simp only [wPos, hk, Int.cast_max, Int.cast_zero]
      obtain ⟨z₁, hz₁0, hz₁⟩ := hwPos_int j
      dsimp only [α]
      split_ifs with h
      · obtain ⟨z₂, _, hz₂⟩ := hwPos_int ⟨j.val + 1, h⟩
        refine ⟨z₁ - z₂, ?_, by rw [hz₁, hz₂]; push_cast; rfl⟩
        have hle : wPos ⟨j.val + 1, h⟩ ≤ wPos j :=
          hwPos_anti (show j ≤ ⟨j.val + 1, h⟩ from Nat.le_succ j.val)
        rw [hz₁, hz₂] at hle
        have : z₂ ≤ z₁ := by exact_mod_cast hle
        omega
      · exact ⟨z₁, hz₁0, hz₁⟩
    by_cases hS : ∃ j : Fin n, S = pref (j.val + 1)
    · obtain ⟨j₀, rfl⟩ := hS
      obtain ⟨z, hz0, hz⟩ := hα_int j₀
      refine ⟨z, hz0, ?_⟩
      dsimp only [y]
      rw [Finset.sum_eq_single j₀]
      · simpa using hz
      · intro j _ hne
        have hne' : pref (j₀.val + 1) ≠ pref (j.val + 1) := fun h ↦ hne (hpref_inj h).symm
        simp [hne']
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    · push Not at hS
      refine ⟨0, le_rfl, ?_⟩
      dsimp only [y]
      have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          (if S = pref (j.val + 1) then α j else 0) = 0 := fun j _ ↦ by simp [hS j]
      rw [Finset.sum_eq_zero hzero, Int.cast_zero]
  exact ⟨I, y, hI_ind, ⟨hy_nonneg, hy_cover⟩, hdual_eq_primal, hy_int⟩

/-- **Strong duality for the matroid independent set game**: for any finite matroid `M` on `U`
and any real weight vector `w : U → ℝ`, there exists a dual feasible solution `y` whose objective
equals `matroidWorth M w`. -/
theorem exists_matroidDual_eq_worth {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matroid U) (w : U → ℝ) :
    ∃ y : Finset U → ℝ,
      IsMatroidDualFeasible w y ∧
      ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y S = matroidWorth M w := by
  obtain ⟨I, y, hIind, hfeas, hEq, _⟩ := exists_greedy_primal_dual M w
  have hle : ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y S ≤ matroidWorth M w := by
    rw [hEq]
    exact sum_le_matroidWorthOn (Finset.subset_univ I) hIind
  have hge : matroidWorth M w ≤ ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y S :=
    matroidWorthOn_le_of_dual hfeas.1 fun e _ ↦ hfeas.2 e
  exact ⟨y, hfeas, le_antisymm hle hge⟩

/-- **TDI of the polymatroid LP** (`main.tex:767`, nonnegative-variable form): for every finite
matroid `M` on `U`, the system `x ≥ 0`, `x(S) ≤ r(S)` (`∀ S ⊆ U`) is TDI. -/
theorem matroidLP_isTDINonneg {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matroid U) :
    IsTDINonneg (subsetIncidenceMatrix.map Int.cast)
      (fun S : Finset U ↦ (M.rk (S : Set U) : ℚ)) := by
  have : M.RankFinite := inferInstance
  apply isTDINonneg_of_forall_exists_primal_dual
  intro c AR bR cR
  obtain ⟨I, y, hIind, hfeas, hEq, hyInt⟩ := exists_greedy_primal_dual M cR
  have hy_ex : ∀ S : Finset U, ∃ z : ℤ, 0 ≤ z ∧ y S = (z : ℝ) :=
    hyInt fun e ↦ ⟨c e, rfl⟩
  choose yZ hyZ0 hyZeq using hy_ex
  let xI : U → ℝ := fun e ↦ if e ∈ I then 1 else 0
  have hxI_poly : xI ∈ polymatroid M := by
    refine ⟨fun e ↦ by dsimp only [xI]; split_ifs <;> norm_num, fun S ↦ ?_⟩
    dsimp only [xI]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hSI_ind : M.Indep ((S.filter fun e ↦ e ∈ I : Finset U) : Set U) :=
      hIind.subset fun e he ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
    have hSI_sub : ((S.filter fun e ↦ e ∈ I : Finset U) : Set U) ⊆ (S : Set U) :=
      Finset.coe_subset.mpr (Finset.filter_subset _ _)
    have hcard : (S.filter fun e ↦ e ∈ I).card ≤ M.rk (S : Set U) := by
      rw [← Set.ncard_coe_finset, ← hSI_ind.rk_eq_ncard]
      exact M.rk_mono hSI_sub
    exact_mod_cast hcard
  have hxI_feas : 0 ≤ xI ∧ AR *ᵥ xI ≤ bR := by
    refine ⟨hxI_poly.1, fun S ↦ ?_⟩
    have hrow : (AR *ᵥ xI) S = ∑ e ∈ S, xI e := by
      simp only [AR, Matrix.mulVec, dotProduct, Matrix.map_apply, subsetIncidenceMatrix,
        Matrix.of_apply]
      have hterm : (∑ e : U, (((if e ∈ S then (1 : ℤ) else 0 : ℤ) : ℚ) : ℝ) * xI e) =
          ∑ e : U, if e ∈ S then xI e else 0 :=
        Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
      rw [hterm, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun e : U ↦ e ∈ S) = S := by ext e; simp
      rw [hfilt]
    simpa [hrow, bR] using hxI_poly.2 S
  have hyZ_fun : (fun S ↦ (yZ S : ℝ)) = y := funext fun S ↦ (hyZeq S).symm
  have hcy : cR ≤ (fun S ↦ (yZ S : ℝ)) ᵥ* AR := by
    rw [hyZ_fun]
    intro e
    have hsum : (y ᵥ* AR) e = ∑ S : Finset U, if e ∈ S then y S else 0 := by
      simp only [AR, Matrix.vecMul, dotProduct, Matrix.map_apply, subsetIncidenceMatrix,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
    simpa [hsum] using hfeas.2 e
  have hdot : (fun S ↦ (yZ S : ℝ)) ⬝ᵥ bR = cR ⬝ᵥ xI := by
    rw [hyZ_fun]
    have hL : y ⬝ᵥ bR = ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y S := by
      simp only [bR, dotProduct, Rat.cast_natCast]
      refine Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
    have hR : cR ⬝ᵥ xI = ∑ e ∈ I, cR e := by
      simp only [xI, dotProduct, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun e : U ↦ e ∈ I) = I := by ext e; simp
      rw [hfilt]
    rw [hL, hR, hEq]
  exact ⟨xI, yZ, hxI_feas.1, hxI_feas.2, hyZ0, hcy, hdot⟩

/-- **TDI of the polymatroid LP in inequality form** (`main.tex:767`). -/
theorem matroidLP_isTDI {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matroid U) :
    IsTDI (Matrix.fromRows (subsetIncidenceMatrix.map Int.cast) (-1 : Matrix U U ℚ))
      (Sum.elim (fun S : Finset U ↦ (M.rk (S : Set U) : ℚ)) 0) :=
  isTDI_fromRows_neg_one_of_isTDINonneg (matroidLP_isTDINonneg M)

/-- **Integrality of the Polymatroid** (`main.tex:767`): the extreme points (vertices) of
`polymatroid M` are precisely the `0/1` indicator vectors of independent sets of `M`. -/
theorem extremePoints_polymatroid {U : Type*} [Finite U] [DecidableEq U]
    (M : Matroid U) :
    (polymatroid M).extremePoints ℝ =
      {x : U → ℝ | ∃ I : Finset U, M.Indep (I : Set U) ∧
        x = fun e ↦ if e ∈ I then 1 else 0} := by
  have := Fintype.ofFinite U
  have : M.RankFinite := inferInstance
  let A : Matrix (Finset U ⊕ U) U ℚ :=
    Matrix.fromRows (subsetIncidenceMatrix.map Int.cast) (-1 : Matrix U U ℚ)
  let b : Finset U ⊕ U → ℤ := Sum.elim (fun S : Finset U ↦ (M.rk (S : Set U) : ℤ)) (fun _ ↦ 0)
  have hpoly_eq : polymatroid M = polyhedron (A.map Rat.cast) (fun r ↦ (b r : ℝ)) := by
    ext x
    rw [mem_polyhedron_iff]
    constructor
    · rintro ⟨hx0, hS⟩ (S | e)
      · simp only [b, Sum.elim_inl, Int.cast_natCast]
        have hrow : (A.map Rat.cast *ᵥ x) (Sum.inl S) = ∑ e ∈ S, x e := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inl,
            subsetIncidenceMatrix, Matrix.of_apply]
          have hterm : (∑ e : U, (((if e ∈ S then (1 : ℤ) else 0 : ℤ) : ℚ) : ℝ) * x e) =
              ∑ e : U, if e ∈ S then x e else 0 :=
            Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
          rw [hterm, ← Finset.sum_filter]
          have hfilt : (Finset.univ.filter fun e : U ↦ e ∈ S) = S := by ext e; simp
          rw [hfilt]
        rw [hrow]; exact hS S
      · simp only [b, Sum.elim_inr, Int.cast_zero]
        have hrow : (A.map Rat.cast *ᵥ x) (Sum.inr e) = -x e := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inr,
            Matrix.neg_apply, Matrix.one_apply]
          have hterm : (∑ e' : U, ((-(if e = e' then (1 : ℚ) else 0) : ℚ) : ℝ) * x e') =
              ∑ e' : U, if e = e' then -x e' else 0 :=
            Finset.sum_congr rfl fun e' _ ↦ by split_ifs <;> simp
          rw [hterm]
          simp
        rw [hrow, neg_nonpos]; exact hx0 e
    · intro hx
      refine ⟨fun e ↦ ?_, fun S ↦ ?_⟩
      · have he := hx (Sum.inr e)
        have hrow : (A.map Rat.cast *ᵥ x) (Sum.inr e) = -x e := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inr,
            Matrix.neg_apply, Matrix.one_apply]
          have hterm : (∑ e' : U, ((-(if e = e' then (1 : ℚ) else 0) : ℚ) : ℝ) * x e') =
              ∑ e' : U, if e = e' then -x e' else 0 :=
            Finset.sum_congr rfl fun e' _ ↦ by split_ifs <;> simp
          rw [hterm]
          simp
        rw [hrow] at he
        have hb : (b (Sum.inr e) : ℝ) = 0 := by simp [b]
        linarith
      · have hS := hx (Sum.inl S)
        have hrow : (A.map Rat.cast *ᵥ x) (Sum.inl S) = ∑ e ∈ S, x e := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inl,
            subsetIncidenceMatrix, Matrix.of_apply]
          have hterm : (∑ e : U, (((if e ∈ S then (1 : ℤ) else 0 : ℤ) : ℚ) : ℝ) * x e) =
              ∑ e : U, if e ∈ S then x e else 0 :=
            Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
          rw [hterm, ← Finset.sum_filter]
          have hfilt : (Finset.univ.filter fun e : U ↦ e ∈ S) = S := by ext e; simp
          rw [hfilt]
        rw [hrow] at hS
        simpa [b] using hS
  have hTDI : IsTDI A (fun r ↦ (b r : ℚ)) := by
    have hb : (fun r ↦ (b r : ℚ)) = Sum.elim (fun S : Finset U ↦ (M.rk (S : Set U) : ℚ)) 0 := by
      ext (S | e) <;> simp [b]
    rw [hb]
    exact matroidLP_isTDI M
  ext x
  constructor
  · intro hx
    have hx' : x ∈ (polyhedron (A.map Rat.cast) (fun r ↦ (b r : ℝ))).extremePoints ℝ := by
      rwa [← hpoly_eq]
    have hint : IsIntegralVec x := hTDI.integral_extremePoints hx'
    have h01 : ∀ e : U, x e = 0 ∨ x e = 1 := by
      intro e
      have hge : 0 ≤ x e := hx.1.1 e
      have hle : x e ≤ 1 := by
        have h1 : x e ≤ (M.rk ({e} : Set U) : ℝ) := by simpa using hx.1.2 {e}
        have hrk : M.rk ({e} : Set U) ≤ 1 := by
          have : M.rk ({e} : Set U) ≤ ({e} : Set U).ncard := M.rk_le_ncard (Set.finite_singleton e)
          simpa using this
        have hrkR : (M.rk ({e} : Set U) : ℝ) ≤ 1 := by exact_mod_cast hrk
        exact h1.trans hrkR
      obtain ⟨k, hk⟩ := isIntegralVec_iff.mp hint e
      rw [hk] at hge hle
      have hk0 : 0 ≤ k := by exact_mod_cast hge
      have hk1 : k ≤ 1 := by exact_mod_cast hle
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp [hk]
    let I : Finset U := Finset.univ.filter fun e ↦ x e = 1
    have hcard_le : I.card ≤ M.rk (I : Set U) := by
      have hsum : ∑ e ∈ I, x e = (I.card : ℝ) := by
        have : ∑ e ∈ I, x e = ∑ e ∈ I, (1 : ℝ) :=
          Finset.sum_congr rfl fun e he ↦ (Finset.mem_filter.mp he).2
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle := hx.1.2 I
      rw [hsum] at hle
      exact_mod_cast hle
    have hI_ind : M.Indep (I : Set U) := by
      rw [M.indep_iff_eRk_eq_encard]
      apply le_antisymm (M.eRk_le_encard (I : Set U))
      rw [Set.encard_coe_eq_coe_finsetCard, ← M.cast_rk_eq (M.isRkFinite_set _)]
      exact_mod_cast hcard_le
    refine ⟨I, hI_ind, ?_⟩
    ext e
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h01 e with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨I, hIind, rfl⟩
    have hmem : (fun e ↦ if e ∈ I then (1 : ℝ) else 0) ∈ polymatroid M := by
      refine ⟨fun e ↦ by dsimp only; split_ifs <;> norm_num, fun S ↦ ?_⟩
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hSI_ind : M.Indep ((S.filter fun e ↦ e ∈ I : Finset U) : Set U) :=
        hIind.subset fun e he ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      have hSI_sub : ((S.filter fun e ↦ e ∈ I : Finset U) : Set U) ⊆ (S : Set U) :=
        Finset.coe_subset.mpr (Finset.filter_subset _ _)
      have hcard : (S.filter fun e ↦ e ∈ I).card ≤ M.rk (S : Set U) := by
        rw [← Set.ncard_coe_finset, ← hSI_ind.rk_eq_ncard]
        exact M.rk_mono hSI_sub
      exact_mod_cast hcard
    rw [mem_extremePoints_iff_left]
    refine ⟨hmem, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    obtain ⟨a, b', ha, hb', hab, hcomb⟩ := hseg
    ext e
    have hbound : ∀ x' ∈ polymatroid M, x' e ≤ 1 := fun x' hx' ↦ by
      have h1 : x' e ≤ (M.rk ({e} : Set U) : ℝ) := by simpa using hx'.2 {e}
      have hrk : M.rk ({e} : Set U) ≤ 1 := by
        have : M.rk ({e} : Set U) ≤ ({e} : Set U).ncard := M.rk_le_ncard (Set.finite_singleton e)
        simpa using this
      exact h1.trans (by exact_mod_cast hrk)
    have hx₁_le := hbound x₁ hx₁
    have hx₂_le := hbound x₂ hx₂
    have he := congrFun hcomb e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
    split_ifs at he ⊢ <;> nlinarith [hx₁.1 e, hx₂.1 e]

/-! ## Top-Down Allocation, Definition 13, Theorem 4, and Corollary 2 -/

/-- Rank-weighted total satisfaction `∑_{S ⊆ U} r(S) * y_S`, matching the dual LP objective
(`\label{eq.matroid-dual}`, `main.tex:770`, and the proof of Theorem 4 at `main.tex:822`). -/
noncomputable def matroidSatisfaction {U : Type*} [Fintype U] (M : Matroid U)
    (y : Finset U → ℝ) : ℝ :=
  ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y S

/-- Top-down induced satisfaction `z_{S'}` allocated to a subset `S' ⊆ T` (`main.tex:798`):
every subset `S ⊆ U` with `S ∩ T ≠ ∅` allocates `y_S` to `S' = S ∩ T`. -/
def matroidInducedAlloc {U : Type*} [Fintype U] [DecidableEq U]
    (y : Finset U → ℝ) (T S' : Finset U) : ℝ :=
  if S'.Nonempty ∧ S' ⊆ T then ∑ S : Finset U with S ∩ T = S', y S else 0

/-- Rank-weighted satisfaction `∑_{S' ⊆ T} r(S') * z_{S'}` of sub-coalition `T ⊆ U`
(matching the restricted dual LP objective used in the proof of Theorem 4 at `main.tex:826`). -/
noncomputable def matroidSatisfactionOn {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matroid U) (y : Finset U → ℝ) (T : Finset U) : ℝ :=
  ∑ S' : Finset U, (M.rk (S' : Set U) : ℝ) * matroidInducedAlloc y T S'

/-- Key top-down conservation identity (`main.tex:825`): for every element `e ∈ T`, the induced
allocation `z` on subsets of `T` covering `e` has the same sum as `y` on subsets of `U`
covering `e`. -/
theorem matroidInducedAlloc_sum_containing {U : Type*} [Fintype U] [DecidableEq U]
    (y : Finset U → ℝ) {T : Finset U} {e : U} (he : e ∈ T) :
    (∑ S' : Finset U, if e ∈ S' then matroidInducedAlloc y T S' else 0) =
      ∑ S : Finset U, if e ∈ S then y S else 0 := by
  let A : Finset (Finset U) := Finset.univ.filter fun S ↦ e ∈ S
  let B : Finset (Finset U) := Finset.univ.filter fun S' ↦ e ∈ S' ∧ S' ⊆ T
  have hmaps : ∀ S ∈ A, S ∩ T ∈ B := by
    intro S hS
    have heS : e ∈ S := (Finset.mem_filter.mp hS).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨heS, he⟩, Finset.inter_subset_right⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (g := fun S ↦ S ∩ T) (f := y) hmaps
  have hL : (∑ S' : Finset U, if e ∈ S' then matroidInducedAlloc y T S' else 0) =
      ∑ S' ∈ B, ∑ S ∈ A with S ∩ T = S', y S := by
    rw [← Finset.sum_filter]
    have hsplit : (∑ S' ∈ A, matroidInducedAlloc y T S') =
        ∑ S' ∈ B, ∑ S : Finset U with S ∩ T = S', y S := by
      have h1 : (∑ S' ∈ A, matroidInducedAlloc y T S') =
          ∑ S' ∈ A.filter (fun S' ↦ S'.Nonempty ∧ S' ⊆ T),
            ∑ S : Finset U with S ∩ T = S', y S := by
        simp only [matroidInducedAlloc, ← Finset.sum_filter]
      have hfilt : A.filter (fun S' ↦ S'.Nonempty ∧ S' ⊆ T) = B := by
        ext S'
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨heS', _, hsub⟩ ↦ ⟨heS', hsub⟩, fun ⟨heS', hsub⟩ ↦ ⟨heS', ⟨e, heS'⟩, hsub⟩⟩
      rw [h1, hfilt]
    rw [hsplit]
    refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    have heS' : e ∈ S' := (Finset.mem_filter.mp hS').2.1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
    exact ⟨fun hcap ↦ ⟨(Finset.mem_inter.mp (hcap.symm ▸ heS')).1, hcap⟩, fun h ↦ h.2⟩
  rw [hL, hfib, ← Finset.sum_filter]

/-- On a singleton sub-coalition `{e}`, the rank-weighted satisfaction equals
`r({e}) * ∑_{S ∋ e} y_S`. -/
theorem matroidSatisfactionOn_singleton {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matroid U) (y : Finset U → ℝ) (e : U) :
    matroidSatisfactionOn M y {e} =
      (M.rk ({e} : Set U) : ℝ) * ∑ S : Finset U, if e ∈ S then y S else 0 := by
  have hcons := matroidInducedAlloc_sum_containing y (T := {e}) (Finset.mem_singleton_self e)
  rw [← hcons, matroidSatisfactionOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S' _ ↦ ?_
  by_cases he : e ∈ S'
  · by_cases hsub : S' ⊆ {e}
    · have hEq : S' = {e} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr he)
      subst hEq
      simp
    · simp [matroidInducedAlloc, hsub]
  · simp only [he, ↓reduceIte, mul_zero, matroidInducedAlloc]
    split_ifs with hcond
    · exfalso
      obtain ⟨u, hu⟩ := hcond.1
      have hue : u = e := Finset.mem_singleton.mp (hcond.2 hu)
      exact he (hue ▸ hu)
    · simp

/-- **Definition 13** (`\label{def.matroid-core}`, `main.tex:806-813`, with rank-weighted
satisfaction matching LP `\label{eq.matroid-dual}` and the proof of Theorem 4): `y` is in the
core of the matroid independent set game if `y ≥ 0`, `worth(U) = satisfaction(U)`, and
`worth(T) ≤ satisfaction(T)` for every sub-coalition `T ⊆ U`. -/
def InMatroidCore {U : Type*} [Fintype U] [DecidableEq U] (M : Matroid U) (w : U → ℝ)
    (y : Finset U → ℝ) : Prop :=
  (∀ S, 0 ≤ y S) ∧
    matroidWorth M w = matroidSatisfaction M y ∧
    ∀ T : Finset U, matroidWorthOn M w T ≤ matroidSatisfactionOn M y T

/-- **Theorem 4 (`⇐` direction)** (`\label{thm.matroid}`, `main.tex:817-826`): every optimal
solution to the dual LP lies in the rank-weighted core of the matroid
independent set game (holds unconditionally for every finite matroid, even with loops). -/
theorem isMatroidDualOptimal_imp_inMatroidCore {U : Type*} [Fintype U] [DecidableEq U]
    {M : Matroid U} {w : U → ℝ} {y : Finset U → ℝ}
    (hopt : IsMatroidDualOptimal M w y) :
    InMatroidCore M w y := by
  obtain ⟨y₀, hy₀_feas, hy₀_sum⟩ := exists_matroidDual_eq_worth M w
  have hle : matroidSatisfaction M y ≤ matroidWorth M w := by
    rw [← hy₀_sum]; exact hopt.2 y₀ hy₀_feas
  have hge : matroidWorth M w ≤ matroidSatisfaction M y :=
    matroidWorthOn_le_of_dual hopt.1.1 fun e _ ↦ hopt.1.2 e
  refine ⟨hopt.1.1, (le_antisymm hle hge).symm, fun T ↦ ?_⟩
  have hz0 : ∀ S' : Finset U, 0 ≤ matroidInducedAlloc y T S' := fun S' ↦ by
    dsimp only [matroidInducedAlloc]
    split_ifs
    · exact Finset.sum_nonneg fun S _ ↦ hopt.1.1 S
    · exact le_rfl
  have hzcov : ∀ e ∈ T,
      w e ≤ ∑ S' : Finset U, if e ∈ S' then matroidInducedAlloc y T S' else 0 := by
    intro e heT
    rw [matroidInducedAlloc_sum_containing y heT]
    exact hopt.1.2 e
  exact matroidWorthOn_le_of_dual hz0 hzcov

/-- **Theorem 4 (Sharp Repair)** (`\label{thm.matroid}`, `main.tex:817-820`): for any finite
matroid `M` on `U` (`M.E = Set.univ`) and nonnegative weight function `w : U → ℝ≥0` assigning
weight `0` to every loop (`∀ e, M.IsLoop e → w e = 0`), a nonnegative allocation `y` is in the
rank-weighted core if and only if it is an optimal solution to the dual LP. -/
theorem inMatroidCore_iff_isMatroidDualOptimal {U : Type*} [Fintype U] [DecidableEq U]
    {M : Matroid U} (hE : M.E = Set.univ) {w : U → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hloop : ∀ e, M.IsLoop e → w e = 0) (y : Finset U → ℝ) :
    InMatroidCore M w y ↔ IsMatroidDualOptimal M w y := by
  constructor
  · rintro ⟨hy0, hsat_eq, hsub⟩
    have hfeas : IsMatroidDualFeasible w y := by
      refine ⟨hy0, fun e ↦ ?_⟩
      by_cases hl : M.IsLoop e
      · rw [hloop e hl]
        exact Finset.sum_nonneg fun S _ ↦ by split_ifs <;> [exact hy0 S; exact le_rfl]
      · have hnl : M.IsNonloop e := by
          rw [Matroid.isNonloop_iff]
          exact ⟨hl, by rw [hE]; trivial⟩
        have hrk1 : M.rk ({e} : Set U) = 1 := by
          have : M.eRk ({e} : Set U) = 1 := hnl.eRk_eq
          simp [Matroid.rk_def, this]
        calc
          w e = matroidWorthOn M w {e} := (matroidWorthOn_singleton_of_nonloop hnl (hw e)).symm
          _ ≤ matroidSatisfactionOn M y {e} := hsub {e}
          _ = ∑ S : Finset U, if e ∈ S then y S else 0 := by
            rw [matroidSatisfactionOn_singleton, hrk1, Nat.cast_one, one_mul]
    refine ⟨hfeas, fun y' hy' ↦ ?_⟩
    change matroidSatisfaction M y ≤ ∑ S : Finset U, (M.rk (S : Set U) : ℝ) * y' S
    rw [← hsat_eq]
    exact matroidWorthOn_le_of_dual hy'.1 fun e _ ↦ hy'.2 e
  · exact isMatroidDualOptimal_imp_inMatroidCore

/-- **Theorem 4 (Loopless Specialization)** (`\label{thm.matroid}`, `main.tex:817-820`): for
every finite loopless matroid `M` on `U` (`M.E = Set.univ`) and nonnegative weights `w : U → ℝ≥0`,
`y` lies in the rank-weighted core if and only if `y` is an optimal solution to the dual LP. -/
theorem inMatroidCore_iff_isMatroidDualOptimal_of_loopless {U : Type*} [Fintype U] [DecidableEq U]
    {M : Matroid U} [M.Loopless] (hE : M.E = Set.univ) {w : U → ℝ} (hw : ∀ e, 0 ≤ w e)
    (y : Finset U → ℝ) :
    InMatroidCore M w y ↔ IsMatroidDualOptimal M w y :=
  inMatroidCore_iff_isMatroidDualOptimal hE hw (fun e hl ↦ (M.not_isLoop e hl).elim) y

/-- **Corollary 2** (`\label{cor.matroid}`, `main.tex:837-840`): the rank-weighted core of the
matroid independent set game is nonempty for every finite matroid and weight function `w`. -/
theorem matroidCore_nonempty {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matroid U) (w : U → ℝ) :
    ∃ y : Finset U → ℝ, InMatroidCore M w y := by
  obtain ⟨y, hfeas, hsum⟩ := exists_matroidDual_eq_worth M w
  refine ⟨y, isMatroidDualOptimal_imp_inMatroidCore ⟨hfeas, fun y' hy' ↦ ?_⟩⟩
  rw [hsum]
  exact matroidWorthOn_le_of_dual hy'.1 fun e _ ↦ hy'.2 e

/-! ## Counterexamples for `## Formalization Notes` (Section 5) -/

/-- Literal unweighted core predicate from `main.tex:795, 802, 806-813` (omitting the rank weights
`r(S)` and `r(S')` from `satisfaction(U)` and `satisfaction(T)`). -/
def InLiteralMatroidCore {U : Type*} [Fintype U] [DecidableEq U] (M : Matroid U) (w : U → ℝ)
    (y : Finset U → ℝ) : Prop :=
  (∀ S, 0 ≤ y S) ∧
    matroidWorth M w = ∑ S : Finset U, y S ∧
    ∀ T : Finset U, matroidWorthOn M w T ≤ ∑ S' : Finset U, matroidInducedAlloc y T S'

/-- **Counterexample 1 for Section 5** (`main.tex:795, 802, 817-820`): on the loopless free
matroid `U_{2,2}` (`Matroid.freeOn Set.univ` on `Fin 2`) with unit weights `w ≡ 1`:
1. `y₁` (`y₁ univ = 1`, else `0`) is an optimal dual solution to LP
   yet fails `InLiteralMatroidCore` (`worth = 2 ≠ 1 = ∑ y₁`), refuting literal `(⇐)`;
2. `y₂` (`y₂ univ = 2`, else `0`) satisfies `InLiteralMatroidCore` yet is not an optimal dual
   solution (`∑ r(S) * y₂ S = 4 > 2`), refuting literal `(⇒)`. -/
theorem matroid_literal_unweighted_sat_counterexample :
    let M : Matroid (Fin 2) := Matroid.freeOn Set.univ
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let y₁ : Finset (Fin 2) → ℝ := fun S ↦ if S = Finset.univ then 1 else 0
    let y₂ : Finset (Fin 2) → ℝ := fun S ↦ if S = Finset.univ then 2 else 0
    M.E = Set.univ ∧ M.Loopless ∧ (∀ e, 0 ≤ w e) ∧
      (IsMatroidDualOptimal M w y₁ ∧ ¬ InLiteralMatroidCore M w y₁) ∧
      (InLiteralMatroidCore M w y₂ ∧ ¬ IsMatroidDualOptimal M w y₂) := by
  let M : Matroid (Fin 2) := Matroid.freeOn Set.univ
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let y₁ : Finset (Fin 2) → ℝ := fun S ↦ if S = Finset.univ then 1 else 0
  let y₂ : Finset (Fin 2) → ℝ := fun S ↦ if S = Finset.univ then 2 else 0
  have hE : M.E = Set.univ := rfl
  have hLoopless : M.Loopless := by
    rw [Matroid.loopless_iff_forall_not_isLoop]
    intro e _ hl
    exact hl.dep.not_indep (by simp [M])
  have hrk_univ : M.rk (Set.univ : Set (Fin 2)) = 2 := by
    have : M.eRk (Set.univ : Set (Fin 2)) = 2 := by
      simp [M]
    simp [Matroid.rk_def, this]
  have hworth : matroidWorth M w = 2 := by
    apply le_antisymm
    · unfold matroidWorth
      obtain ⟨I, -, -, hEq⟩ := exists_indep_eq_matroidWorthOn M w Finset.univ
      rw [← hEq]
      have hcard : I.card ≤ 2 := by
        calc
          I.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_card (Finset.subset_univ I)
          _ = 2 := by decide
      have : ∑ e ∈ I, w e = (I.card : ℝ) := by simp [w]
      rw [this]
      exact_mod_cast hcard
    · have hind : M.Indep ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := by simp [M]
      have h1 := sum_le_matroidWorthOn (M := M) (w := w) (Finset.Subset.refl Finset.univ) hind
      simpa [w, matroidWorth] using h1
  have hy₁_sum : ∑ S : Finset (Fin 2), y₁ S = 1 := by
    simp [y₁]
  have hy₁_obj : ∑ S : Finset (Fin 2), (M.rk (S : Set (Fin 2)) : ℝ) * y₁ S = 2 := by
    rw [Finset.sum_eq_single Finset.univ]
    · simp [y₁, hrk_univ]
    · intro S _ hne; simp [y₁, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hy₁_feas : IsMatroidDualFeasible w y₁ := by
    refine ⟨fun S ↦ by dsimp only [y₁]; split_ifs <;> norm_num, fun e ↦ ?_⟩
    rw [Finset.sum_eq_single Finset.univ]
    · simp [y₁, w]
    · intro S _ hne; simp [y₁, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hy₁_opt : IsMatroidDualOptimal M w y₁ := by
    refine ⟨hy₁_feas, fun y' hy' ↦ ?_⟩
    rw [hy₁_obj, ← hworth]
    exact matroidWorthOn_le_of_dual hy'.1 fun e _ ↦ hy'.2 e
  have hy₁_not_lit : ¬ InLiteralMatroidCore M w y₁ := by
    rintro ⟨-, heq, -⟩
    rw [hworth, hy₁_sum] at heq
    norm_num at heq
  have hy₂_sum : ∑ S : Finset (Fin 2), y₂ S = 2 := by
    simp [y₂]
  have hy₂_obj : ∑ S : Finset (Fin 2), (M.rk (S : Set (Fin 2)) : ℝ) * y₂ S = 4 := by
    rw [Finset.sum_eq_single Finset.univ]
    · simp [y₂, hrk_univ]; norm_num
    · intro S _ hne; simp [y₂, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hy₂_lit : InLiteralMatroidCore M w y₂ := by
    refine ⟨fun S ↦ by dsimp only [y₂]; split_ifs <;> norm_num,
      by rw [hworth, hy₂_sum], fun T ↦ ?_⟩
    by_cases hT : T.Nonempty
    · have hworth_le : matroidWorthOn M w T ≤ 2 := by
        obtain ⟨I, _, hIind, hEq⟩ := exists_indep_eq_matroidWorthOn M w T
        rw [← hEq, ← hworth]
        exact sum_le_matroidWorthOn (Finset.subset_univ I) hIind
      have hterm : matroidInducedAlloc y₂ T T = 2 := by
        simp only [matroidInducedAlloc, hT, Finset.Subset.refl, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single Finset.univ]
        · simp [y₂]
        · intro S _ hne; simp [y₂, hne]
        · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_inter T⟩)).elim
      have hge : 2 ≤ ∑ S' : Finset (Fin 2), matroidInducedAlloc y₂ T S' := by
        rw [← hterm]
        refine Finset.single_le_sum (f := fun S' ↦ matroidInducedAlloc y₂ T S') (fun S' _ ↦ ?_)
          (Finset.mem_univ T)
        dsimp only [matroidInducedAlloc]
        split_ifs
        · exact Finset.sum_nonneg fun S _ ↦ by dsimp only [y₂]; split_ifs <;> norm_num
        · exact le_rfl
      exact hworth_le.trans hge
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      obtain ⟨I, hIsub, -, hEq⟩ := exists_indep_eq_matroidWorthOn M w ∅
      rw [← hEq, Finset.subset_empty.mp hIsub, Finset.sum_empty]
      exact Finset.sum_nonneg fun S' _ ↦ by
        dsimp only [matroidInducedAlloc]
        split_ifs
        · exact Finset.sum_nonneg fun S _ ↦ by dsimp only [y₂]; split_ifs <;> norm_num
        · exact le_rfl
  have hy₂_not_opt : ¬ IsMatroidDualOptimal M w y₂ := by
    rintro ⟨-, hopt⟩
    have hle := hopt y₁ hy₁_feas
    rw [hy₂_obj, hy₁_obj] at hle
    norm_num at hle
  exact ⟨hE, hLoopless, fun _ ↦ zero_le_one, ⟨hy₁_opt, hy₁_not_lit⟩, ⟨hy₂_lit, hy₂_not_opt⟩⟩

/-- **Counterexample 2 for Section 5** (`main.tex:817-833`): even under rank-weighted satisfaction,
if `M` has a loop `e` of positive weight `w e > 0` (`Matroid.loopyOn Set.univ` on `Fin 1` with
`w ≡ 1`), then `y ≡ 0` lies in `InMatroidCore M w y` yet is not feasible for the dual LP. -/
theorem matroid_loop_counterexample :
    let M : Matroid (Fin 1) := Matroid.loopyOn Set.univ
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let y : Finset (Fin 1) → ℝ := fun _ ↦ 0
    M.E = Set.univ ∧ (∀ e, 0 ≤ w e) ∧
      InMatroidCore M w y ∧ ¬ IsMatroidDualFeasible w y ∧ ¬ IsMatroidDualOptimal M w y := by
  let M : Matroid (Fin 1) := Matroid.loopyOn Set.univ
  let w : Fin 1 → ℝ := fun _ ↦ 1
  let y : Finset (Fin 1) → ℝ := fun _ ↦ 0
  have hworth_zero : ∀ T : Finset (Fin 1), matroidWorthOn M w T = 0 := fun T ↦ by
    obtain ⟨I, -, hIind, hEq⟩ := exists_indep_eq_matroidWorthOn M w T
    have hI0 : (I : Set (Fin 1)) = ∅ := by simpa [M] using hIind
    rw [← hEq, Finset.coe_eq_empty.mp hI0, Finset.sum_empty]
  have hcore : InMatroidCore M w y := by
    refine ⟨fun _ ↦ le_rfl, ?_, fun T ↦ ?_⟩
    · simp [matroidWorth, hworth_zero, matroidSatisfaction, y]
    · simp [hworth_zero, matroidSatisfactionOn, matroidInducedAlloc, y]
  have hnot_feas : ¬ IsMatroidDualFeasible w y := by
    rintro ⟨-, hcov⟩
    have h0 := hcov 0
    simp [w, y] at h0
    norm_num at h0
  exact ⟨rfl, fun _ ↦ zero_le_one, hcore, hnot_feas, fun h ↦ hnot_feas h.1⟩

/-! ## Concrete Non-Degenerate Witness on the Uniform Matroid `U_{2,3}` -/

/-- Non-degenerate witness on the loopless, non-free uniform matroid `U_{2,3}` on `Fin 3` with
distinct positive weights `w = ![5, 3, 1]`: exhibits an explicit rank-weighted core imputation
and optimal dual solution `y` (`y {0} = 2`, `y {0, 1} = 2`, `y {0, 1, 2} = 1`) with worth `8`. -/
theorem matroidGame_unif_two_three_witness :
    ∃ (M : Matroid (Fin 3)) (_ : M.Loopless) (w : Fin 3 → ℝ) (y : Finset (Fin 3) → ℝ),
      M.E = Set.univ ∧
      (∀ e, 0 ≤ w e) ∧
      matroidWorth M w = 8 ∧
      InMatroidCore M w y ∧
      IsMatroidDualOptimal M w y := by
  let IM : IndepMatroid (Fin 3) :=
    IndepMatroid.ofFinitary Set.univ (fun I ↦ I.encard ≤ 2)
      (by simp)
      (fun I J hJ hIJ ↦ (Set.encard_le_encard hIJ).trans hJ)
      (fun I B hI hInotmax hBmax ↦ by
        by_contra hnone
        push Not at hnone
        have hI_lt : I.encard < 2 := by
          by_contra hge
          push Not at hge
          have hI2 : I.encard = 2 := le_antisymm hI hge
          have hImax : Maximal (fun K : Set (Fin 3) ↦ K.encard ≤ 2) I := by
            refine ⟨hI, fun K hK hIK ↦ ?_⟩
            have hKfin : K.Finite := Set.toFinite K
            have hIfin : I.Finite := Set.toFinite I
            have hcard : K.ncard ≤ I.ncard := by
              have h1 : (K.ncard : ℕ∞) ≤ 2 := by simpa [hKfin.cast_ncard_eq] using hK
              have h2 : (I.ncard : ℕ∞) = 2 := by simpa [hIfin.cast_ncard_eq] using hI2
              rw [← h2] at h1
              exact_mod_cast h1
            exact (Set.eq_of_subset_of_ncard_le hIK hcard hKfin).symm.subset
          exact hInotmax hImax
        have hB2 : B.encard = 2 := by
          apply le_antisymm hBmax.1
          by_contra hlt
          push Not at hlt
          have hBne : B ≠ Set.univ := by
            intro huniv
            rw [huniv] at hlt
            have : (Set.univ : Set (Fin 3)).encard = 3 := by simp
            rw [this] at hlt
            norm_num at hlt
          obtain ⟨e, heB⟩ : ∃ e : Fin 3, e ∉ B := by
            by_contra hall; push Not at hall
            exact hBne (Set.eq_univ_of_forall hall)
          have hins : (insert e B).encard ≤ 2 := by
            rw [Set.encard_insert_of_notMem heB]
            have hBfin : B.Finite := Set.toFinite B
            rw [← hBfin.cast_ncard_eq] at hlt ⊢
            have : B.ncard < 2 := by exact_mod_cast hlt
            exact_mod_cast (show B.ncard + 1 ≤ 2 by omega)
          exact heB (hBmax.2 hins (Set.subset_insert e B) (Set.mem_insert e B))
        have hdiff : (B \ I).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
          have := (Set.encard_le_encard hempty).trans_lt hI_lt
          rw [hB2] at this
          exact lt_irrefl _ this
        obtain ⟨e, heB, heI⟩ := hdiff
        have hins : (insert e I).encard ≤ 2 := by
          rw [Set.encard_insert_of_notMem heI]
          have hIfin : I.Finite := Set.toFinite I
          rw [← hIfin.cast_ncard_eq] at hI_lt ⊢
          have : I.ncard < 2 := by exact_mod_cast hI_lt
          exact_mod_cast (show I.ncard + 1 ≤ 2 by omega)
        exact not_le_of_gt (hnone e ⟨heB, heI⟩) hins)
      (fun I hI ↦ by
        have hIfin : I.Finite := Set.toFinite I
        exact hI I (Set.Subset.refl I) hIfin)
      (fun _ _ ↦ Set.subset_univ _)
  let M : Matroid (Fin 3) := IM.matroid
  have hE : M.E = Set.univ := rfl
  have hInd_iff : ∀ I : Set (Fin 3), M.Indep I ↔ I.encard ≤ 2 := fun _ ↦ Iff.rfl
  have hLoopless : M.Loopless := by
    rw [Matroid.loopless_iff_forall_not_isLoop]
    intro e _ hl
    exact hl.dep.not_indep (by rw [hInd_iff]; simp)
  have hrk_eq : ∀ S : Finset (Fin 3), M.rk (S : Set (Fin 3)) = min S.card 2 := by
    intro S
    have : M.RankFinite := inferInstance
    apply le_antisymm
    · rw [le_min_iff]
      refine ⟨?_, ?_⟩
      · simpa using M.rk_le_ncard (Finset.finite_toSet S)
      · obtain ⟨I, hI⟩ := M.exists_isBasis' (S : Set (Fin 3))
        have hIfin : I.Finite := Set.toFinite I
        have h1 : (M.rk (S : Set (Fin 3)) : ℕ∞) = I.encard := by
          rw [M.cast_rk_eq (M.isRkFinite_set _), ← hI.encard_eq_eRk]
        have h2 : I.encard ≤ 2 := (hInd_iff I).mp hI.indep
        rw [← h1] at h2
        exact_mod_cast h2
    · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_left S.card 2)
      have hTind : M.Indep (T : Set (Fin 3)) := by
        rw [hInd_iff, Set.encard_coe_eq_coe_finsetCard, hTcard]
        exact_mod_cast Nat.min_le_right S.card 2
      have h1 : (T : Set (Fin 3)).ncard ≤ M.rk (S : Set (Fin 3)) := by
        rw [← hTind.rk_eq_ncard]
        exact M.rk_mono (Finset.coe_subset.mpr hTS)
      simpa [hTcard] using h1
  let w : Fin 3 → ℝ := ![5, 3, 1]
  have hw : ∀ e, 0 ≤ w e := fun e ↦ by fin_cases e <;> norm_num [w]
  let S₁ : Finset (Fin 3) := {0}
  let S₂ : Finset (Fin 3) := {0, 1}
  let S₃ : Finset (Fin 3) := {0, 1, 2}
  let y : Finset (Fin 3) → ℝ := fun S ↦
    if S = S₁ then 2 else if S = S₂ then 2 else if S = S₃ then 1 else 0
  have h12 : S₁ ≠ S₂ := by decide
  have h13 : S₁ ≠ S₃ := by decide
  have h23 : S₂ ≠ S₃ := by decide
  have hy0 : ∀ S, 0 ≤ y S := fun S ↦ by dsimp only [y]; split_ifs <;> norm_num
  have hfeas : IsMatroidDualFeasible w y := by
    refine ⟨hy0, fun e ↦ ?_⟩
    have hsub : ({S₁, S₂, S₃} : Finset (Finset (Fin 3))) ⊆ Finset.univ := Finset.subset_univ _
    have hsum : (∑ S : Finset (Fin 3), if e ∈ S then y S else 0) =
        (if e ∈ S₁ then y S₁ else 0) + (if e ∈ S₂ then y S₂ else 0) +
        (if e ∈ S₃ then y S₃ else 0) := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
      · intro S _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [y, hnot.1, hnot.2.1, hnot.2.2]
    rw [hsum]
    fin_cases e <;> simp [w, y, S₁, S₂, S₃, h12.symm, h13.symm, h23.symm] <;>
      norm_num
  have hobj : ∑ S : Finset (Fin 3), (M.rk (S : Set (Fin 3)) : ℝ) * y S = 8 := by
    have hsub : ({S₁, S₂, S₃} : Finset (Finset (Fin 3))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
      have hr1 : M.rk (S₁ : Set (Fin 3)) = 1 := by rw [hrk_eq]; decide
      have hr2 : M.rk (S₂ : Set (Fin 3)) = 2 := by rw [hrk_eq]; decide
      have hr3 : M.rk (S₃ : Set (Fin 3)) = 2 := by rw [hrk_eq]; decide
      simp [y, hr1, hr2, hr3, h12.symm, h13.symm, h23.symm]
      norm_num
    · intro S _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [y, hnot.1, hnot.2.1, hnot.2.2]
  have hworth_ge : 8 ≤ matroidWorth M w := by
    have hI : M.Indep (S₂ : Set (Fin 3)) := by
      rw [hInd_iff, Set.encard_coe_eq_coe_finsetCard]
      have : S₂.card = 2 := by decide
      rw [this]
      norm_num
    have h1 := sum_le_matroidWorthOn (M := M) (w := w) (Finset.subset_univ S₂) hI
    have hsum2 : ∑ e ∈ S₂, w e = 8 := by
      rw [Finset.sum_pair (by decide)]
      norm_num [w]
    unfold matroidWorth
    linarith
  have hworth_le : matroidWorth M w ≤ 8 := by
    rw [← hobj]
    exact matroidWorthOn_le_of_dual hfeas.1 fun e _ ↦ hfeas.2 e
  have hworth : matroidWorth M w = 8 := le_antisymm hworth_le hworth_ge
  have hopt : IsMatroidDualOptimal M w y := by
    refine ⟨hfeas, fun y' hy' ↦ ?_⟩
    rw [hobj, ← hworth]
    exact matroidWorthOn_le_of_dual hy'.1 fun e _ ↦ hy'.2 e
  exact ⟨M, hLoopless, w, y, hE, hw, hworth,
    (inMatroidCore_iff_isMatroidDualOptimal_of_loopless hE hw y).mpr hopt, hopt⟩

end Papers.arxiv_2209_04903
