module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Isha Slavin and Daniel McKenzie, "Adapting Zeroth Order Algorithms for Comparison-Based
Optimization", arXiv:2210.05824 (2022), https://arxiv.org/abs/2210.05824. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, algorithms, statements, and proofs formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Computability.QueryComplexity.StepCountedOracle
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2210_05824.Oracles

/-!
# Comparison-Based Optimization Algorithms and ZOO-to-CBO Compilation

Formalization of Section 2 of Isha Slavin and Daniel McKenzie,
*Adapting Zeroth Order Algorithms for Comparison-Based Optimization* (`arXiv:2210.05824`,
`main.tex`), modeling comparison-based minimization and sorting,
ZOO-to-CBO compilation under Property 2.1 on `QueryComplexity.OracleAlg` decision trees, query
complexity bounds, monotone transformation invariance, and separation from `RSGF`.

## Main declarations

- **Algorithm 2.2 (`CompMin`)**: `compMinAlg`, `compMinAlg_queries`, `compMinAlg_queries_le`,
  `compMinAlg_run_le`, `f_compMinAlg_run_eq_inf'`,
  `compMinAlg_run_eq_of_isStrictComparisonOracle`, `compMinAlg_run_unique_eq`,
  `compMinAlg_run_unique_eq_of_isStrictComparisonOracle`, `compMinAlg_fin2_tie_witness`,
  `compMinAlg_euclidean_fin2_tie_witness`.
- **Algorithm 2.1 (`CompSort`) and Erratum 3**: `compSortAlg`, `compSortAlg_queries`,
  `compSortAlg_queries_le_sq`, `monotone_compSortAlg_run`,
  `monotone_compSortAlg_run_of_isStrictComparisonOracle`, `compSortAlg_run_eq_tupleSort`,
  `compSortAlg_run_eq_tupleSort_of_isStrictComparisonOracle`, `compSortLiteralAlg`,
  `compSortLiteralAlg_not_sorted_fin3`, `compSortLiteralAlg_euclidean_not_sorted`.
- **Property 2.1, compilation, and complexity**: `zooEvalAlg`, `canonicalArgmin`,
  `ComparisonOnlyIter`, `ComparisonOnlyIter.toZOOAlg`, `ComparisonOnlyIter.toCBOAlg`,
  `comparisonOnlyRollout`, `comparisonOnlyZOORollout`, `toZOOAlg_queries`,
  `toCBOAlg_argmin_queries`, `toCBOAlg_sort_queries`, `toCBOAlg_sort_queries_le`,
  `comparisonOnlyRollout_queries_le`, `comparisonOnlyRollout_argmin_queries_le`,
  `comparisonOnlyIter_cbo_run_eq_of_injective`, `comparisonOnlyRollout_run_eq_zoo_of_injective`,
  `toCBOAlg_run_comp_strictMono`, `toZOOAlg_run_comp_strictMono`, `rsgfStep`,
  `rsgfStep_not_monotone_invariant`, `nelderMead_compSort_queries`,
  `nelderMead_compSort_queries_isBigO`.

## Source correspondence

- `main.tex` (`arXiv:2210.05824`, Section 2 `\label{sec:main}`):
  - Property 2.1 (`\label{prop:Comparisons Only}`, lines 135–138): `zooEvalAlg`,
    `canonicalArgmin`, `ComparisonOnlyIter`, `ComparisonOnlyIter.toZOOAlg`,
    `ComparisonOnlyIter.toCBOAlg`, `comparisonOnlyIter_cbo_run_eq_of_injective`.
  - Monotone invariance and `RSGF` (lines 140–150): `toCBOAlg_run_comp_strictMono`, `rsgfStep`,
    `rsgfStep_not_monotone_invariant`.
  - Algorithm 2.1 (`\label{alg:CompSort}`, lines 206–222): `compSortAlg`, `compSortAlg_queries`,
    `monotone_compSortAlg_run`, `compSortAlg_run_eq_tupleSort`, `compSortLiteralAlg`,
    `compSortLiteralAlg_not_sorted_fin3`.
  - Algorithm 2.2 (`\label{alg:CompMax}`, lines 224–257): `compMinAlg`, `compMinAlg_queries`,
    `compMinAlg_run_le`, `f_compMinAlg_run_eq_inf'`,
    `compMinAlg_run_eq_of_isStrictComparisonOracle`, `compMinAlg_run_unique_eq`,
    `compMinAlg_fin2_tie_witness`.
  - Theorem 2.2 (lines 317–322): `toZOOAlg_queries`, `toCBOAlg_argmin_queries`,
    `toCBOAlg_argmin_queries_le`, `toCBOAlg_sort_queries`, `toCBOAlg_sort_queries_le`,
    `comparisonOnlyRollout_queries_le`, `comparisonOnlyRollout_argmin_queries_le`.
  - Remark 2.3 (Nelder-Mead, lines 324–326): `nelderMead_compSort_queries`,
    `nelderMead_compSort_queries_isBigO`.

## Formalization Notes

- **Inner loop bound in `CompSort` (Section 2, Algorithm 2.1,
  lines 213–219)**: Algorithm 2.1 writes outer loop $i = 1, \dots, m - 1$ and inner loop
  $j = 1, \dots, m - i - 2$ (1-indexed), leaving the last two entries uncompared for $m \ge 2$
  and executing zero inner iterations for $m = 3$ (`compSortLiteralAlg_not_sorted_fin3`,
  `compSortLiteralAlg_euclidean_not_sorted`). Using inner pass length $m - 1 - i$ (0-indexed) in
  `compSortAlg` restores sorting (`monotone_compSortAlg_run`, `compSortAlg_run_eq_tupleSort`) with
  $m(m - 1)/2 \le m^2$ queries.
-/

public section

namespace Papers.arxiv_2210_05824

open Asymptotics QueryComplexity

private lemma fin_foldl_succ_last {α : Type*} (n : ℕ) (f : α → Fin (n + 1) → α) (init : α) :
    Fin.foldl (n + 1) f init =
      f (Fin.foldl n (fun acc i ↦ f acc i.castSucc) init) (Fin.last n) := by
  induction n generalizing init with
  | zero => simp [Fin.foldl_succ]
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ]
    exact ih (fun acc i ↦ f acc i.succ) (f init 0)

private lemma fin_foldl_inv {α : Type*} (P : ℕ → α → Prop) {n : ℕ}
    (f : α → Fin n → α) {init : α} (h0 : P 0 init)
    (hstep : ∀ (k : Fin n) (acc : α), P k.val acc → P (k.val + 1) (f acc k)) :
    P n (Fin.foldl n f init) := by
  induction n generalizing init with
  | zero => exact h0
  | succ n ih =>
    rw [fin_foldl_succ_last]
    have hpref : P n (Fin.foldl n (fun acc i ↦ f acc i.castSucc) init) :=
      ih (fun acc i ↦ f acc i.castSucc) h0 fun k acc hk ↦ hstep k.castSucc acc hk
    exact hstep (Fin.last n) _ hpref

private lemma comparisonOracle_strict_spec {E : Type*} (f : E → ℝ) (x y : E) :
    (f x < f y → comparisonOracle f x y = 1) ∧
      (f y < f x → comparisonOracle f x y = -1) :=
  ⟨comparisonOracle_of_lt f, comparisonOracle_of_gt f⟩

private lemma isStrictComparisonOracle_strict_spec {E : Type*} {f : E → ℝ} {C : E → E → ℤ}
    (hC : IsStrictComparisonOracle f C) (x y : E) :
    (f x < f y → C x y = 1) ∧ (f y < f x → C x y = -1) :=
  ⟨hC.eq_one_of_lt, hC.eq_neg_one_of_lt⟩

/-! ### 1. Comparison-Based Minimum (`CompMin`) -/

/-- Comparison-based minimum-finding decision tree (`CompMin`) over a nonempty indexed family
`z : Fin m → E` (`[NeZero m]`), parameterized by tie-breaking bits
`tieCoin : Fin (m - 1) → Bool`. Starting from `0`, it queries `(z best, z (k + 1))`, keeping
`best` on `1`, updating to `k + 1` on `-1`, and breaking ties via `tieCoin k`. -/
def compMinAlg {E : Type*} {m : ℕ} [NeZero m] (z : Fin m → E)
    (tieCoin : Fin (m - 1) → Bool := fun _ ↦ true) :
    OracleAlg (E × E) (fun _ ↦ ℤ) (Fin m) :=
  OracleAlg.foldFin (m - 1) (fun best k ↦
    (OracleAlg.singleQuery (z best, z ⟨k.val + 1, by have hk := k.isLt; omega⟩)).map fun ans ↦
      if ans = -1 then ⟨k.val + 1, by have hk := k.isLt; omega⟩
      else if ans = 1 then best
      else if tieCoin k then best
      else ⟨k.val + 1, by have hk := k.isLt; omega⟩) 0

/-- Definitional unfolding of `Papers.arxiv_2210_05824.compMinAlg`. -/
theorem compMinAlg_def {E : Type*} {m : ℕ} [NeZero m] (z : Fin m → E)
    (tieCoin : Fin (m - 1) → Bool) :
    compMinAlg z tieCoin = OracleAlg.foldFin (m - 1) (fun best k ↦
      (OracleAlg.singleQuery (z best, z ⟨k.val + 1, by have hk := k.isLt; omega⟩)).map fun ans ↦
        if ans = -1 then ⟨k.val + 1, by have hk := k.isLt; omega⟩
        else if ans = 1 then best
        else if tieCoin k then best
        else ⟨k.val + 1, by have hk := k.isLt; omega⟩) 0 := by
  unfold compMinAlg
  rfl

/-- `compMinAlg` issues exactly `m - 1` oracle queries against every oracle `O : E × E → ℤ`. -/
theorem compMinAlg_queries {E : Type*} {m : ℕ} [NeZero m] (z : Fin m → E)
    (tieCoin : Fin (m - 1) → Bool) (O : E × E → ℤ) :
    (compMinAlg z tieCoin).queries O = m - 1 := by
  rw [compMinAlg_def, OracleAlg.queries_foldFin_eq_sum]
  simp [OracleAlg.queries_map, OracleAlg.queries_singleQuery]

/-- `compMinAlg` issues at most `m - 1` oracle queries against every oracle `O : E × E → ℤ`. -/
theorem compMinAlg_queries_le {E : Type*} {m : ℕ} [NeZero m] (z : Fin m → E)
    (tieCoin : Fin (m - 1) → Bool) (O : E × E → ℤ) :
    (compMinAlg z tieCoin).queries O ≤ m - 1 :=
  (compMinAlg_queries z tieCoin O).le

private lemma compMinAlg_run_le_of_strict {E : Type*} {m : ℕ} [NeZero m] (z : Fin m → E)
    (tieCoin : Fin (m - 1) → Bool) (f : E → ℝ) (O : E × E → ℤ)
    (hO : ∀ x y, (f x < f y → O (x, y) = 1) ∧ (f y < f x → O (x, y) = -1)) (i : Fin m) :
    f (z ((compMinAlg z tieCoin).run O)) ≤ f (z i) := by
  rw [compMinAlg_def, OracleAlg.run_foldFin]
  simp only [OracleAlg.run_map, OracleAlg.run_singleQuery]
  let P : ℕ → Fin m → Prop := fun k best ↦ ∀ j : Fin m, j.val ≤ k → f (z best) ≤ f (z j)
  have h0 : P 0 (0 : Fin m) := fun j hj ↦ by
    have hj0 : j = 0 := Fin.ext (by simpa using Nat.eq_zero_of_le_zero hj)
    rw [hj0]
  refine (fin_foldl_inv P (n := m - 1) _ h0 fun k best hk j hj ↦ ?_) i (Nat.le_pred_of_lt i.isLt)
  let nxt : Fin m := ⟨k.val + 1, by have hklt := k.isLt; omega⟩
  let ans := O (z best, z nxt)
  let best' : Fin m :=
    if ans = -1 then nxt else if ans = 1 then best else if tieCoin k then best else nxt
  have hstep_le : f (z best') ≤ f (z best) ∧ f (z best') ≤ f (z nxt) := by
    rcases lt_trichotomy (f (z best)) (f (z nxt)) with hlt | heq | hgt
    · have hans : ans = 1 := (hO (z best) (z nxt)).1 hlt
      simp only [best', hans]
      exact ⟨le_rfl, hlt.le⟩
    · dsimp only [best']
      split_ifs <;> simp [heq]
    · have hans : ans = -1 := (hO (z best) (z nxt)).2 hgt
      simp only [best', hans]
      exact ⟨hgt.le, le_rfl⟩
  change f (z best') ≤ f (z j)
  rcases Nat.eq_or_lt_of_le hj with hEq | hLt
  · have hj_nxt : j = nxt := Fin.ext hEq
    simpa only [hj_nxt] using hstep_le.2
  · exact hstep_le.1.trans (hk j (Nat.lt_succ_iff.mp hLt))

/-- For every objective `f : E → ℝ`, tie-breaking choice `tieCoin`, and candidate index `i`,
`compMinAlg` under `comparisonOracle f` achieves objective value at most `f (z i)`. -/
theorem compMinAlg_run_le {E : Type*} {m : ℕ} [NeZero m] (z : Fin m → E)
    (tieCoin : Fin (m - 1) → Bool) (f : E → ℝ) (i : Fin m) :
    f (z ((compMinAlg z tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2))) ≤ f (z i) :=
  compMinAlg_run_le_of_strict z tieCoin f (fun p ↦ comparisonOracle f p.1 p.2)
    (fun x y ↦ comparisonOracle_strict_spec f x y) i

/-- Objective value of `compMinAlg` under `comparisonOracle f` equals
`Finset.univ.inf' Finset.univ_nonempty (f ∘ z)`. -/
theorem f_compMinAlg_run_eq_inf' {E : Type*} {m : ℕ} [NeZero m] (z : Fin m → E)
    (tieCoin : Fin (m - 1) → Bool) (f : E → ℝ) :
    f (z ((compMinAlg z tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2))) =
      Finset.univ.inf' Finset.univ_nonempty (f ∘ z) := by
  refine le_antisymm ?_ (Finset.inf'_le (f ∘ z) (Finset.mem_univ _))
  exact Finset.le_inf' Finset.univ_nonempty (f ∘ z) fun i _ ↦ compMinAlg_run_le z tieCoin f i

/-- For any strict comparison oracle `C` satisfying `IsStrictComparisonOracle f C`, `compMinAlg`
attains the exact minimum of `f ∘ z`. -/
theorem compMinAlg_run_eq_of_isStrictComparisonOracle {E : Type*} {m : ℕ} [NeZero m]
    (z : Fin m → E) (tieCoin : Fin (m - 1) → Bool) (f : E → ℝ) (C : E → E → ℤ)
    (hC : IsStrictComparisonOracle f C) :
    f (z ((compMinAlg z tieCoin).run (fun p ↦ C p.1 p.2))) =
      Finset.univ.inf' Finset.univ_nonempty (f ∘ z) := by
  refine le_antisymm ?_ (Finset.inf'_le (f ∘ z) (Finset.mem_univ _))
  refine Finset.le_inf' Finset.univ_nonempty (f ∘ z) fun i _ ↦ ?_
  exact compMinAlg_run_le_of_strict z tieCoin f (fun p ↦ C p.1 p.2)
    (fun x y ↦ isStrictComparisonOracle_strict_spec hC x y) i

/-- When `z` has a unique minimizer `i₀` under `f`, `compMinAlg` returns `i₀` regardless of
`tieCoin`. -/
theorem compMinAlg_run_unique_eq {E : Type*} {m : ℕ} [NeZero m] (z : Fin m → E)
    (tieCoin : Fin (m - 1) → Bool) (f : E → ℝ) {i₀ : Fin m}
    (huniq : ∀ j : Fin m, j ≠ i₀ → f (z i₀) < f (z j)) :
    (compMinAlg z tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2) = i₀ := by
  by_contra hne
  have hle := compMinAlg_run_le z tieCoin f i₀
  have hlt := huniq _ hne
  linarith

/-- Unique-minimizer guarantee for `compMinAlg` under any `IsStrictComparisonOracle f C`. -/
theorem compMinAlg_run_unique_eq_of_isStrictComparisonOracle {E : Type*} {m : ℕ} [NeZero m]
    (z : Fin m → E) (tieCoin : Fin (m - 1) → Bool) (f : E → ℝ) (C : E → E → ℤ)
    (hC : IsStrictComparisonOracle f C) {i₀ : Fin m}
    (huniq : ∀ j : Fin m, j ≠ i₀ → f (z i₀) < f (z j)) :
    (compMinAlg z tieCoin).run (fun p ↦ C p.1 p.2) = i₀ := by
  by_contra hne
  have hle := compMinAlg_run_le_of_strict z tieCoin f (fun p ↦ C p.1 p.2)
    (fun x y ↦ isStrictComparisonOracle_strict_spec hC x y) i₀
  have hlt := huniq _ hne
  linarith

private lemma fin1_bool_eq_const (c : Fin 1 → Bool) (b : Bool) (h : c 0 = b) :
    c = fun _ ↦ b := by
  funext i
  have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_pred_of_lt i.isLt))
  subst hi
  exact h

/-- Tie-breaking witness for `compMinAlg` at `m = 2`: when `f (z 0) = f (z 1)`, both `0` and `1`
attain the minimum, and each occurs for `1 / 2` of the coin choices `Fin 1 → Bool`. -/
theorem compMinAlg_fin2_tie_witness {E : Type*} (z : Fin 2 → E) (f : E → ℝ)
    (htie : f (z 0) = f (z 1)) :
    (∀ tieCoin : Fin 1 → Bool,
      f (z ((compMinAlg z tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2))) = f (z 0)) ∧
    (((Finset.univ.filter fun c : Fin 1 → Bool ↦
      (compMinAlg z c).run (fun p ↦ comparisonOracle f p.1 p.2) = 0).card : ℝ) /
        Fintype.card (Fin 1 → Bool) = 1 / 2) ∧
    (((Finset.univ.filter fun c : Fin 1 → Bool ↦
      (compMinAlg z c).run (fun p ↦ comparisonOracle f p.1 p.2) = 1).card : ℝ) /
        Fintype.card (Fin 1 → Bool) = 1 / 2) := by
  have hc : comparisonOracle f (z 0) (z 1) = 0 := comparisonOracle_of_eq f htie
  have heval : ∀ c : Fin 1 → Bool,
      (compMinAlg z c).run (fun p ↦ comparisonOracle f p.1 p.2) =
        if c 0 then (0 : Fin 2) else 1 := by
    intro c
    rw [compMinAlg_def, OracleAlg.run_foldFin, Fin.foldl_succ]
    simp [Fin.foldl_zero, OracleAlg.run_map, OracleAlg.run_singleQuery, hc]
  have hfilter : ∀ (b : Bool) (target : Fin 2),
      (if b then (0 : Fin 2) else 1) = target →
      (Finset.univ.filter fun c : Fin 1 → Bool ↦
        (compMinAlg z c).run (fun p ↦ comparisonOracle f p.1 p.2) = target) =
        {fun _ : Fin 1 ↦ b} := by
    intro b target htb
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, heval c]
    refine ⟨fun hcval ↦ fin1_bool_eq_const c b ?_, fun hceq ↦ by rw [hceq, htb]⟩
    cases hc0 : c 0 <;> cases hb : b
    · rfl
    · simp only [hc0] at hcval; simp only [hb] at htb
      exact absurd (htb.trans hcval.symm) (by decide)
    · simp only [hc0] at hcval; simp only [hb] at htb
      exact absurd (htb.trans hcval.symm) (by decide)
    · rfl
  refine ⟨fun c ↦ ?_, ?_, ?_⟩
  · rw [heval c]; cases c 0 <;> simp [htie]
  · rw [hfilter true 0 rfl, Finset.card_singleton, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]; norm_num
  · rw [hfilter false 1 rfl, Finset.card_singleton, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]; norm_num

/-- Concrete tie-breaking witness on `EuclideanSpace ℝ (Fin 2)` with `f z = ‖z‖ ^ 2` and
distinct tied points `(1, 0) ≠ (0, 1)`. -/
theorem compMinAlg_euclidean_fin2_tie_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    z 0 ≠ z 1 ∧
    (∀ tieCoin : Fin 1 → Bool,
      f (z ((compMinAlg z tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2))) = 1) ∧
    (((Finset.univ.filter fun c : Fin 1 → Bool ↦
      (compMinAlg z c).run (fun p ↦ comparisonOracle f p.1 p.2) = 0).card : ℝ) /
        Fintype.card (Fin 1 → Bool) = 1 / 2) ∧
    (((Finset.univ.filter fun c : Fin 1 → Bool ↦
      (compMinAlg z c).run (fun p ↦ comparisonOracle f p.1 p.2) = 1).card : ℝ) /
        Fintype.card (Fin 1 → Bool) = 1 / 2) := by
  intro f z
  have hne : z 0 ≠ z 1 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [z] at h0
  have hf0 : f (z 0) = 1 := by simp [f, z, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hf1 : f (z 1) = 1 := by simp [f, z, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hw := compMinAlg_fin2_tie_witness z f (hf0.trans hf1.symm)
  refine ⟨hne, fun c ↦ (hw.1 c).trans hf0, hw.2.1, hw.2.2⟩

/-! ### 2. Comparison-Based Sort (`CompSort`) and Inner-Loop Witness -/

/-- Comparison-based Bubble Sort decision tree (`CompSort`) over `z : Fin m → E`, returning a
sorting permutation `π : Equiv.Perm (Fin m)`. Outer pass `i : Fin (m - 1)` sweeps
`j : Fin (m - 1 - i.val)` querying `(z (π (j + 1)), z (π j))` and swapping positions `j` and
`j + 1` in `π` iff the oracle answers `1`. -/
def compSortAlg {E : Type*} (m : ℕ) (z : Fin m → E) :
    OracleAlg (E × E) (fun _ ↦ ℤ) (Equiv.Perm (Fin m)) :=
  OracleAlg.foldFin (m - 1) (fun π i ↦
    OracleAlg.foldFin (m - 1 - i.val) (fun acc j ↦
      let j₀ : Fin m := ⟨j.val, by have hj := j.isLt; have hi := i.isLt; omega⟩
      let j₁ : Fin m := ⟨j.val + 1, by have hj := j.isLt; have hi := i.isLt; omega⟩
      (OracleAlg.singleQuery (z (acc j₁), z (acc j₀))).map
        fun ans ↦ if ans = 1 then acc * Equiv.swap j₀ j₁ else acc) π) (Equiv.refl (Fin m))

/-- Definitional unfolding of `Papers.arxiv_2210_05824.compSortAlg`. -/
theorem compSortAlg_def {E : Type*} (m : ℕ) (z : Fin m → E) :
    compSortAlg m z = OracleAlg.foldFin (m - 1) (fun π i ↦
      OracleAlg.foldFin (m - 1 - i.val) (fun acc j ↦
        let j₀ : Fin m := ⟨j.val, by have hj := j.isLt; have hi := i.isLt; omega⟩
        let j₁ : Fin m := ⟨j.val + 1, by have hj := j.isLt; have hi := i.isLt; omega⟩
        (OracleAlg.singleQuery (z (acc j₁), z (acc j₀))).map
          fun ans ↦ if ans = 1 then acc * Equiv.swap j₀ j₁ else acc) π) (Equiv.refl (Fin m)) := by
  unfold compSortAlg
  rfl

private lemma sum_sub_fin_eq (k : ℕ) :
    (∑ i : Fin k, (k - i.val)) = (k + 1) * k / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero]
    have htail : (∑ i : Fin k, (k + 1 - (i.succ : ℕ))) = (k + 1) * k / 2 := by
      simpa [Fin.val_succ, Nat.succ_sub_succ_eq_sub] using ih
    rw [htail]
    have hmul : (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by ring
    omega

/-- `compSortAlg m z` issues exactly `m * (m - 1) / 2` oracle queries against every
`O : E × E → ℤ`. -/
theorem compSortAlg_queries {E : Type*} (m : ℕ) (z : Fin m → E) (O : E × E → ℤ) :
    (compSortAlg m z).queries O = m * (m - 1) / 2 := by
  rw [compSortAlg_def, OracleAlg.queries_foldFin_eq_sum]
  have hinner : ∀ acc (i : Fin (m - 1)),
      (OracleAlg.foldFin (m - 1 - i.val)
        (fun acc' (j : Fin (m - 1 - i.val)) ↦
          let j₀ : Fin m := ⟨j.val, by have hj := j.isLt; have hi := i.isLt; omega⟩
          let j₁ : Fin m := ⟨j.val + 1, by have hj := j.isLt; have hi := i.isLt; omega⟩
          (OracleAlg.singleQuery (z (acc' j₁), z (acc' j₀))).map
            fun ans ↦ if ans = 1 then acc' * Equiv.swap j₀ j₁ else acc')
        acc).queries O = m - 1 - i.val := by
    intro acc i
    rw [OracleAlg.queries_foldFin_eq_sum]
    simp [OracleAlg.queries_map, OracleAlg.queries_singleQuery]
  rw [Finset.sum_congr rfl (fun i _ ↦ hinner _ i), sum_sub_fin_eq]
  cases m with
  | zero => simp
  | succ m' => simp

/-- `compSortAlg m z` issues at most `m ^ 2` oracle queries against every `O : E × E → ℤ`. -/
theorem compSortAlg_queries_le_sq {E : Type*} (m : ℕ) (z : Fin m → E) (O : E × E → ℤ) :
    (compSortAlg m z).queries O ≤ m ^ 2 := by
  rw [compSortAlg_queries]
  have hle : m * (m - 1) ≤ m ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left m (Nat.sub_le m 1)
  exact (Nat.div_le_self (m * (m - 1)) 2).trans hle

private lemma compSort_swap_spec {E : Type*} {m : ℕ} (z : Fin m → E) (f : E → ℝ)
    (O : E × E → ℤ)
    (hO : ∀ x y, (f x < f y → O (x, y) = 1) ∧ (f y < f x → O (x, y) = -1))
    (acc : Equiv.Perm (Fin m)) {j₀ j₁ : Fin m} (_ : j₀ ≠ j₁) :
    let acc' := if O (z (acc j₁), z (acc j₀)) = 1 then acc * Equiv.swap j₀ j₁ else acc
    f (z (acc' j₀)) ≤ f (z (acc' j₁)) ∧
      f (z (acc' j₁)) = max (f (z (acc j₀))) (f (z (acc j₁))) ∧
      (∀ a, a ≠ j₀ → a ≠ j₁ → acc' a = acc a) ∧
      (∀ a, acc' a = acc j₀ ∨ acc' a = acc j₁ ∨ acc' a = acc a) := by
  intro acc'
  have hparts : (∀ a, a ≠ j₀ → a ≠ j₁ → acc' a = acc a) ∧
      (∀ a, acc' a = acc j₀ ∨ acc' a = acc j₁ ∨ acc' a = acc a) := by
    dsimp only [acc']; split_ifs
    · refine ⟨fun a h0 h1 ↦ by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h0 h1],
        fun a ↦ ?_⟩
      by_cases ha0 : a = j₀
      · subst ha0; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact Or.inr (Or.inl rfl)
      · by_cases ha1 : a = j₁
        · subst ha1; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]; exact Or.inl rfl
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha0 ha1]; exact Or.inr (Or.inr rfl)
    · exact ⟨fun _ _ _ ↦ rfl, fun _ ↦ Or.inr (Or.inr rfl)⟩
  refine ⟨?_, ?_, hparts.1, hparts.2⟩ <;>
    rcases lt_trichotomy (f (z (acc j₁))) (f (z (acc j₀))) with hlt | heq | hgt
  · simp only [acc', (hO _ _).1 hlt, ↓reduceIte, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hlt.le
  · dsimp only [acc']; split_ifs
    · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, heq]
    · exact heq.symm.le
  · have hne1 : O (z (acc j₁), z (acc j₀)) ≠ 1 := by rw [(hO _ _).2 hgt]; decide
    simp only [acc', hne1, ↓reduceIte]; exact hgt.le
  · simp only [acc', (hO _ _).1 hlt, ↓reduceIte, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact (max_eq_left hlt.le).symm
  · dsimp only [acc']; split_ifs
    · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right, heq]
    · simp [heq]
  · have hne1 : O (z (acc j₁), z (acc j₀)) ≠ 1 := by rw [(hO _ _).2 hgt]; decide
    simp only [acc', hne1, ↓reduceIte]; exact (max_eq_right hgt.le).symm

private lemma run_compSortStep {E : Type*} {m : ℕ} (z : Fin m → E) (acc : Equiv.Perm (Fin m))
    (j₀ j₁ : Fin m) (O : E × E → ℤ) :
    ((OracleAlg.singleQuery (z (acc j₁), z (acc j₀))).map
      fun ans ↦ if ans = 1 then acc * Equiv.swap j₀ j₁ else acc).run O =
      if O (z (acc j₁), z (acc j₀)) = 1 then acc * Equiv.swap j₀ j₁ else acc :=
  rfl

private lemma monotone_compSortAlg_run_of_strict {E : Type*} {m : ℕ} (z : Fin m → E)
    (f : E → ℝ) (O : E × E → ℤ)
    (hO : ∀ x y, (f x < f y → O (x, y) = 1) ∧ (f y < f x → O (x, y) = -1)) :
    Monotone (fun k : Fin m ↦ f (z ((compSortAlg m z).run O k))) := by
  cases m with
  | zero => exact fun i ↦ i.elim0
  | succ m' =>
    rw [compSortAlg_def, OracleAlg.run_foldFin]
    let outerInv : ℕ → Equiv.Perm (Fin (m' + 1)) → Prop :=
      fun i π ↦ ∀ a b : Fin (m' + 1), a ≤ b → m' + 1 - i ≤ b.val → f (z (π a)) ≤ f (z (π b))
    have h0 : outerInv 0 (Equiv.refl (Fin (m' + 1))) := fun _ b _ hb ↦ by
      have hb_lt := b.isLt; omega
    have hmono : ∀ π : Equiv.Perm (Fin (m' + 1)), outerInv m' π →
        Monotone (fun k : Fin (m' + 1) ↦ f (z (π k))) := fun π hπ a b hab ↦ by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le b.val) with hb0 | hbpos
      · have hab_eq : a = b := Fin.ext (by change a.val ≤ b.val at hab; omega)
        rw [hab_eq]
      · exact hπ a b hab (by omega)
    refine hmono _ (fin_foldl_inv outerInv (n := m') _ h0 fun i π hi ↦ ?_)
    rw [OracleAlg.run_foldFin]
    simp only [run_compSortStep]
    let len := m' - i.val
    let innerInv : ℕ → Equiv.Perm (Fin (m' + 1)) → Prop := fun k acc ↦
      (∀ a b : Fin (m' + 1), a ≤ b → len + 1 ≤ b.val → f (z (acc a)) ≤ f (z (acc b))) ∧
      (∀ (hk : k < m' + 1) (a : Fin (m' + 1)), a.val ≤ k →
        f (z (acc a)) ≤ f (z (acc ⟨k, hk⟩)))
    have hi0 : innerInv 0 π :=
      ⟨fun a b hab hb ↦ hi a b hab (by omega), fun hk a ha ↦ by
        have ha0 : a = ⟨0, hk⟩ := Fin.ext (by simpa using Nat.eq_zero_of_le_zero ha)
        rw [ha0]⟩
    have hpost : ∀ acc, innerInv len acc → outerInv (i.val + 1) acc := fun acc hacc a b hab hb ↦ by
      rcases Nat.eq_or_lt_of_le (show len ≤ b.val by omega) with hEq | hLt
      · have hlen_lt : len < m' + 1 := by omega
        have hb_eq : b = ⟨len, hlen_lt⟩ := Fin.ext hEq.symm
        rw [hb_eq]
        exact hacc.2 hlen_lt a (by change a.val ≤ b.val at hab; omega)
      · exact hacc.1 a b hab hLt
    refine hpost _ (fin_foldl_inv innerInv (n := len) _ hi0 fun j acc hj ↦ ?_)
    let j₀ : Fin (m' + 1) := ⟨j.val, by have hjl := j.isLt; have hil := i.isLt; omega⟩
    let j₁ : Fin (m' + 1) := ⟨j.val + 1, by have hjl := j.isLt; have hil := i.isLt; omega⟩
    have hjne : j₀ ≠ j₁ := fun h ↦ by
      have hv := congrArg Fin.val h; simp [j₀, j₁] at hv
    rcases compSort_swap_spec z f O hO acc hjne with ⟨hord, hmax, hfix, hmem⟩
    have hneVal : ∀ (x y : Fin (m' + 1)), x.val ≠ y.val → x ≠ y :=
      fun _ _ hxy h ↦ hxy (congrArg Fin.val h)
    refine ⟨fun a b hab hb ↦ ?_, fun hk a ha ↦ ?_⟩
    · have hbj0 : b ≠ j₀ := hneVal b j₀ (by change b.val ≠ j.val; have hjl := j.isLt; omega)
      have hbj1 : b ≠ j₁ := hneVal b j₁ (by change b.val ≠ j.val + 1; have hjl := j.isLt; omega)
      change f (z ((if O (z (acc j₁), z (acc j₀)) = 1 then acc * Equiv.swap j₀ j₁ else acc) a)) ≤
        f (z ((if O (z (acc j₁), z (acc j₀)) = 1 then acc * Equiv.swap j₀ j₁ else acc) b))
      rw [hfix b hbj0 hbj1]
      rcases hmem a with ha | ha | ha
      · rw [ha]; exact hj.1 j₀ b (Fin.mk_le_mk.2 (by have hjl := j.isLt; omega)) hb
      · rw [ha]; exact hj.1 j₁ b (Fin.mk_le_mk.2 (by have hjl := j.isLt; omega)) hb
      · rw [ha]; exact hj.1 a b hab hb
    · change f (z ((if O (z (acc j₁), z (acc j₀)) = 1 then acc * Equiv.swap j₀ j₁ else acc) a)) ≤
        f (z ((if O (z (acc j₁), z (acc j₀)) = 1 then
          acc * Equiv.swap j₀ j₁ else acc) ⟨j.val + 1, hk⟩))
      have hkn : (⟨j.val + 1, hk⟩ : Fin (m' + 1)) = j₁ := rfl
      rw [hkn]
      rcases Nat.eq_or_lt_of_le ha with hEq | hLt
      · have ha1 : a = j₁ := Fin.ext hEq; rw [ha1]
      · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hLt) with hEq0 | hLt0
        · have ha0 : a = j₀ := Fin.ext hEq0; rw [ha0]; exact hord
        · have haj0 : a ≠ j₀ := hneVal a j₀ (by change a.val ≠ j.val; omega)
          have haj1 : a ≠ j₁ := hneVal a j₁ (by change a.val ≠ j.val + 1; omega)
          rw [hfix a haj0 haj1, hmax]
          exact (hj.2 j₀.isLt a hLt0.le).trans (le_max_left _ _)

/-- For every `f : E → ℝ` and `z : Fin m → E`, `compSortAlg m z` under `comparisonOracle f`
sorts `k ↦ f (z k)` in nondecreasing order. -/
theorem monotone_compSortAlg_run {E : Type*} {m : ℕ} (z : Fin m → E) (f : E → ℝ) :
    Monotone (fun k : Fin m ↦
      f (z ((compSortAlg m z).run (fun p ↦ comparisonOracle f p.1 p.2) k))) :=
  monotone_compSortAlg_run_of_strict z f (fun p ↦ comparisonOracle f p.1 p.2)
    (fun x y ↦ comparisonOracle_strict_spec f x y)

/-- For any strict comparison oracle `C` satisfying `IsStrictComparisonOracle f C`,
`compSortAlg m z` sorts `k ↦ f (z k)` in nondecreasing order. -/
theorem monotone_compSortAlg_run_of_isStrictComparisonOracle {E : Type*} {m : ℕ} (z : Fin m → E)
    (f : E → ℝ) (C : E → E → ℤ) (hC : IsStrictComparisonOracle f C) :
    Monotone (fun k : Fin m ↦ f (z ((compSortAlg m z).run (fun p ↦ C p.1 p.2) k))) :=
  monotone_compSortAlg_run_of_strict z f (fun p ↦ C p.1 p.2)
    (fun x y ↦ isStrictComparisonOracle_strict_spec hC x y)

/-- When `f ∘ z` is injective, `compSortAlg m z` under `comparisonOracle f` equals
`Tuple.sort (f ∘ z)`. -/
theorem compSortAlg_run_eq_tupleSort {E : Type*} {m : ℕ} (z : Fin m → E) (f : E → ℝ)
    (hfz : Function.Injective (f ∘ z)) :
    (compSortAlg m z).run (fun p ↦ comparisonOracle f p.1 p.2) = Tuple.sort (f ∘ z) := by
  have huniq := Tuple.unique_monotone (monotone_compSortAlg_run z f) (Tuple.monotone_sort (f ∘ z))
  exact Equiv.ext fun k ↦ hfz (congrFun huniq k)

/-- When `f ∘ z` is injective, `compSortAlg m z` under any `IsStrictComparisonOracle f C` equals
`Tuple.sort (f ∘ z)`. -/
theorem compSortAlg_run_eq_tupleSort_of_isStrictComparisonOracle {E : Type*} {m : ℕ}
    (z : Fin m → E) (f : E → ℝ) (C : E → E → ℤ) (hC : IsStrictComparisonOracle f C)
    (hfz : Function.Injective (f ∘ z)) :
    (compSortAlg m z).run (fun p ↦ C p.1 p.2) = Tuple.sort (f ∘ z) := by
  have huniq := Tuple.unique_monotone
    (monotone_compSortAlg_run_of_isStrictComparisonOracle z f C hC) (Tuple.monotone_sort (f ∘ z))
  exact Equiv.ext fun k ↦ hfz (congrFun huniq k)

/-- Bubble Sort decision tree variant with shortened inner pass length `m - 1 - (i.val + 2)`,
leaving trailing elements uncompared. -/
def compSortLiteralAlg {E : Type*} (m : ℕ) (z : Fin m → E) :
    OracleAlg (E × E) (fun _ ↦ ℤ) (Equiv.Perm (Fin m)) :=
  OracleAlg.foldFin (m - 1) (fun π i ↦
    OracleAlg.foldFin (m - 1 - (i.val + 2)) (fun acc j ↦
      let j₀ : Fin m := ⟨j.val, by have hj := j.isLt; have hi := i.isLt; omega⟩
      let j₁ : Fin m := ⟨j.val + 1, by have hj := j.isLt; have hi := i.isLt; omega⟩
      (OracleAlg.singleQuery (z (acc j₁), z (acc j₀))).map
        fun ans ↦ if ans = 1 then acc * Equiv.swap j₀ j₁ else acc) π) (Equiv.refl (Fin m))

/-- Definitional unfolding of `Papers.arxiv_2210_05824.compSortLiteralAlg`. -/
theorem compSortLiteralAlg_def {E : Type*} (m : ℕ) (z : Fin m → E) :
    compSortLiteralAlg m z = OracleAlg.foldFin (m - 1) (fun π i ↦
      OracleAlg.foldFin (m - 1 - (i.val + 2)) (fun acc j ↦
        let j₀ : Fin m := ⟨j.val, by have hj := j.isLt; have hi := i.isLt; omega⟩
        let j₁ : Fin m := ⟨j.val + 1, by have hj := j.isLt; have hi := i.isLt; omega⟩
        (OracleAlg.singleQuery (z (acc j₁), z (acc j₀))).map
          fun ans ↦ if ans = 1 then acc * Equiv.swap j₀ j₁ else acc) π) (Equiv.refl (Fin m)) := by
  unfold compSortLiteralAlg
  rfl

private lemma compSortLiteralAlg_fin3_spec {E : Type*} (z : Fin 3 → E) (O₀ : E × E → ℤ) :
    (∀ O, (compSortLiteralAlg 3 z).queries O = 0) ∧
      (compSortLiteralAlg 3 z).run O₀ = Equiv.refl (Fin 3) := by
  have hzero : ∀ i : Fin 2, 3 - 1 - (i.val + 2) = 0 := fun i ↦ by omega
  refine ⟨fun O ↦ ?_, ?_⟩
  · rw [compSortLiteralAlg_def, OracleAlg.queries_foldFin_eq_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [OracleAlg.queries_foldFin_eq_sum]
    simp [hzero i]
  · rw [compSortLiteralAlg_def, OracleAlg.run_foldFin]
    refine fin_foldl_inv (fun _ π ↦ π = Equiv.refl (Fin 3)) (n := 2) _ rfl fun i acc hacc ↦ ?_
    rw [OracleAlg.run_foldFin]
    have hinner : ∀ n (hn : n = 0) (stepFn : Equiv.Perm (Fin 3) → Fin n → Equiv.Perm (Fin 3)),
        Fin.foldl n stepFn acc = acc := by
      intro n hn _
      subst hn
      rfl
    rw [hinner _ (hzero i) _, hacc]

/-- Counterexample on `z = ![2, 1, 0]` (`m = 3`) with `f = id`: `compSortLiteralAlg 3 z` performs
`0` queries, returns `Equiv.refl (Fin 3)`, and fails `Monotone`. -/
theorem compSortLiteralAlg_not_sorted_fin3 :
    let z : Fin 3 → ℝ := ![2, 1, 0]
    (∀ O : ℝ × ℝ → ℤ, (compSortLiteralAlg 3 z).queries O = 0) ∧
      (compSortLiteralAlg 3 z).run (fun p ↦ comparisonOracle id p.1 p.2) =
        Equiv.refl (Fin 3) ∧
      ¬ Monotone (fun k : Fin 3 ↦
        id (z ((compSortLiteralAlg 3 z).run (fun p ↦ comparisonOracle id p.1 p.2) k))) := by
  intro z
  rcases compSortLiteralAlg_fin3_spec z (fun p ↦ comparisonOracle id p.1 p.2) with ⟨hq, hrun⟩
  refine ⟨hq, hrun, fun hmono ↦ ?_⟩
  have h01 := hmono (show (0 : Fin 3) ≤ 1 by decide)
  rw [hrun] at h01
  norm_num [z] at h01

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` with `f w = ‖w‖ ^ 2`: `compSortLiteralAlg 3 z`
performs `0` queries, returns `Equiv.refl (Fin 3)`, and leaves `(2, 0), (1, 0), (0, 0)`
unsorted. -/
theorem compSortLiteralAlg_euclidean_not_sorted :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ‖w‖ ^ 2
    let z : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 0]]
    (∀ O, (compSortLiteralAlg 3 z).queries O = 0) ∧
      (compSortLiteralAlg 3 z).run (fun p ↦ comparisonOracle f p.1 p.2) =
        Equiv.refl (Fin 3) ∧
      ¬ Monotone (fun k : Fin 3 ↦
        f (z ((compSortLiteralAlg 3 z).run (fun p ↦ comparisonOracle f p.1 p.2) k))) := by
  intro f z
  rcases compSortLiteralAlg_fin3_spec z (fun p ↦ comparisonOracle f p.1 p.2) with ⟨hq, hrun⟩
  refine ⟨hq, hrun, fun hmono ↦ ?_⟩
  have h01 := hmono (show (0 : Fin 3) ≤ 1 by decide)
  rw [hrun] at h01
  have hf0 : f (z 0) = 4 := by
    simp [f, z, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hf1 : f (z 1) = 1 := by
    simp [f, z, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Equiv.refl_apply] at h01
  linarith

/-! ### 3. Comparison-Only Compilation, Query Complexity, and Monotone Invariance -/

/-- Zeroth-order evaluation decision tree querying exact objective values `f (z i)` across
`i : Fin m`. -/
def zooEvalAlg {E : Type*} {m : ℕ} (z : Fin m → E) : OracleAlg E (fun _ ↦ ℝ) (Fin m → ℝ) :=
  OracleAlg.forRange fun i ↦ OracleAlg.singleQuery (z i)

/-- Definitional unfolding of `Papers.arxiv_2210_05824.zooEvalAlg`. -/
theorem zooEvalAlg_def {E : Type*} {m : ℕ} (z : Fin m → E) :
    zooEvalAlg z = OracleAlg.forRange fun i ↦ OracleAlg.singleQuery (z i) := by
  unfold zooEvalAlg
  rfl

/-- Running `zooEvalAlg z` against `f : E → ℝ` returns `f ∘ z`. -/
@[simp, grind =]
theorem zooEvalAlg_run {E : Type*} {m : ℕ} (z : Fin m → E) (f : E → ℝ) :
    (zooEvalAlg z).run f = f ∘ z := by
  rw [zooEvalAlg_def, OracleAlg.run_forRange]; funext i; exact OracleAlg.run_singleQuery (z i) f

/-- `zooEvalAlg z` issues exactly `m` zeroth-order evaluations against every `f : E → ℝ`. -/
@[simp, grind =]
theorem zooEvalAlg_queries {E : Type*} {m : ℕ} (z : Fin m → E) (f : E → ℝ) :
    (zooEvalAlg z).queries f = m := by
  rw [zooEvalAlg_def, OracleAlg.queries_forRange]; simp [OracleAlg.queries_singleQuery]

/-- Smallest index `i : Fin m` attaining `Finset.univ.inf' Finset.univ_nonempty v` for
`v : Fin m → ℝ`. -/
noncomputable def canonicalArgmin {m : ℕ} [NeZero m] (v : Fin m → ℝ) : Fin m := by
  classical
  exact (Finset.univ.filter fun i ↦ v i = Finset.univ.inf' Finset.univ_nonempty v).min'
    (by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi.symm⟩⟩)

/-- Definitional characterization of `Papers.arxiv_2210_05824.canonicalArgmin`. -/
theorem canonicalArgmin_def {m : ℕ} [NeZero m] (v : Fin m → ℝ) :
    v (canonicalArgmin v) = Finset.univ.inf' Finset.univ_nonempty v ∧
      ∀ j : Fin m, v j = Finset.univ.inf' Finset.univ_nonempty v → canonicalArgmin v ≤ j := by
  classical
  have hmem : canonicalArgmin v ∈
      Finset.univ.filter fun i ↦ v i = Finset.univ.inf' Finset.univ_nonempty v := by
    unfold canonicalArgmin
    exact Finset.min'_mem _ _
  refine ⟨(Finset.mem_filter.1 hmem).2, fun j hj ↦ ?_⟩
  unfold canonicalArgmin
  exact Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)

/-- `canonicalArgmin v` attains `Finset.univ.inf' Finset.univ_nonempty v`. -/
theorem apply_canonicalArgmin {m : ℕ} [NeZero m] (v : Fin m → ℝ) :
    v (canonicalArgmin v) = Finset.univ.inf' Finset.univ_nonempty v :=
  (canonicalArgmin_def v).1

/-- For every `i : Fin m`, `v (canonicalArgmin v) ≤ v i`. -/
theorem canonicalArgmin_le {m : ℕ} [NeZero m] (v : Fin m → ℝ) (i : Fin m) :
    v (canonicalArgmin v) ≤ v i := by
  rw [apply_canonicalArgmin v]
  exact Finset.inf'_le v (Finset.mem_univ i)

/-- Whenever `i₀` is the unique minimizer of `v : Fin m → ℝ`, `canonicalArgmin v = i₀`. -/
theorem canonicalArgmin_eq_of_unique {m : ℕ} [NeZero m] (v : Fin m → ℝ) {i₀ : Fin m}
    (huniq : ∀ j : Fin m, j ≠ i₀ → v i₀ < v j) :
    canonicalArgmin v = i₀ := by
  by_contra hne
  have hle := canonicalArgmin_le v i₀
  have hlt := huniq _ hne
  linarith

/-- Strictly monotone rescalings `φ : ℝ → ℝ` preserve `canonicalArgmin`. -/
theorem canonicalArgmin_comp_strictMono {m : ℕ} [NeZero m] (v : Fin m → ℝ) {φ : ℝ → ℝ}
    (hφ : StrictMono φ) :
    canonicalArgmin (φ ∘ v) = canonicalArgmin v := by
  have hmem : ∀ i : Fin m,
      φ (v i) = Finset.univ.inf' Finset.univ_nonempty (φ ∘ v) ↔
        v i = Finset.univ.inf' Finset.univ_nonempty v := by
    intro i
    have hle1 : (∀ j : Fin m, φ (v i) ≤ φ (v j)) ↔ ∀ j : Fin m, v i ≤ v j :=
      forall_congr' fun j ↦ hφ.le_iff_le
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := hle1.mp fun j ↦ by rw [h]; exact Finset.inf'_le (φ ∘ v) (Finset.mem_univ j)
      exact le_antisymm (Finset.le_inf' Finset.univ_nonempty v fun j _ ↦ h1 j)
        (Finset.inf'_le v (Finset.mem_univ i))
    · have h1 := hle1.mpr fun j ↦ by rw [h]; exact Finset.inf'_le v (Finset.mem_univ j)
      exact le_antisymm (Finset.le_inf' Finset.univ_nonempty (φ ∘ v) fun j _ ↦ h1 j)
        (Finset.inf'_le (φ ∘ v) (Finset.mem_univ i))
  exact le_antisymm
    ((canonicalArgmin_def (φ ∘ v)).2 _ ((hmem _).mpr (apply_canonicalArgmin v)))
    ((canonicalArgmin_def v).2 _ ((hmem _).mp (apply_canonicalArgmin (φ ∘ v))))

/-- Single iteration of a comparison-only zeroth-order optimization algorithm with input space `E`
and state `S`: either minimizes over `m ≥ 1` candidates or sorts `m` candidates. -/
inductive ComparisonOnlyIter (E S : Type*) where
  /-- Minimization-based iteration over `m ≥ 1` candidate points (`[NeZero m]`). -/
  | argmin (m : ℕ) [NeZero m] (candidates : Fin m → E) (post : Fin m → S) :
      ComparisonOnlyIter E S
  /-- Sorting-based iteration over `m` candidate points. -/
  | sort (m : ℕ) (candidates : Fin m → E) (post : Equiv.Perm (Fin m) → S) :
      ComparisonOnlyIter E S

namespace ComparisonOnlyIter

/-- Number of zeroth-order objective evaluations made by `iter` in one iteration. -/
@[expose] def zooM {E S : Type*} : ComparisonOnlyIter E S → ℕ
  | @argmin _ _ m _ _ _ => m
  | .sort m _ _ => m

/-- Number of evaluations of `.argmin m z post` equals `m`. -/
@[simp, grind =]
theorem zooM_argmin {E S : Type*} (m : ℕ) [NeZero m] (z : Fin m → E) (post : Fin m → S) :
    (ComparisonOnlyIter.argmin m z post).zooM = m := by
  unfold zooM
  rfl

/-- Number of evaluations of `.sort m z post` equals `m`. -/
@[simp, grind =]
theorem zooM_sort {E S : Type*} (m : ℕ) (z : Fin m → E) (post : Equiv.Perm (Fin m) → S) :
    (ComparisonOnlyIter.sort m z post).zooM = m := by
  unfold zooM
  rfl

/-- Candidate tuple `Fin iter.zooM → E` evaluated by `iter`. -/
def candidates {E S : Type*} : (iter : ComparisonOnlyIter E S) → Fin iter.zooM → E
  | @argmin _ _ _ _ z _ => z
  | .sort _ z _ => z

/-- Candidate tuple of `.argmin m z post` equals `z`. -/
@[simp, grind =]
theorem candidates_argmin {E S : Type*} (m : ℕ) [NeZero m] (z : Fin m → E) (post : Fin m → S) :
    (ComparisonOnlyIter.argmin m z post).candidates = z := by
  unfold candidates
  rfl

/-- Candidate tuple of `.sort m z post` equals `z`. -/
@[simp, grind =]
theorem candidates_sort {E S : Type*} (m : ℕ) (z : Fin m → E) (post : Equiv.Perm (Fin m) → S) :
    (ComparisonOnlyIter.sort m z post).candidates = z := by
  unfold candidates
  rfl

/-- Zeroth-order `OracleAlg` realizing a `ComparisonOnlyIter` via exact evaluations. -/
noncomputable def toZOOAlg {E S : Type*} (iter : ComparisonOnlyIter E S) :
    OracleAlg E (fun _ ↦ ℝ) S :=
  match iter with
  | @argmin _ _ _ _ z post => (zooEvalAlg z).map fun v ↦ post (canonicalArgmin v)
  | .sort _ z post => (zooEvalAlg z).map fun v ↦ post (Tuple.sort v)

/-- Definitional unfolding of `ComparisonOnlyIter.toZOOAlg`. -/
theorem toZOOAlg_def {E S : Type*} (iter : ComparisonOnlyIter E S) :
    iter.toZOOAlg = match iter with
      | @argmin _ _ _ _ z post => (zooEvalAlg z).map fun v ↦ post (canonicalArgmin v)
      | .sort _ z post => (zooEvalAlg z).map fun v ↦ post (Tuple.sort v) := by
  cases iter <;> unfold toZOOAlg <;> rfl

/-- Evaluation of `toZOOAlg` on an `.argmin` iteration. -/
@[simp, grind =]
theorem toZOOAlg_argmin {E S : Type*} (m : ℕ) [NeZero m] (z : Fin m → E) (post : Fin m → S) :
    (ComparisonOnlyIter.argmin m z post).toZOOAlg =
      (zooEvalAlg z).map fun v ↦ post (canonicalArgmin v) := by
  unfold toZOOAlg
  rfl

/-- Evaluation of `toZOOAlg` on a `.sort` iteration. -/
@[simp, grind =]
theorem toZOOAlg_sort {E S : Type*} (m : ℕ) (z : Fin m → E) (post : Equiv.Perm (Fin m) → S) :
    (ComparisonOnlyIter.sort m z post).toZOOAlg =
      (zooEvalAlg z).map fun v ↦ post (Tuple.sort v) := by
  unfold toZOOAlg
  rfl

/-- Compiled comparison-based `OracleAlg` for `iter`, replacing `argmin` with `compMinAlg` and
`sort` with `compSortAlg`. -/
def toCBOAlg {E S : Type*} (iter : ComparisonOnlyIter E S)
    (tieCoin : ℕ → Bool := fun _ ↦ true) : OracleAlg (E × E) (fun _ ↦ ℤ) S :=
  match iter with
  | @argmin _ _ _ _ z post => (compMinAlg z fun k ↦ tieCoin k.val).map post
  | .sort m z post => (compSortAlg m z).map post

/-- Definitional unfolding of `ComparisonOnlyIter.toCBOAlg`. -/
theorem toCBOAlg_def {E S : Type*} (iter : ComparisonOnlyIter E S) (tieCoin : ℕ → Bool) :
    iter.toCBOAlg tieCoin = match iter with
      | @argmin _ _ _ _ z post => (compMinAlg z fun k ↦ tieCoin k.val).map post
      | .sort m z post => (compSortAlg m z).map post := by
  cases iter <;> unfold toCBOAlg <;> rfl

/-- Evaluation of `toCBOAlg` on an `.argmin` iteration. -/
@[simp, grind =]
theorem toCBOAlg_argmin {E S : Type*} (m : ℕ) [NeZero m] (z : Fin m → E) (post : Fin m → S)
    (tieCoin : ℕ → Bool) :
    (ComparisonOnlyIter.argmin m z post).toCBOAlg tieCoin =
      (compMinAlg z fun k ↦ tieCoin k.val).map post := by
  unfold toCBOAlg
  rfl

/-- Evaluation of `toCBOAlg` on a `.sort` iteration. -/
@[simp, grind =]
theorem toCBOAlg_sort {E S : Type*} (m : ℕ) (z : Fin m → E) (post : Equiv.Perm (Fin m) → S)
    (tieCoin : ℕ → Bool) :
    (ComparisonOnlyIter.sort m z post).toCBOAlg tieCoin = (compSortAlg m z).map post := by
  unfold toCBOAlg
  rfl

end ComparisonOnlyIter

/-- Multi-step comparison-based rollout executing `T` iterations via
`ComparisonOnlyIter.toCBOAlg`. -/
def comparisonOnlyRollout {E S : Type*} (T : ℕ) (step : Fin T → S → ComparisonOnlyIter E S)
    (init : S) (tieCoin : Fin T → ℕ → Bool := fun _ _ ↦ true) :
    OracleAlg (E × E) (fun _ ↦ ℤ) S :=
  OracleAlg.foldFin T (fun s t ↦ (step t s).toCBOAlg (tieCoin t)) init

/-- Definitional unfolding of `Papers.arxiv_2210_05824.comparisonOnlyRollout`. -/
theorem comparisonOnlyRollout_def {E S : Type*} (T : ℕ)
    (step : Fin T → S → ComparisonOnlyIter E S) (init : S) (tieCoin : Fin T → ℕ → Bool) :
    comparisonOnlyRollout T step init tieCoin =
      OracleAlg.foldFin T (fun s t ↦ (step t s).toCBOAlg (tieCoin t)) init := by
  unfold comparisonOnlyRollout
  rfl

/-- Multi-step zeroth-order rollout executing `T` iterations via `ComparisonOnlyIter.toZOOAlg`. -/
noncomputable def comparisonOnlyZOORollout {E S : Type*} (T : ℕ)
    (step : Fin T → S → ComparisonOnlyIter E S) (init : S) : OracleAlg E (fun _ ↦ ℝ) S :=
  OracleAlg.foldFin T (fun s t ↦ (step t s).toZOOAlg) init

/-- Definitional unfolding of `Papers.arxiv_2210_05824.comparisonOnlyZOORollout`. -/
theorem comparisonOnlyZOORollout_def {E S : Type*} (T : ℕ)
    (step : Fin T → S → ComparisonOnlyIter E S) (init : S) :
    comparisonOnlyZOORollout T step init =
      OracleAlg.foldFin T (fun s t ↦ (step t s).toZOOAlg) init := by
  unfold comparisonOnlyZOORollout
  rfl

/-- One iteration of `iter.toZOOAlg` makes `iter.zooM` function evaluations. -/
theorem toZOOAlg_queries {E S : Type*} (iter : ComparisonOnlyIter E S) (f : E → ℝ) :
    iter.toZOOAlg.queries f = iter.zooM := by
  cases iter <;> simp [OracleAlg.queries_map, zooEvalAlg_queries]

/-- Compiling `.argmin m z post` into CBO makes exactly `m - 1` oracle queries. -/
theorem toCBOAlg_argmin_queries {E S : Type*} (m : ℕ) [NeZero m] (z : Fin m → E)
    (post : Fin m → S) (tieCoin : ℕ → Bool) (O : E × E → ℤ) :
    ((ComparisonOnlyIter.argmin m z post).toCBOAlg tieCoin).queries O = m - 1 := by
  rw [ComparisonOnlyIter.toCBOAlg_argmin, OracleAlg.queries_map, compMinAlg_queries]

/-- Compiling `.argmin m z post` into CBO makes at most `m - 1` oracle queries. -/
theorem toCBOAlg_argmin_queries_le {E S : Type*} (m : ℕ) [NeZero m] (z : Fin m → E)
    (post : Fin m → S) (tieCoin : ℕ → Bool) (O : E × E → ℤ) :
    ((ComparisonOnlyIter.argmin m z post).toCBOAlg tieCoin).queries O ≤ m - 1 :=
  (toCBOAlg_argmin_queries m z post tieCoin O).le

/-- Compiling `.sort m z post` into CBO makes exactly `m * (m - 1) / 2` oracle queries. -/
theorem toCBOAlg_sort_queries {E S : Type*} (m : ℕ) (z : Fin m → E)
    (post : Equiv.Perm (Fin m) → S) (tieCoin : ℕ → Bool) (O : E × E → ℤ) :
    ((ComparisonOnlyIter.sort m z post).toCBOAlg tieCoin).queries O = m * (m - 1) / 2 := by
  rw [ComparisonOnlyIter.toCBOAlg_sort, OracleAlg.queries_map, compSortAlg_queries]

/-- Compiling `.sort m z post` into CBO makes at most `m ^ 2` oracle queries. -/
theorem toCBOAlg_sort_queries_le {E S : Type*} (m : ℕ) (z : Fin m → E)
    (post : Equiv.Perm (Fin m) → S) (tieCoin : ℕ → Bool) (O : E × E → ℤ) :
    ((ComparisonOnlyIter.sort m z post).toCBOAlg tieCoin).queries O ≤ m ^ 2 := by
  rw [ComparisonOnlyIter.toCBOAlg_sort, OracleAlg.queries_map]
  exact compSortAlg_queries_le_sq m z O

/-- Every `ComparisonOnlyIter` compiled to CBO makes at most `iter.zooM ^ 2` oracle queries. -/
theorem toCBOAlg_queries_le_zooM_sq {E S : Type*} (iter : ComparisonOnlyIter E S)
    (tieCoin : ℕ → Bool) (O : E × E → ℤ) :
    (iter.toCBOAlg tieCoin).queries O ≤ iter.zooM ^ 2 := by
  cases iter with
  | argmin m z post =>
    rw [toCBOAlg_argmin_queries, ComparisonOnlyIter.zooM_argmin]
    exact (Nat.sub_le m 1).trans (by
      rw [sq]; exact Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero (NeZero.ne m)))
  | sort m z post =>
    rw [ComparisonOnlyIter.zooM_sort]
    exact toCBOAlg_sort_queries_le m z post tieCoin O

/-- Sum-over-iterations query bound for a multi-step CBO rollout. -/
theorem comparisonOnlyRollout_queries_le_sum {E S : Type*} (T : ℕ)
    (step : Fin T → S → ComparisonOnlyIter E S) (init : S) (tieCoin : Fin T → ℕ → Bool)
    (O : E × E → ℤ) (B : Fin T → ℕ)
    (hB : ∀ t s, ((step t s).toCBOAlg (tieCoin t)).queries O ≤ B t) :
    (comparisonOnlyRollout T step init tieCoin).queries O ≤ ∑ t : Fin T, B t := by
  rw [comparisonOnlyRollout_def, OracleAlg.queries_foldFin_eq_sum]
  exact Finset.sum_le_sum fun t _ ↦ hB t _

/-- Multi-step query bound: if each step uses at most `m` ZOO evaluations, the `T`-step CBO
rollout makes at most `T * m ^ 2` oracle queries. -/
theorem comparisonOnlyRollout_queries_le {E S : Type*} (T m : ℕ)
    (step : Fin T → S → ComparisonOnlyIter E S) (init : S) (tieCoin : Fin T → ℕ → Bool)
    (O : E × E → ℤ) (hm : ∀ t s, (step t s).zooM ≤ m) :
    (comparisonOnlyRollout T step init tieCoin).queries O ≤ T * m ^ 2 := by
  refine (comparisonOnlyRollout_queries_le_sum T step init tieCoin O (fun _ ↦ m ^ 2)
    fun t s ↦ (toCBOAlg_queries_le_zooM_sq _ _ _).trans (Nat.pow_le_pow_left (hm t s) 2)).trans ?_
  simp [Finset.sum_const, smul_eq_mul]

/-- Multi-step query bound for `argmin`-only algorithms: if every step is an `argmin` over `m`
candidates, the `T`-step CBO rollout makes at most `T * (m - 1)` oracle queries. -/
theorem comparisonOnlyRollout_argmin_queries_le {E S : Type*} (T m : ℕ) [NeZero m]
    (step : Fin T → S → ComparisonOnlyIter E S) (init : S) (tieCoin : Fin T → ℕ → Bool)
    (O : E × E → ℤ) (harg : ∀ t s, ∃ z post, step t s = .argmin m z post) :
    (comparisonOnlyRollout T step init tieCoin).queries O ≤ T * (m - 1) := by
  refine (comparisonOnlyRollout_queries_le_sum T step init tieCoin O (fun _ ↦ m - 1)
    fun t s ↦ ?_).trans (by simp [Finset.sum_const, smul_eq_mul])
  obtain ⟨z, post, hs⟩ := harg t s
  rw [hs]; exact toCBOAlg_argmin_queries_le m z post (tieCoin t) O

/-- When `f ∘ iter.candidates` is injective, `iter.toCBOAlg tieCoin` under `comparisonOracle f`
produces the exact same state in `S` as `iter.toZOOAlg.run f`. -/
theorem comparisonOnlyIter_cbo_run_eq_of_injective {E S : Type*}
    (iter : ComparisonOnlyIter E S) (f : E → ℝ) (tieCoin : ℕ → Bool)
    (hinj : Function.Injective (f ∘ iter.candidates)) :
    (iter.toCBOAlg tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2) = iter.toZOOAlg.run f := by
  cases iter with
  | argmin m z post =>
    simp only [ComparisonOnlyIter.candidates_argmin] at hinj
    simp only [ComparisonOnlyIter.toCBOAlg_argmin, ComparisonOnlyIter.toZOOAlg_argmin,
      OracleAlg.run_map, zooEvalAlg_run]
    refine congrArg post (compMinAlg_run_unique_eq z _ f (i₀ := canonicalArgmin (f ∘ z))
      fun j hj ↦ lt_of_le_of_ne (canonicalArgmin_le (f ∘ z) j) fun h ↦ hj (hinj h).symm)
  | sort m z post =>
    simp only [ComparisonOnlyIter.candidates_sort] at hinj
    simp only [ComparisonOnlyIter.toCBOAlg_sort, ComparisonOnlyIter.toZOOAlg_sort,
      OracleAlg.run_map, zooEvalAlg_run]
    exact congrArg post (compSortAlg_run_eq_tupleSort z f hinj)

/-- Multi-step equivalence: when `f ∘ (step t s).candidates` is injective at every iteration,
`comparisonOnlyRollout` produces the exact same final state as `comparisonOnlyZOORollout`. -/
theorem comparisonOnlyRollout_run_eq_zoo_of_injective {E S : Type*} (T : ℕ)
    (step : Fin T → S → ComparisonOnlyIter E S) (init : S) (tieCoin : Fin T → ℕ → Bool)
    (f : E → ℝ) (hinj : ∀ t s, Function.Injective (f ∘ (step t s).candidates)) :
    (comparisonOnlyRollout T step init tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2) =
      (comparisonOnlyZOORollout T step init).run f := by
  rw [comparisonOnlyRollout_def, comparisonOnlyZOORollout_def,
    OracleAlg.run_foldFin, OracleAlg.run_foldFin]
  induction T generalizing init with
  | zero => rfl
  | succ T ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ,
      comparisonOnlyIter_cbo_run_eq_of_injective _ f _ (hinj 0 init)]
    exact ih (fun t s ↦ step t.succ s) _ (fun t ↦ tieCoin t.succ) (fun t s ↦ hinj t.succ s)

/-- Monotone value-transformation invariance of CBO compilation: for every `StrictMono φ`,
running `iter.toCBOAlg tieCoin` under `comparisonOracle (φ ∘ f)` equals running under
`comparisonOracle f`. -/
theorem toCBOAlg_run_comp_strictMono {E S : Type*} (iter : ComparisonOnlyIter E S)
    (tieCoin : ℕ → Bool) (f : E → ℝ) {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    (iter.toCBOAlg tieCoin).run (fun p ↦ comparisonOracle (φ ∘ f) p.1 p.2) =
      (iter.toCBOAlg tieCoin).run (fun p ↦ comparisonOracle f p.1 p.2) := by
  rw [comparisonOracle_comp_strictMono f hφ]

/-- Monotone value-transformation invariance also holds directly for `iter.toZOOAlg`. -/
theorem toZOOAlg_run_comp_strictMono {E S : Type*} (iter : ComparisonOnlyIter E S)
    (f : E → ℝ) {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    iter.toZOOAlg.run (φ ∘ f) = iter.toZOOAlg.run f := by
  cases iter with
  | argmin m z post =>
    simp only [ComparisonOnlyIter.toZOOAlg_argmin, OracleAlg.run_map, zooEvalAlg_run]
    exact congrArg post (canonicalArgmin_comp_strictMono (f ∘ z) hφ)
  | sort m z post =>
    simp only [ComparisonOnlyIter.toZOOAlg_sort, OracleAlg.run_map, zooEvalAlg_run]
    have hsort : Tuple.sort (φ ∘ (f ∘ z)) = Tuple.sort (f ∘ z) := by
      symm; rw [Tuple.eq_sort_iff]
      exact ⟨hφ.monotone.comp (Tuple.monotone_sort (f ∘ z)),
        fun i j hij heq ↦ Tuple.isStable_sort (f ∘ z) hij (hφ.injective heq)⟩
    exact congrArg post hsort

/-- One iteration of the Random Stochastic Gradient-Free (`RSGF`) update rule:
`x - (α * ((f (x + δ • u) - f x) / δ)) • u`. -/
noncomputable def rsgfStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (x u : E) (δ α : ℝ) : E :=
  x - (α * ((f (x + δ • u) - f x) / δ)) • u

/-- Definitional unfolding of `Papers.arxiv_2210_05824.rsgfStep`. -/
theorem rsgfStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (x u : E) (δ α : ℝ) :
    rsgfStep f x u δ α = x - (α * ((f (x + δ • u) - f x) / δ)) • u := by
  unfold rsgfStep
  rfl

/-- Non-invariance witness for `RSGF`: on `EuclideanSpace ℝ (Fin 2)` with `f z = ‖z‖ ^ 2`, the
strictly monotone rescaling `φ t = 2 * t` changes `rsgfStep`, showing `RSGF` fails monotone
value-transformation invariance. -/
theorem rsgfStep_not_monotone_invariant :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2
    let φ : ℝ → ℝ := fun t ↦ 2 * t
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    StrictMono φ ∧ rsgfStep (φ ∘ f) x u 1 (1 / 4) ≠ rsgfStep f x u 1 (1 / 4) := by
  intro f φ x u
  refine ⟨fun a b hab ↦ by linarith, fun h ↦ ?_⟩
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have hx : f x = 1 := by simp [f, x, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hxu : f (x + (1 : ℝ) • u) = 4 := by
    have hsum : x + (1 : ℝ) • u = WithLp.toLp 2 ![2, 0] := by
      ext i; fin_cases i
      · simp [x, u]; norm_num
      · simp [x, u]
    rw [hsum]; simp [f, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  rw [rsgfStep_def, rsgfStep_def] at h0
  simp only [Function.comp_apply, hx, hxu, φ] at h0
  have hx0 : (WithLp.ofLp x) 0 = 1 := rfl
  have hu0 : (WithLp.ofLp u) 0 = 1 := rfl
  norm_num [WithLp.ofLp_sub, WithLp.ofLp_smul, hx0, hu0] at h0

/-- Sorting `n + 1` simplex vertices via `compSortAlg (n + 1) z` uses `(n + 1) * n / 2`
comparison oracle queries (at most `(n + 1) ^ 2`). -/
theorem nelderMead_compSort_queries {E : Type*} (n : ℕ) (z : Fin (n + 1) → E)
    (O : E × E → ℤ) :
    (compSortAlg (n + 1) z).queries O = (n + 1) * n / 2 ∧
      (compSortAlg (n + 1) z).queries O ≤ (n + 1) ^ 2 :=
  ⟨by simpa using compSortAlg_queries (n + 1) z O, compSortAlg_queries_le_sq (n + 1) z O⟩

/-- Asymptotic $\mathcal{O}(n^2)$ query bound for sorting $n + 1$ Nelder–Mead simplex vertices
via `compSortAlg` (Remark 2.3). -/
theorem nelderMead_compSort_queries_isBigO {E : Type*} (z : ∀ _n : ℕ, Fin (_n + 1) → E)
    (O : ∀ _n : ℕ, E × E → ℤ) :
    (fun n : ℕ ↦ (((compSortAlg (n + 1) (z n)).queries (O n) : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 4 (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hq : ((compSortAlg (n + 1) (z n)).queries (O n) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    exact_mod_cast (nelderMead_compSort_queries n (z n) (O n)).2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

end Papers.arxiv_2210_05824
