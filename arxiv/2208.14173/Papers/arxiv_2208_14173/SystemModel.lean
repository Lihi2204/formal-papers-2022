module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marilena Jianu, Leonard Daus, Vlad-Florin
   Dragoi, Valeriu Beiu, "Consecutive k-out-of-n:F Systems Have Unbounded Roots",
   arXiv:2208.14173 (v1), https://arxiv.org/abs/2208.14173. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.PivotalRusso
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Linear Consecutive-$k$-out-of-$n$:$F$ System Model and Reliability Polynomials

This module formalizes the probabilistic graph model and foundational polynomial recurrences from
Sections 1 and 2 of Marilena Jianu, Leonard Dăuș, Vlad-Florin Drăgoi, and Valeriu Beiu,
*Consecutive $k$-out-of-$n$:$F$ Systems Have Unbounded Roots* (`arXiv:2208.14173v1`).

## Main declarations

* `Papers.«arxiv-2208.14173».consecutiveSystemGraph`: the undirected graph $G = (V, E)$ on
  $V = \{S = 0, 1, \dots, n, n + 1 = T\} \simeq \mathrm{Fin}(n + 2)$ with edge set
  $E = \{\{i, j\} \mid 0 \le i < j \le n + 1,\; j - i \le k\}$.
* `Papers.«arxiv-2208.14173».SystemConfig`, `HasConsecutiveFailures`, `IsWorkingConfig`,
  `isWorkingConfig_iff_reachable`, `isUpperSet_workingConfigs`: component configurations
  $\sigma : \mathrm{Fin}\,n \to \mathrm{Bool}$, consecutive-$k$-out-of-$n$:$F$ failure/working
  predicates, monotonicity, and equivalence with two-terminal $S$–$T$ reachability in the
  active-node induced subgraph.
* `Papers.«arxiv-2208.14173».relPoly`, `relPoly_ne_zero`, `relPoly_eq_sum_workingConfigs`,
  `relPoly_eval_eq_bernoulliHomMeasure_real`,
  `relPoly_eval_eq_bernoulliHomMeasure_real_reachable`: the reliability polynomial
  $R_n(p) = \mathrm{Rel}(k, n; p)$, its combinatorial sum expansion, and identification with the
  i.i.d. Bernoulli($p$) two-terminal node reliability probability.
* `Papers.«arxiv-2208.14173».auxPoly`, `relPoly_eval_eq_pow_mul_auxPoly_eval`,
  `auxPoly_eq_shifted_sum`: the transformed polynomial $P_n(z)$ satisfying
  $R_n(p) = p^n P_n((1 - p)/p)$, its shifted recurrence, and periodicity at $z = -1$ mod $k + 1$.
* `Papers.«arxiv-2208.14173».charPolyAux`, `charPolyAux_def`, `charRootNegOne`: the
  characteristic polynomial $\lambda^k - \sum_{j=1}^k z^{j-1} \lambda^{k-j}$ and its $k$
  unit-circle roots at $z = -1$.

## Source correspondence

* Section 1 & Fig. 1: `consecutiveSystemGraph`, `sourceVertex`, `targetVertex`,
  `HasConsecutiveFailures`, `IsWorkingConfig`, `activeVertex`, `isWorkingConfig_iff_reachable`,
  `isUpperSet_workingConfigs`, `relPoly_eval_eq_multilinearExt`,
  `relPoly_eval_eq_bernoulliHomMeasure_real`, `relPoly_eval_eq_bernoulliHomMeasure_real_reachable`,
  `consecutiveSystemGraph_fig1_adj_0_3`, `consecutiveSystemGraph_fig1_not_adj_0_4`,
  `consecutiveSystemGraph_fig1_reachable`.
* Section 2, equations `(1)`–`(5)` (`\label{EQ01}`–`\label{EQ02a}`): `relPoly`, `relPoly_of_lt`,
  `relPoly_of_le`, `relPoly_of_le_Icc`, `relPoly_ne_zero`, `relPoly_eq_sum_workingConfigs`,
  `auxPoly`, `auxPoly_of_lt`, `auxPoly_of_le`, `auxPoly_of_le_Icc`,
  `relPoly_eval_eq_pow_mul_auxPoly_eval`, `isRoot_auxPoly_of_isRoot_relPoly`,
  `isRoot_relPoly_of_isRoot_auxPoly`.
* Section 2, equations `(9)`–`(11)` (`\label{EQ07}`, `\label{EQ08}`, `\label{EQ05a}`):
  `charPolyAux`, `charPolyAux_def`, `X_sub_C_mul_charPolyAux`,
  `X_add_one_mul_charPolyAux_neg_one`, `isRoot_charPolyAux_neg_one_iff`, `charRootNegOne`,
  `isRoot_charPolyAux_neg_one_charRootNegOne`, `norm_charRootNegOne`,
  `charRootNegOne_injective`, `charPolyAux_neg_one_eq_prod`, `auxPoly_eq_shifted_sum`,
  `auxPoly_eval_neg_one_of_ge`, `auxPoly_mul_add_one_eval_neg_one`,
  `not_isRoot_neg_one_auxPoly_mul_add_one`, `auxPoly_mul_add_one_sub_one_eval_neg_one`,
  `isRoot_neg_one_auxPoly_mul_add_one_add`.
-/

public section

namespace Papers.arxiv_2208_14173

open Polynomial

/-! ## 1. Consecutive-$k$-out-of-$n$:$F$ System Graph and Configurations -/

/-- The undirected graph $G = (V, E)$ representing a linear consecutive-$k$-out-of-$n$:$F$ system
on $n + 2$ vertices $V = \{S = 0, 1, \dots, n, n + 1 = T\} \simeq \mathrm{Fin}(n + 2)$, where
distinct vertices $i$ and $j$ are adjacent if and only if $|i - j| \le k$. -/
@[expose] def consecutiveSystemGraph (k n : ℕ) : SimpleGraph (Fin (n + 2)) where
  Adj i j := i ≠ j ∧ (i : ℕ) ≤ (j : ℕ) + k ∧ (j : ℕ) ≤ (i : ℕ) + k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `consecutiveSystemGraph k n`. -/
instance instDecidableRelConsecutiveSystemGraphAdj (k n : ℕ) :
    DecidableRel (consecutiveSystemGraph k n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Simp characterization of adjacency in `consecutiveSystemGraph k n`. -/
@[simp] theorem consecutiveSystemGraph_adj {k n : ℕ} {i j : Fin (n + 2)} :
    (consecutiveSystemGraph k n).Adj i j ↔
      i ≠ j ∧ (i : ℕ) ≤ (j : ℕ) + k ∧ (j : ℕ) ≤ (i : ℕ) + k := Iff.rfl

/-- For ordered vertices $i < j$, adjacency in `consecutiveSystemGraph k n` holds if and only if
$j - i \le k$, matching $E = \{i j \mid 0 \le i < j \le n + 1,\; j - i \le k\}$. -/
theorem consecutiveSystemGraph_adj_of_lt {k n : ℕ} {i j : Fin (n + 2)} (hij : i < j) :
    (consecutiveSystemGraph k n).Adj i j ↔ (j : ℕ) - (i : ℕ) ≤ k := by
  rw [consecutiveSystemGraph_adj]; have hlt : (i : ℕ) < (j : ℕ) := hij
  exact ⟨fun _ ↦ by omega, fun _ ↦ ⟨ne_of_lt hij, by omega, by omega⟩⟩

/-- The source terminal vertex $S = 0 \in \mathrm{Fin}(n + 2)$. -/
@[expose] def sourceVertex (n : ℕ) : Fin (n + 2) := 0

/-- The target terminal vertex $T = n + 1 \in \mathrm{Fin}(n + 2)$. -/
@[expose] def targetVertex (n : ℕ) : Fin (n + 2) := Fin.last (n + 1)

/-- The underlying natural-number index of `sourceVertex n` is $0$. -/
@[simp] theorem coe_sourceVertex (n : ℕ) : ((sourceVertex n : Fin (n + 2)) : ℕ) = 0 := rfl

/-- The underlying natural-number index of `targetVertex n` is $n + 1$. -/
@[simp] theorem coe_targetVertex (n : ℕ) : ((targetVertex n : Fin (n + 2)) : ℕ) = n + 1 := rfl

/-- The source and target terminals are distinct for every $n$. -/
theorem sourceVertex_ne_targetVertex (n : ℕ) : sourceVertex n ≠ targetVertex n := by
  intro h; have hval := congrArg Fin.val h; simp at hval

/-- In the linear consecutive-$3$-out-of-$10$:$F$ system ($k = 3, n = 10$), the source terminal
$S = 0$ is adjacent to node $3$. -/
theorem consecutiveSystemGraph_fig1_adj_0_3 :
    (consecutiveSystemGraph 3 10).Adj (0 : Fin 12) (3 : Fin 12) := by decide

/-- In the linear consecutive-$3$-out-of-$10$:$F$ system ($k = 3, n = 10$), the source terminal
$S = 0$ is not adjacent to node $4$. -/
theorem consecutiveSystemGraph_fig1_not_adj_0_4 :
    ¬ (consecutiveSystemGraph 3 10).Adj (0 : Fin 12) (4 : Fin 12) := by decide

/-- In the linear consecutive-$3$-out-of-$10$:$F$ system ($k = 3, n = 10$), the target terminal
$T = 11$ is reachable from the source terminal $S = 0$. -/
theorem consecutiveSystemGraph_fig1_reachable :
    (consecutiveSystemGraph 3 10).Reachable (sourceVertex 10) (targetVertex 10) := by
  have h03 : (consecutiveSystemGraph 3 10).Adj (0 : Fin 12) (3 : Fin 12) := by decide
  have h36 : (consecutiveSystemGraph 3 10).Adj (3 : Fin 12) (6 : Fin 12) := by decide
  have h69 : (consecutiveSystemGraph 3 10).Adj (6 : Fin 12) (9 : Fin 12) := by decide
  have h911 : (consecutiveSystemGraph 3 10).Adj (9 : Fin 12) (targetVertex 10) := by decide
  exact h03.reachable.trans (h36.reachable.trans (h69.reachable.trans h911.reachable))

/-- A component configuration of an $n$-component system, assigning to each internal component
$i \in \mathrm{Fin}\,n$ (node $i + 1 \in \{1, \dots, n\}$) its operational state. -/
abbrev SystemConfig (n : ℕ) : Type := Fin n → Bool

/-- A component configuration $\sigma$ of an $n$-component system has $k$ consecutive failures if
there is a starting index $i$ with $i + k \le n$ such that $\sigma(j) = \mathrm{false}$ for all
$i \le j < i + k$. -/
@[expose] def HasConsecutiveFailures (k n : ℕ) (σ : SystemConfig n) : Prop :=
  ∃ i : ℕ, i + k ≤ n ∧ ∀ j : Fin n, i ≤ (j : ℕ) → (j : ℕ) < i + k → σ j = false

/-- Equivalent bounded-quantifier characterization of `HasConsecutiveFailures`. -/
theorem hasConsecutiveFailures_iff_lt (k n : ℕ) (σ : SystemConfig n) :
    HasConsecutiveFailures k n σ ↔
      ∃ i < n + 1, i + k ≤ n ∧ ∀ j : Fin n, i ≤ (j : ℕ) → (j : ℕ) < i + k → σ j = false :=
  ⟨fun ⟨i, hik, hj⟩ ↦ ⟨i, by omega, hik, hj⟩, fun ⟨i, _, hik, hj⟩ ↦ ⟨i, hik, hj⟩⟩

/-- Decidability of `HasConsecutiveFailures k n σ`. -/
instance instDecidablePredHasConsecutiveFailures (k n : ℕ) :
    DecidablePred (HasConsecutiveFailures k n) :=
  fun σ ↦ decidable_of_iff _ (hasConsecutiveFailures_iff_lt k n σ).symm

/-- A configuration $\sigma$ of a linear consecutive-$k$-out-of-$n$:$F$ system is operational
(working) if and only if it does not contain $k$ consecutive failed components. -/
@[expose] def IsWorkingConfig (k n : ℕ) (σ : SystemConfig n) : Prop :=
  ¬ HasConsecutiveFailures k n σ

/-- Unfolding lemma for `IsWorkingConfig`. -/
theorem isWorkingConfig_iff (k n : ℕ) (σ : SystemConfig n) :
    IsWorkingConfig k n σ ↔ ¬ HasConsecutiveFailures k n σ := Iff.rfl

/-- Decidability of `IsWorkingConfig k n σ`. -/
instance instDecidablePredIsWorkingConfig (k n : ℕ) :
    DecidablePred (IsWorkingConfig k n) :=
  fun σ ↦ inferInstanceAs (Decidable (¬ HasConsecutiveFailures k n σ))

/-- When $n < k$, every configuration $\sigma : \mathrm{Fin}\,n \to \mathrm{Bool}$ is working
because fewer than $k$ components cannot contain $k$ consecutive failures. -/
theorem isWorkingConfig_of_lt {k n : ℕ} (h : n < k) (σ : SystemConfig n) :
    IsWorkingConfig k n σ := by rintro ⟨i, hik, _⟩; omega

/-- Vertex activity predicate on $V = \mathrm{Fin}(n + 2)$: the terminals $S = 0$ and $T = n + 1$
are always operational (`true`), while internal node $v \in \{1, \dots, n\}$ has state
$\sigma(v - 1)$. -/
@[expose] def activeVertex (n : ℕ) (σ : SystemConfig n) (v : Fin (n + 2)) : Bool :=
  if (v : ℕ) = 0 then true else if h : (v : ℕ) - 1 < n then σ ⟨(v : ℕ) - 1, h⟩ else true

/-- The source terminal $S = 0$ is always active under any configuration $\sigma$. -/
@[simp] theorem activeVertex_sourceVertex (n : ℕ) (σ : SystemConfig n) :
    activeVertex n σ (sourceVertex n) = true := rfl

/-- The target terminal $T = n + 1$ is always active under any configuration $\sigma$. -/
@[simp] theorem activeVertex_targetVertex (n : ℕ) (σ : SystemConfig n) :
    activeVertex n σ (targetVertex n) = true := by simp [activeVertex, targetVertex]

/-- Internal vertex $i + 1 \in \mathrm{Fin}(n + 2)$ has activity state $\sigma(i)$. -/
@[simp] theorem activeVertex_internal (n : ℕ) (σ : SystemConfig n) (i : Fin n) :
    activeVertex n σ ⟨(i : ℕ) + 1, by omega⟩ = σ i := by simp [activeVertex]

/-- The active vertex at $S = 0$ bundled in the subtype `{v | activeVertex n σ v = true}`. -/
def activeSourceVertex (n : ℕ) (σ : SystemConfig n) :
    {v : Fin (n + 2) | activeVertex n σ v = true} := ⟨sourceVertex n, activeVertex_sourceVertex n σ⟩

/-- Definitional unfolding of `activeSourceVertex`. -/
theorem activeSourceVertex_def (n : ℕ) (σ : SystemConfig n) :
    activeSourceVertex n σ = ⟨sourceVertex n, activeVertex_sourceVertex n σ⟩ := by
  unfold activeSourceVertex; rfl

/-- The active vertex at $T = n + 1$ bundled in the subtype `{v | activeVertex n σ v = true}`. -/
def activeTargetVertex (n : ℕ) (σ : SystemConfig n) :
    {v : Fin (n + 2) | activeVertex n σ v = true} := ⟨targetVertex n, activeVertex_targetVertex n σ⟩

/-- Definitional unfolding of `activeTargetVertex`. -/
theorem activeTargetVertex_def (n : ℕ) (σ : SystemConfig n) :
    activeTargetVertex n σ = ⟨targetVertex n, activeVertex_targetVertex n σ⟩ := by
  unfold activeTargetVertex; rfl

/-- Two-terminal node reachability characterization of a linear consecutive-$k$-out-of-$n$:$F$
system: for $k \ge 1$, a component configuration $\sigma$ is working (has no $k$ consecutive
failures) if and only if the target terminal $T = n + 1$ is reachable from the source terminal
$S = 0$ in the subgraph of `consecutiveSystemGraph k n` induced by the active vertices. -/
theorem isWorkingConfig_iff_reachable {k n : ℕ} (hk : 1 ≤ k) (σ : SystemConfig n) :
    IsWorkingConfig k n σ ↔
      ((consecutiveSystemGraph k n).induce
        {v : Fin (n + 2) | activeVertex n σ v = true}).Reachable
        (activeSourceVertex n σ) (activeTargetVertex n σ) := by
  let G' := (consecutiveSystemGraph k n).induce {v : Fin (n + 2) | activeVertex n σ v = true}
  constructor
  · intro hwork
    suffices hreach : ∀ m : ℕ, ∀ v : {v : Fin (n + 2) | activeVertex n σ v = true},
        (v.1 : ℕ) = m → G'.Reachable (activeSourceVertex n σ) v from
      hreach (n + 1) (activeTargetVertex n σ) rfl
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro v hvm; by_cases hm0 : m = 0
      · have hv : v = activeSourceVertex n σ := by
          ext; simp [activeSourceVertex, sourceVertex, hvm, hm0]
        rw [hv]
      · by_cases hmk : m ≤ k
        · have hadj : G'.Adj (activeSourceVertex n σ) v := by
            change (consecutiveSystemGraph k n).Adj (sourceVertex n) v.1
            rw [consecutiveSystemGraph_adj]
            refine ⟨fun h ↦ ?_, by simp [sourceVertex], by simp [sourceVertex]; omega⟩
            have hval := congrArg Fin.val h; simp [sourceVertex] at hval; omega
          exact hadj.reachable
        · have hmn : m ≤ n + 1 := by have := v.1.2; omega
          let i : ℕ := m - k - 1
          have hex : ∃ j : Fin n, i ≤ (j : ℕ) ∧ (j : ℕ) < i + k ∧ σ j = true := by
            by_contra! hno; refine hwork ⟨i, by omega, fun j hij1 hij2 ↦ ?_⟩
            cases hσj : σ j
            · rfl
            · exact False.elim (hno j hij1 hij2 hσj)
          rcases hex with ⟨j, hij1, hij2, hσj⟩
          let u : Fin (n + 2) := ⟨(j : ℕ) + 1, by omega⟩
          let u' : {v : Fin (n + 2) | activeVertex n σ v = true} := ⟨u, by simpa [u] using hσj⟩
          have hul : (u'.1 : ℕ) < m := by
            have hu_val : (u'.1 : ℕ) = (j : ℕ) + 1 := rfl; omega
          have hadj_uv : G'.Adj u' v := by
            change (consecutiveSystemGraph k n).Adj u v.1; rw [consecutiveSystemGraph_adj]
            refine ⟨fun h ↦ ?_, ?_, ?_⟩
            · have hval := congrArg Fin.val h; change (j : ℕ) + 1 = (v.1 : ℕ) at hval; omega
            · change (j : ℕ) + 1 ≤ (v.1 : ℕ) + k; omega
            · change (v.1 : ℕ) ≤ (j : ℕ) + 1 + k; omega
          exact (ih (u'.1 : ℕ) hul u' rfl).trans hadj_uv.reachable
  · rintro ⟨p⟩ ⟨i, hik, hfail⟩
    have hstep : ∀ {u v : {v : Fin (n + 2) | activeVertex n σ v = true}},
        G'.Walk u v → (u.1 : ℕ) ≤ i → (v.1 : ℕ) ≤ i := by
      intro u v w; induction w with
      | nil => exact id
      | @cons u x v hadj _ ih =>
        intro hui; apply ih
        change (consecutiveSystemGraph k n).Adj u.1 x.1 at hadj
        rcases hadj with ⟨_, _, hle⟩; by_contra! hxi
        have hx_lt_n : (x.1 : ℕ) - 1 < n := by omega
        have hx_act : activeVertex n σ x.1 = σ ⟨(x.1 : ℕ) - 1, hx_lt_n⟩ := by
          have hx0 : (x.1 : ℕ) ≠ 0 := by omega
          simp [activeVertex, hx0, hx_lt_n]
        have hfalse : σ ⟨(x.1 : ℕ) - 1, hx_lt_n⟩ = false := by
          refine hfail ⟨(x.1 : ℕ) - 1, hx_lt_n⟩ ?_ ?_
          · change i ≤ (x.1 : ℕ) - 1; omega
          · change (x.1 : ℕ) - 1 < i + k; omega
        have htrue : activeVertex n σ x.1 = true := x.2
        rw [hx_act, hfalse] at htrue; exact Bool.false_ne_true htrue
    have htarget : ((activeTargetVertex n σ).1 : ℕ) ≤ i := hstep p (Nat.zero_le i)
    change n + 1 ≤ i at htarget; omega

/-! ## 2. Reliability Polynomial `relPoly` and Recurrence Relations `(1)`–`(2)` -/

/-- The reliability polynomial $R_n(p) = \mathrm{Rel}(k, n; p) \in R[X]$ of a linear
consecutive-$k$-out-of-$n$:$F$ system over a commutative ring $R$, defined by $R_n(p) = 1$ for
$n < k$ and $R_n(p) = \sum_{j=0}^{k-1} p (1 - p)^j R_{n - 1 - j}(p)$ for $n \ge k$ (with
$p = X$). -/
noncomputable def relPoly (R : Type*) [CommRing R] (k : ℕ) (n : ℕ) : R[X] :=
  if n < k ∨ k = 0 then 1
  else ∑ j ∈ (Finset.range k).attach,
    Polynomial.X * (1 - Polynomial.X) ^ j.1 * relPoly R k (n - 1 - j.1)
termination_by n
decreasing_by omega

/-- Initial conditions for the reliability polynomial: $R_n(p) = 1$ for $0 \le n < k$. -/
@[simp] theorem relPoly_of_lt (R : Type*) [CommRing R] {k n : ℕ} (h : n < k) :
    relPoly R k n = 1 := by rw [relPoly]; simp [h]

/-- At $n = 0$, the reliability polynomial is $R_0(p) = 1$. -/
@[simp] theorem relPoly_zero (R : Type*) [CommRing R] (k : ℕ) : relPoly R k 0 = 1 := by
  rw [relPoly]; by_cases hk : k = 0 <;> simp [hk, Nat.pos_of_ne_zero]

/-- Order-$k$ recurrence relation for the reliability polynomial (`0`-indexed form): for $k \ge 1$
and $n \ge k$, $R_n(p) = \sum_{j=0}^{k-1} p (1 - p)^j R_{n - 1 - j}(p)$. -/
theorem relPoly_of_le (R : Type*) [CommRing R] {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    relPoly R k n =
      ∑ j ∈ Finset.range k,
        Polynomial.X * (1 - Polynomial.X) ^ j * relPoly R k (n - 1 - j) := by
  conv_lhs => rw [relPoly]
  have hcond : ¬ (n < k ∨ k = 0) := by omega
  simp only [hcond, ↓reduceIte]
  exact Finset.sum_attach (Finset.range k)
    (fun j ↦ Polynomial.X * (1 - Polynomial.X) ^ j * relPoly R k (n - 1 - j))

/-- Order-$k$ recurrence relation for the reliability polynomial (`1`-indexed form): for $k \ge 1$
and $n \ge k$, $R_n(p) = \sum_{j=1}^k p (1 - p)^{j-1} R_{n - j}(p)$. -/
theorem relPoly_of_le_Icc (R : Type*) [CommRing R] {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    relPoly R k n =
      ∑ j ∈ Finset.Icc 1 k,
        Polynomial.X * (1 - Polynomial.X) ^ (j - 1) * relPoly R k (n - j) := by
  rw [relPoly_of_le R hk hn]; refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro i _ j _ hij; dsimp at hij; omega
  · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image, Finset.mem_range] at hj ⊢
    exact ⟨j - 1, by omega, by omega⟩
  · intro j _; have hsub : n - 1 - j = n - (j + 1) := by omega
    rw [Nat.add_sub_cancel, hsub]

/-- Ring homomorphisms commute with `relPoly`. -/
theorem map_relPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k n : ℕ) :
    (relPoly R k n).map f = relPoly S k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k ∨ k = 0
    · rw [relPoly, relPoly]; simp [hnk]
    · rw [relPoly_of_le R (by omega) (by omega), relPoly_of_le S (by omega) (by omega),
        Polynomial.map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; simp [ih (n - 1 - j) (by omega)]

/-- For $1 \le k \le n$, evaluating $R_n(p)$ at $p = 0$ yields $0$. -/
@[simp] theorem eval_zero_relPoly_of_le (R : Type*) [CommRing R] {k n : ℕ} (hk : 1 ≤ k)
    (hn : k ≤ n) : (relPoly R k n).eval 0 = 0 := by
  rw [relPoly_of_le R hk hn, Polynomial.eval_finsetSum]; simp

/-- For $1 \le k \le n$, $p = 0$ is a root of $R_n(p)$. -/
theorem isRoot_zero_relPoly_of_le (R : Type*) [CommRing R] {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    (relPoly R k n).IsRoot 0 := eval_zero_relPoly_of_le R hk hn

/-- For $k \ge 1$ and all $n$, evaluating $R_n(p)$ at $p = 1$ yields $1$. -/
@[simp] theorem eval_one_relPoly (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (relPoly R k n).eval 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k
    · simp [relPoly_of_lt R hnk]
    · rw [relPoly_of_le R hk (by omega), Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
      · simp [ih (n - 1) (by omega)]
      · intro j _ hj0; simp [zero_pow hj0]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr hk))

/-- Over any nontrivial commutative ring $R$, $R_n(p) \ne 0$ for all $k \ge 1$ and $n \ge 0$. -/
theorem relPoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    relPoly R k n ≠ 0 := by
  intro h; have h1 : (relPoly R k n).eval 1 = 0 := by simp [h]
  rw [eval_one_relPoly R hk n] at h1; exact one_ne_zero h1

/-- Failure predicate with $r$ prepended consecutive failures before index $0$. -/
private def HasFailuresWithPrefix (k r n : ℕ) (σ : SystemConfig n) : Prop :=
  (k ≤ r + n ∧ ∀ j : Fin n, (j : ℕ) < k - r → σ j = false) ∨ HasConsecutiveFailures k n σ
private instance instDecidablePredHasFailuresWithPrefix (k r n : ℕ) :
    DecidablePred (HasFailuresWithPrefix k r n) := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))
private theorem hasFailuresWithPrefix_zero {k n : ℕ} (σ : SystemConfig n) :
    HasFailuresWithPrefix k 0 n σ ↔ HasConsecutiveFailures k n σ := by
  simp only [HasFailuresWithPrefix, zero_add, Nat.sub_zero, or_iff_right_iff_imp]
  exact fun ⟨hkn, hj⟩ ↦ ⟨0, by simpa using hkn, fun j _ hjk ↦ hj j (by simpa using hjk)⟩
private theorem hasFailuresWithPrefix_self (k n : ℕ) (σ : SystemConfig n) :
    HasFailuresWithPrefix k k n σ := Or.inl ⟨by omega, fun _ _ ↦ by omega⟩
private theorem hasFailuresWithPrefix_of_lt {k r n : ℕ} (h : r + n < k) (σ : SystemConfig n) :
    ¬ HasFailuresWithPrefix k r n σ := by rintro (⟨_, _⟩ | ⟨_, _, _⟩) <;> omega
private theorem hasFailuresWithPrefix_cons_true {k r n : ℕ} (hr : r < k) (τ : SystemConfig n) :
    HasFailuresWithPrefix k r (n + 1) (Fin.cons true τ) ↔ HasFailuresWithPrefix k 0 n τ := by
  rw [hasFailuresWithPrefix_zero]; constructor
  · rintro (⟨_, hj⟩ | ⟨i, hik, hj⟩)
    · have h0 := hj 0 (by simp; omega); simp at h0
    · by_cases hi0 : i = 0
      · subst hi0; have h0 := hj 0 (Nat.zero_le _) (by simp; omega); simp at h0
      · refine ⟨i - 1, by omega, fun j hj1 hj2 ↦ ?_⟩
        simpa using hj j.succ (by simp; omega) (by simp; omega)
  · rintro ⟨i, hik, hj⟩; refine Or.inr ⟨i + 1, by omega, fun j hj1 hj2 ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp at hj1
    · simpa using hj j' (by simp at hj1; omega) (by simp at hj2; omega)
private theorem hasFailuresWithPrefix_cons_false {k r n : ℕ} (hr : r < k) (τ : SystemConfig n) :
    HasFailuresWithPrefix k r (n + 1) (Fin.cons false τ) ↔
      HasFailuresWithPrefix k (r + 1) n τ := by
  constructor
  · rintro (⟨hkn, hj⟩ | ⟨i, hik, hj⟩)
    · refine Or.inl ⟨by omega, fun j hjlt ↦ by simpa using hj j.succ (by simp; omega)⟩
    · by_cases hi0 : i = 0
      · subst hi0; refine Or.inl ⟨by omega, fun j hjlt ↦ ?_⟩
        simpa using hj j.succ (Nat.zero_le _) (by simp; omega)
      · refine Or.inr ⟨i - 1, by omega, fun j hj1 hj2 ↦ ?_⟩
        simpa using hj j.succ (by simp; omega) (by simp; omega)
  · rintro (⟨hkn, hj⟩ | ⟨i, hik, hj⟩)
    · refine Or.inl ⟨by omega, fun j hjlt ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rfl
      · simpa using hj j' (by simp at hjlt; omega)
    · refine Or.inr ⟨i + 1, by omega, fun j hj1 hj2 ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp at hj1
      · simpa using hj j' (by simp at hj1; omega) (by simp at hj2; omega)

/-- Monomial weight $\prod_{i=0}^{n-1} (\text{if }\sigma(i)\text{ then }X\text{ else }1 - X)$ of a
configuration $\sigma : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
private noncomputable def configWeight (R : Type*) [CommRing R] {n : ℕ} (σ : SystemConfig n) :
    R[X] := ∏ i : Fin n, if σ i = true then Polynomial.X else 1 - Polynomial.X
private theorem configWeight_eq_pow_mul_pow (R : Type*) [CommRing R] {n : ℕ}
    (σ : SystemConfig n) :
    configWeight R σ =
      Polynomial.X ^ (Finset.univ.filter (fun i : Fin n ↦ σ i = true)).card *
        (1 - Polynomial.X) ^ (Finset.univ.filter (fun i : Fin n ↦ σ i = false)).card := by
  unfold configWeight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]; simp only [Bool.not_eq_true]
private theorem configWeight_cons (R : Type*) [CommRing R] {n : ℕ} (b : Bool)
    (τ : SystemConfig n) :
    configWeight R (Fin.cons b τ) =
      (if b = true then Polynomial.X else 1 - Polynomial.X) * configWeight R τ := by
  unfold configWeight; rw [Fin.prod_univ_succ]; simp
private theorem sum_configWeight_univ (R : Type*) [CommRing R] (n : ℕ) :
    ∑ σ : SystemConfig n, configWeight R σ = 1 := by
  induction n with
  | zero => simp [configWeight]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, configWeight_cons, Fintype.sum_bool, ← Finset.mul_sum,
      ih, mul_one]; simp
private noncomputable def workingPrefixSum (R : Type*) [CommRing R] (k r n : ℕ) : R[X] :=
  ∑ σ ∈ Finset.univ.filter (fun σ : SystemConfig n ↦ ¬ HasFailuresWithPrefix k r n σ),
    configWeight R σ
private theorem workingPrefixSum_self (R : Type*) [CommRing R] (k n : ℕ) :
    workingPrefixSum R k k n = 0 := by
  unfold workingPrefixSum; convert Finset.sum_empty; ext σ; simp [hasFailuresWithPrefix_self]
private theorem workingPrefixSum_of_lt (R : Type*) [CommRing R] {k r n : ℕ} (h : r + n < k) :
    workingPrefixSum R k r n = 1 := by
  unfold workingPrefixSum
  have hfilter : Finset.univ.filter (fun σ : SystemConfig n ↦ ¬ HasFailuresWithPrefix k r n σ) =
      Finset.univ := by ext σ; simp [hasFailuresWithPrefix_of_lt h]
  rw [hfilter, sum_configWeight_univ]
private theorem workingPrefixSum_succ (R : Type*) [CommRing R] {k r : ℕ} (hr : r < k) (n : ℕ) :
    workingPrefixSum R k r (n + 1) =
      Polynomial.X * workingPrefixSum R k 0 n +
        (1 - Polynomial.X) * workingPrefixSum R k (r + 1) n := by
  unfold workingPrefixSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, configWeight_cons,
    hasFailuresWithPrefix_cons_true hr, hasFailuresWithPrefix_cons_false hr]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> · refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp_all
private theorem workingPrefixSum_eq_sum_range (R : Type*) [CommRing R] {k : ℕ} :
    ∀ m ≤ k, ∀ n ≥ m,
      workingPrefixSum R k (k - m) n =
        ∑ j ∈ Finset.range m,
          Polynomial.X * (1 - Polynomial.X) ^ j * workingPrefixSum R k 0 (n - 1 - j)
  | 0, _, n, _ => by simp [workingPrefixSum_self]
  | m + 1, hm, n, hn => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hstep : k - (m + 1) + 1 = k - m := by omega
    rw [workingPrefixSum_succ R (by omega) n', hstep,
      workingPrefixSum_eq_sum_range R m (by omega) n' (by omega),
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, mul_one, Nat.add_sub_cancel, add_comm]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : n' - 1 - j = n' - (j + 1) := by omega
    rw [hsub]; ring

/-- Combinatorial probability expansion of the reliability polynomial $R_n(p)$: for $k \ge 1$,
$R_n(p)$ is the sum over all working configurations $\sigma : \mathrm{Fin}\,n \to \mathrm{Bool}$ of
$p^{|\{i \mid \sigma(i) = \mathrm{true}\}|} (1 - p)^{|\{i \mid \sigma(i) = \mathrm{false}\}|}$. -/
theorem relPoly_eq_sum_workingConfigs (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    relPoly R k n =
      ∑ σ ∈ Finset.univ.filter (fun σ : SystemConfig n ↦ IsWorkingConfig k n σ),
        Polynomial.X ^ (Finset.univ.filter (fun i : Fin n ↦ σ i = true)).card *
          (1 - Polynomial.X) ^ (Finset.univ.filter (fun i : Fin n ↦ σ i = false)).card := by
  suffices h : relPoly R k n = workingPrefixSum R k 0 n by
    rw [h]; unfold workingPrefixSum
    have hfilter : Finset.univ.filter (fun σ : SystemConfig n ↦ ¬ HasFailuresWithPrefix k 0 n σ) =
        Finset.univ.filter (fun σ : SystemConfig n ↦ IsWorkingConfig k n σ) :=
      Finset.filter_congr fun _ _ ↦ by rw [IsWorkingConfig, hasFailuresWithPrefix_zero]
    rw [hfilter]; exact Finset.sum_congr rfl fun σ _ ↦ configWeight_eq_pow_mul_pow R σ
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k
    · rw [relPoly_of_lt R hnk, workingPrefixSum_of_lt R (by omega)]
    · rw [relPoly_of_le R hk (by omega)]
      have hrec := workingPrefixSum_eq_sum_range R k le_rfl n (by omega)
      rw [Nat.sub_self] at hrec; rw [hrec]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; rw [ih (n - 1 - j) (by omega)]

/-- The working-configuration event $\{ \sigma : \mathrm{Fin}\,n \to \mathrm{Bool} \mid
\mathrm{IsWorkingConfig}\,k\,n\,\sigma \}$ is an upper set (increasing event): turning failed
components operational preserves the working property. -/
theorem isUpperSet_workingConfigs (k n : ℕ) :
    IsUpperSet {σ : SystemConfig n | IsWorkingConfig k n σ} := by
  intro σ τ hle hσ ⟨i, hik, hfail⟩
  refine hσ ⟨i, hik, fun j hj1 hj2 ↦ ?_⟩
  have hτj := hfail j hj1 hj2
  have hjle := hle j
  cases hσj : σ j
  · rfl
  · rw [hσj, hτj] at hjle
    have htf : ¬ ((true : Bool) ≤ false) := by decide
    exact False.elim (htf hjle)

/-- Evaluating `relPoly ℝ k n` at $p \in \mathbb{R}$ coincides with the multilinear polynomial
extension `ProbabilityTheory.multilinearExt` of the working-configuration event evaluated on the
constant profile $(p, \dots, p)$. -/
theorem relPoly_eval_eq_multilinearExt {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (p : ℝ) :
    (relPoly ℝ k n).eval p =
      ProbabilityTheory.multilinearExt {σ : SystemConfig n | IsWorkingConfig k n σ}
        (fun _ ↦ p) := by
  classical
  rw [relPoly_eq_sum_workingConfigs ℝ hk n, Polynomial.eval_finsetSum,
    ProbabilityTheory.multilinearExt_def, tsum_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : IsWorkingConfig k n σ
  · simp only [hσ, ↓reduceIte,
      Set.indicator_of_mem (show σ ∈ {σ' | IsWorkingConfig k n σ'} from hσ),
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Finset.prod_ite, Finset.prod_const,
      Bool.not_eq_true]
  · simp only [hσ, ↓reduceIte,
      Set.indicator_of_notMem (show σ ∉ {σ' | IsWorkingConfig k n σ'} from hσ)]

/-- For $k \ge 1$ and $p \in [0, 1]$, `(relPoly ℝ k n).eval (p : ℝ)` equals the probability that the
system is working under the homogeneous i.i.d. Bernoulli product measure
`ProbabilityTheory.bernoulliHomMeasure (Fin n) p`. -/
theorem relPoly_eval_eq_bernoulliHomMeasure_real {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (p : unitInterval) :
    (relPoly ℝ k n).eval (p : ℝ) =
      (ProbabilityTheory.bernoulliHomMeasure (Fin n) p).real
        {σ : SystemConfig n | IsWorkingConfig k n σ} := by
  rw [relPoly_eval_eq_multilinearExt hk n (p : ℝ),
    ProbabilityTheory.multilinearExt_const_coe_eq_bernoulliHomMeasure_real]

/-- Two-terminal node reliability probability characterization: for $k \ge 1$ and component
operational probability $p \in [0, 1]$, `(relPoly ℝ k n).eval (p : ℝ)` equals the i.i.d.
Bernoulli($p$) probability that the target terminal $T = n + 1$ is reachable from the source
terminal $S = 0$ in the active-node induced subgraph of `consecutiveSystemGraph k n`. -/
theorem relPoly_eval_eq_bernoulliHomMeasure_real_reachable {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (p : unitInterval) :
    (relPoly ℝ k n).eval (p : ℝ) =
      (ProbabilityTheory.bernoulliHomMeasure (Fin n) p).real
        {σ : SystemConfig n |
          ((consecutiveSystemGraph k n).induce
            {v : Fin (n + 2) | activeVertex n σ v = true}).Reachable
            (activeSourceVertex n σ) (activeTargetVertex n σ)} := by
  rw [relPoly_eval_eq_bernoulliHomMeasure_real hk n p]
  congr 1; ext σ; exact isWorkingConfig_iff_reachable hk σ

/-! ## 3. Transformed Polynomial `auxPoly` and Equations `(3)`–`(5)` and `(11)` -/

/-- The transformed polynomial $P_n(z) \in R[X]$ associated with the reliability polynomial by
$R_n(p) = p^n P_n((1 - p)/p)$, defined by $P_n(z) = (1 + z)^n$ for $0 \le n < k$ and
$P_n(z) = \sum_{j=0}^{k-1} z^j P_{n - 1 - j}(z)$ for $n \ge k$. -/
noncomputable def auxPoly (R : Type*) [CommRing R] (k : ℕ) (n : ℕ) : R[X] :=
  if n < k ∨ k = 0 then (1 + Polynomial.X) ^ n
  else ∑ j ∈ (Finset.range k).attach, Polynomial.X ^ j.1 * auxPoly R k (n - 1 - j.1)
termination_by n
decreasing_by omega

/-- Initial conditions for $P_n(z)$: for $0 \le n < k$, $P_n(z) = (1 + z)^n$. -/
@[simp] theorem auxPoly_of_lt (R : Type*) [CommRing R] {k n : ℕ} (h : n < k) :
    auxPoly R k n = (1 + Polynomial.X) ^ n := by rw [auxPoly]; simp [h]

/-- At $n = 0$, $P_0(z) = 1$. -/
@[simp] theorem auxPoly_zero (R : Type*) [CommRing R] (k : ℕ) : auxPoly R k 0 = 1 := by
  rw [auxPoly]; by_cases hk : k = 0 <;> simp [hk, Nat.pos_of_ne_zero]

/-- Order-$k$ recurrence relation for $P_n(z)$ (`0`-indexed form): for $k \ge 1$ and $n \ge k$,
$P_n(z) = \sum_{j=0}^{k-1} z^j P_{n - 1 - j}(z)$. -/
theorem auxPoly_of_le (R : Type*) [CommRing R] {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    auxPoly R k n = ∑ j ∈ Finset.range k, Polynomial.X ^ j * auxPoly R k (n - 1 - j) := by
  conv_lhs => rw [auxPoly]
  have hcond : ¬ (n < k ∨ k = 0) := by omega
  simp only [hcond, ↓reduceIte]
  exact Finset.sum_attach (Finset.range k) (fun j ↦ Polynomial.X ^ j * auxPoly R k (n - 1 - j))

/-- Order-$k$ recurrence relation for $P_n(z)$ (`1`-indexed form): for $k \ge 1$ and $n \ge k$,
$P_n(z) = \sum_{j=1}^k z^{j-1} P_{n - j}(z)$. -/
theorem auxPoly_of_le_Icc (R : Type*) [CommRing R] {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    auxPoly R k n = ∑ j ∈ Finset.Icc 1 k, Polynomial.X ^ (j - 1) * auxPoly R k (n - j) := by
  rw [auxPoly_of_le R hk hn]; refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro i _ j _ hij; dsimp at hij; omega
  · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image, Finset.mem_range] at hj ⊢
    exact ⟨j - 1, by omega, by omega⟩
  · intro j _; have hsub : n - 1 - j = n - (j + 1) := by omega
    rw [Nat.add_sub_cancel, hsub]

/-- Ring homomorphisms commute with `auxPoly`. -/
theorem map_auxPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k n : ℕ) :
    (auxPoly R k n).map f = auxPoly S k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k ∨ k = 0
    · rw [auxPoly, auxPoly]; simp [hnk]
    · rw [auxPoly_of_le R (by omega) (by omega), auxPoly_of_le S (by omega) (by omega),
        Polynomial.map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; simp [ih (n - 1 - j) (by omega)]

/-- Relationship between the reliability polynomial $R_n(p)$ and the transformed polynomial
$P_n(z)$: over any field $F$, for $k \ge 1$ and $p \ne 0$, $R_n(p) = p^n P_n((1 - p)/p)$. -/
theorem relPoly_eval_eq_pow_mul_auxPoly_eval {F : Type*} [Field F] {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    {p : F} (hp : p ≠ 0) :
    (relPoly F k n).eval p = p ^ n * (auxPoly F k n).eval ((1 - p) / p) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k
    · rw [relPoly_of_lt F hnk, auxPoly_of_lt F hnk]
      simp only [Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, ← mul_pow]
      have hmul : p * (1 + (1 - p) / p) = 1 := by field_simp [hp]; ring
      rw [hmul, one_pow]
    · rw [relPoly_of_le F hk (by omega), auxPoly_of_le F hk (by omega),
        Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, ih (n - 1 - j) (by omega)]
      have hpow : p ^ n = p * p ^ j * p ^ (n - 1 - j) := by
        calc p ^ n = p ^ (1 + j + (n - 1 - j)) := by congr 1; omega
          _ = p * p ^ j * p ^ (n - 1 - j) := by rw [pow_add, pow_add, pow_one]
      have hdiv : p ^ j * ((1 - p) / p) ^ j = (1 - p) ^ j := by
        rw [← mul_pow, mul_div_cancel₀ _ hp]
      rw [← hdiv, hpow]; ring

/-- Equivalent form of $R_n(p) = p^n P_n(z)$ with $z = 1/p - 1$. -/
theorem relPoly_eval_eq_pow_mul_auxPoly_eval_inv_sub_one {F : Type*} [Field F] {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) {p : F} (hp : p ≠ 0) :
    (relPoly F k n).eval p = p ^ n * (auxPoly F k n).eval (1 / p - 1) := by
  have hsub : (1 - p) / p = 1 / p - 1 := by rw [sub_div, div_self hp]
  rw [relPoly_eval_eq_pow_mul_auxPoly_eval hk n hp, hsub]

/-- Every nonzero root $p \ne 0$ of $R_n(p)$ maps to a root $z = (1 - p)/p \ne -1$ of $P_n(z)$. -/
theorem isRoot_auxPoly_of_isRoot_relPoly {F : Type*} [Field F] {k n : ℕ} (hk : 1 ≤ k) {p : F}
    (hp : p ≠ 0) (hroot : (relPoly F k n).IsRoot p) :
    (1 - p) / p ≠ -1 ∧ (auxPoly F k n).IsRoot ((1 - p) / p) := by
  refine ⟨fun h ↦ one_ne_zero (by linear_combination (div_eq_iff hp).mp h : (1 : F) = 0), ?_⟩
  rw [Polynomial.IsRoot.def] at hroot ⊢; rw [relPoly_eval_eq_pow_mul_auxPoly_eval hk n hp] at hroot
  exact (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero n hp)

/-- Every root $z \ne -1$ of $P_n(z)$ maps to a nonzero root $p = 1/(z + 1) \ne 0$ of $R_n(p)$. -/
theorem isRoot_relPoly_of_isRoot_auxPoly {F : Type*} [Field F] {k n : ℕ} (hk : 1 ≤ k) {z : F}
    (hz : z ≠ -1) (hroot : (auxPoly F k n).IsRoot z) :
    1 / (z + 1) ≠ 0 ∧ (relPoly F k n).IsRoot (1 / (z + 1)) := by
  have hz1 : z + 1 ≠ 0 := fun h ↦ hz (by linear_combination h)
  have hp : (1 : F) / (z + 1) ≠ 0 := one_div_ne_zero hz1
  refine ⟨hp, ?_⟩
  rw [Polynomial.IsRoot.def] at hroot ⊢; rw [relPoly_eval_eq_pow_mul_auxPoly_eval hk n hp]
  have htrans : (1 - 1 / (z + 1)) / (1 / (z + 1)) = z := by field_simp [hz1]; ring
  rw [htrans, hroot, mul_zero]

/-- All coefficients of $P_n(z)$ over $\mathbb{Z}$ are nonnegative. -/
theorem coeff_auxPoly_int_nonneg (k n i : ℕ) : 0 ≤ (auxPoly ℤ k n).coeff i := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases hnk : n < k ∨ k = 0
    · rw [auxPoly]; simp only [hnk, ↓reduceIte]
      rw [add_comm, Polynomial.coeff_X_add_one_pow]; positivity
    · rw [auxPoly_of_le ℤ (by omega) (by omega), Polynomial.finsetSum_coeff]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact ih (n - 1 - j) (by omega) (i - j)
      · exact le_rfl

/-- For $k \ge 1$ and all $n$, evaluating $P_n(z)$ at $z = 0$ yields $1$. -/
@[simp] theorem eval_zero_auxPoly (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (auxPoly R k n).eval 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k
    · simp [auxPoly_of_lt R hnk]
    · rw [auxPoly_of_le R hk (by omega), Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
      · simp [ih (n - 1) (by omega)]
      · intro j _ hj0; simp [zero_pow hj0]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr hk))

/-- For $k \ge 1$ and all $n$, the constant coefficient of $P_n(z)$ is $1$. -/
@[simp] theorem coeff_zero_auxPoly (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (auxPoly R k n).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_auxPoly R hk n]

/-- Over any nontrivial commutative ring $R$, $P_n(z) \ne 0$ for all $k \ge 1$ and $n \ge 0$. -/
theorem auxPoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    auxPoly R k n ≠ 0 := by
  intro h; have h0 : (auxPoly R k n).coeff 0 = 0 := by simp [h]
  rw [coeff_zero_auxPoly R hk n] at h0; exact one_ne_zero h0

/-- For $k \ge 2$ and all $n$, the linear coefficient $[z^1] P_n(z)$ is equal to $n$. -/
@[simp] theorem coeff_one_auxPoly (R : Type*) [CommRing R] {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (auxPoly R k n).coeff 1 = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k
    · rw [auxPoly_of_lt R hnk, add_comm, Polynomial.coeff_X_add_one_pow, Nat.choose_one_right]
    · have hk1 : 1 ≤ k := by omega
      rw [auxPoly_of_le R hk1 (by omega), Polynomial.finsetSum_coeff]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest :
          ∑ x ∈ Finset.range k', (Polynomial.X ^ (x + 1 + 1) *
            auxPoly R (k' + 2) (n - 1 - (x + 1 + 1))).coeff 1 = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_; rw [Polynomial.coeff_X_pow_mul']; simp
      rw [hrest, zero_add]
      simp only [zero_add, pow_one, Polynomial.coeff_X_mul, coeff_zero_auxPoly R hk1,
        pow_zero, one_mul, Nat.sub_zero, ih (n - 1) (by omega)]
      have hn1 : 1 ≤ n := by omega
      push_cast [hn1]; ring

/-- Over any characteristic-zero ring, for $k \ge 2$ and $n \ge 1$, $\deg P_n(z) \ge 1$. -/
theorem one_le_natDegree_auxPoly (R : Type*) [CommRing R] [CharZero R] {k n : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n) : 1 ≤ (auxPoly R k n).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  rw [coeff_one_auxPoly R hk n]; exact Nat.cast_ne_zero.mpr (by omega)

/-- Shifted recurrence relation for $P_n(z)$: for $k \ge 2$ and $n \ge k + 1$,
$P_n(z) = \sum_{j=2}^k (z^{j-2} + z^{j-1}) P_{n-j}(z) + z^{k-1} P_{n-k-1}(z)$. -/
theorem auxPoly_eq_shifted_sum (R : Type*) [CommRing R] {k n : ℕ} (hk : 2 ≤ k)
    (hn : k + 1 ≤ n) :
    auxPoly R k n =
      (∑ j ∈ Finset.Icc 2 k,
        (Polynomial.X ^ (j - 2) + Polynomial.X ^ (j - 1)) * auxPoly R k (n - j)) +
        Polynomial.X ^ (k - 1) * auxPoly R k (n - k - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hsplit1 : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1 : auxPoly R k n = auxPoly R k (n - 1) +
      ∑ j ∈ Finset.Icc 2 k, Polynomial.X ^ (j - 1) * auxPoly R k (n - j) := by
    rw [auxPoly_of_le_Icc R hk1 (by omega), hsplit1, Finset.sum_insert (by simp)]; simp
  have hsplit2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem2 : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
  have h2 : auxPoly R k (n - 1) =
      (∑ j ∈ Finset.Icc 2 k, Polynomial.X ^ (j - 2) * auxPoly R k (n - j)) +
        Polynomial.X ^ (k - 1) * auxPoly R k (n - k - 1) := by
    rw [auxPoly_of_le_Icc R hk1 (by omega), hsplit2, Finset.sum_insert hnotmem2, add_comm]
    congr 1
    · refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro i _ j _ hij; dsimp at hij; omega
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image] at hj ⊢
        exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        have hsub1 : j + 1 - 2 = j - 1 := by omega
        have hsub2 : n - 1 - j = n - (j + 1) := by omega
        rw [hsub1, hsub2]
    · have hsubk : n - 1 - k = n - k - 1 := by omega
      rw [hsubk]
  rw [h1, h2]
  have hsum : (∑ j ∈ Finset.Icc 2 k, Polynomial.X ^ (j - 2) * auxPoly R k (n - j)) +
      (∑ j ∈ Finset.Icc 2 k, Polynomial.X ^ (j - 1) * auxPoly R k (n - j)) =
      ∑ j ∈ Finset.Icc 2 k,
        (Polynomial.X ^ (j - 2) + Polynomial.X ^ (j - 1)) * auxPoly R k (n - j) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination hsum

/-- Periodicity of $P_n(-1)$ with step $k + 1$: for $k \ge 2$ and $n \ge k + 1$,
$P_n(-1) = (-1)^{k-1} P_{n - k - 1}(-1)$. -/
theorem auxPoly_eval_neg_one_of_ge (R : Type*) [CommRing R] {k n : ℕ} (hk : 2 ≤ k)
    (hn : k + 1 ≤ n) :
    (auxPoly R k n).eval (-1) =
      (-1 : R) ^ (k - 1) * (auxPoly R k (n - (k + 1))).eval (-1) := by
  rw [auxPoly_eq_shifted_sum R hk hn]
  simp only [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hzero : ∑ j ∈ Finset.Icc 2 k,
      (((-1 : R) ^ (j - 2) + (-1 : R) ^ (j - 1)) * (auxPoly R k (n - j)).eval (-1)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj; have hj1 : j - 1 = (j - 2) + 1 := by omega
    rw [hj1, pow_succ, mul_neg_one, add_neg_cancel, zero_mul]
  have hsub : n - k - 1 = n - (k + 1) := by omega
  rw [hzero, zero_add, hsub]

/-- For $1 \le r < k$, $P_r(-1) = 0$. -/
theorem auxPoly_eval_neg_one_of_pos_of_lt (R : Type*) [CommRing R] {k r : ℕ}
    (hr1 : 1 ≤ r) (hrk : r < k) : (auxPoly R k r).eval (-1) = 0 := by
  rw [auxPoly_of_lt R hrk]; simp [zero_pow (by omega : r ≠ 0)]

/-- At $n = k$ (for $k \ge 2$), $P_k(-1) = (-1)^{k-1}$. -/
theorem auxPoly_self_eval_neg_one (R : Type*) [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    (auxPoly R k k).eval (-1) = (-1 : R) ^ (k - 1) := by
  rw [auxPoly_of_le R (by omega) le_rfl, Polynomial.eval_finsetSum, Finset.sum_eq_single (k - 1)]
  · simp
  · intro j hj hjk; rw [Finset.mem_range] at hj
    have hpos : 1 ≤ k - 1 - j := by omega
    have hlt : k - 1 - j < k := by omega
    simp [auxPoly_eval_neg_one_of_pos_of_lt R hpos hlt]
  · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))

/-- For all $m \ge 0$ and $k \ge 2$, $P_{m(k+1)}(-1) = (-1)^{m(k-1)}$. -/
theorem auxPoly_mul_add_one_eval_neg_one (R : Type*) [CommRing R] {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (auxPoly R k (m * (k + 1))).eval (-1) = (-1 : R) ^ (m * (k - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hge : k + 1 ≤ (m + 1) * (k + 1) := by simp [Nat.succ_mul]
    rw [auxPoly_eval_neg_one_of_ge R hk hge]
    have hsub : (m + 1) * (k + 1) - (k + 1) = m * (k + 1) := by
      rw [Nat.succ_mul, Nat.add_sub_cancel]
    rw [hsub, ih, ← pow_add]; congr 1; ring

/-- Over any nontrivial commutative ring $R$, $z = -1$ is not a root of $P_{m(k+1)}(z)$ for any
$m \ge 0$ and $k \ge 2$. -/
theorem not_isRoot_neg_one_auxPoly_mul_add_one (R : Type*) [CommRing R] [Nontrivial R] {k : ℕ}
    (hk : 2 ≤ k) (m : ℕ) : ¬ (auxPoly R k (m * (k + 1))).IsRoot (-1) := by
  rw [Polynomial.IsRoot.def, auxPoly_mul_add_one_eval_neg_one R hk m]
  exact ((IsUnit.neg isUnit_one).pow (m * (k - 1))).ne_zero

/-- For all $m \ge 1$ and $k \ge 2$, $P_{m(k+1)-1}(-1) = (-1)^{m(k-1)}$. -/
theorem auxPoly_mul_add_one_sub_one_eval_neg_one (R : Type*) [CommRing R] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (auxPoly R k (m * (k + 1) - 1)).eval (-1) = (-1 : R) ^ (m * (k - 1)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  clear hm; induction m' with
  | zero => simp [auxPoly_self_eval_neg_one R hk]
  | succ m' ih =>
    have hmul : (m' + 1 + 1) * (k + 1) = (m' + 1) * (k + 1) + (k + 1) := by ring
    have hpos : k + 1 ≤ (m' + 1) * (k + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos m')
    rw [auxPoly_eval_neg_one_of_ge R hk (by omega)]
    have hsub : (m' + 1 + 1) * (k + 1) - 1 - (k + 1) = (m' + 1) * (k + 1) - 1 := by omega
    rw [hsub, ih, ← pow_add]; congr 1; ring

/-- Over any nontrivial commutative ring $R$, $z = -1$ is not a root of $P_{m(k+1)-1}(z)$ for any
$m \ge 1$ and $k \ge 2$. -/
theorem not_isRoot_neg_one_auxPoly_mul_add_one_sub_one (R : Type*) [CommRing R] [Nontrivial R]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ¬ (auxPoly R k (m * (k + 1) - 1)).IsRoot (-1) := by
  rw [Polynomial.IsRoot.def, auxPoly_mul_add_one_sub_one_eval_neg_one R hk hm]
  exact ((IsUnit.neg isUnit_one).pow (m * (k - 1))).ne_zero

/-- For all $m \ge 0$, $k \ge 2$, and $1 \le r \le k - 1$, $z = -1$ is a root of
$P_{m(k+1)+r}(z)$. -/
theorem isRoot_neg_one_auxPoly_mul_add_one_add (R : Type*) [CommRing R] {k r : ℕ} (hk : 2 ≤ k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) (m : ℕ) :
    (auxPoly R k (m * (k + 1) + r)).IsRoot (-1) := by
  rw [Polynomial.IsRoot.def]; induction m with
  | zero => simpa using auxPoly_eval_neg_one_of_pos_of_lt R hr1 (by omega)
  | succ m ih =>
    have hmul : (m + 1) * (k + 1) + r = m * (k + 1) + r + (k + 1) := by ring
    rw [auxPoly_eval_neg_one_of_ge R hk (by omega)]
    have hsub : (m + 1) * (k + 1) + r - (k + 1) = m * (k + 1) + r := by omega
    rw [hsub, ih, mul_zero]

/-! ## 4. Characteristic Polynomial of the $P_n(z)$ Recurrence and Roots at $z = -1$ -/

/-- The characteristic polynomial
$\chi_k(z; \lambda) = \lambda^k - \sum_{j=0}^{k-1} z^j \lambda^{k-1-j} \in \mathbb{C}[X]$ of the
order-$k$ recurrence relation for $P_n(z)$. -/
noncomputable def charPolyAux (k : ℕ) (z : ℂ) : ℂ[X] :=
  Polynomial.X ^ k - ∑ j ∈ Finset.range k, Polynomial.C (z ^ j) * Polynomial.X ^ (k - 1 - j)

/-- Definitional expansion of `charPolyAux`. -/
theorem charPolyAux_def (k : ℕ) (z : ℂ) :
    charPolyAux k z =
      Polynomial.X ^ k -
        ∑ j ∈ Finset.range k, Polynomial.C (z ^ j) * Polynomial.X ^ (k - 1 - j) := by
  unfold charPolyAux; rfl

/-- Recursive step for `charPolyAux`:
$\chi_{k+1}(z; \lambda) = \lambda \chi_k(z; \lambda) - z^k$. -/
theorem charPolyAux_succ (k : ℕ) (z : ℂ) :
    charPolyAux (k + 1) z = Polynomial.X * charPolyAux k z - Polynomial.C (z ^ k) := by
  unfold charPolyAux
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
    mul_sub, ← pow_succ', Finset.mul_sum]
  have hsum : (∑ j ∈ Finset.range k, Polynomial.C (z ^ j) * Polynomial.X ^ (k - j)) =
      ∑ j ∈ Finset.range k,
        Polynomial.X * (Polynomial.C (z ^ j) * Polynomial.X ^ (k - 1 - j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; have hpow : k - j = (k - 1 - j) + 1 := by omega
    rw [hpow, pow_succ]; ring
  rw [hsum]; ring

/-- For $k \ge 1$, `(charPolyAux k z).natDegree = k`. -/
@[simp] theorem natDegree_charPolyAux {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (charPolyAux k z).natDegree = k := by
  unfold charPolyAux; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow k
  · rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]; refine ⟨by omega, fun j hj ↦ ?_⟩
    rw [Finset.mem_range] at hj
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)

/-- For $k \ge 1$, the characteristic polynomial `charPolyAux k z` is monic of degree $k$. -/
theorem monic_charPolyAux {k : ℕ} (hk : 1 ≤ k) (z : ℂ) : (charPolyAux k z).Monic := by
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, natDegree_charPolyAux hk z]; unfold charPolyAux
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff]
  have hzero :
      ∑ j ∈ Finset.range k, (Polynomial.C (z ^ j) * Polynomial.X ^ (k - 1 - j)).coeff k = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : k ≠ k - 1 - j := by omega
    simp [hne]
  rw [hzero, sub_zero]

/-- Telescoping multiplication identity for `charPolyAux`: for $k \ge 1$,
$(\lambda - z) \chi_k(z; \lambda) = \lambda^{k+1} - (1 + z) \lambda^k + z^k$. -/
theorem X_sub_C_mul_charPolyAux {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (Polynomial.X - Polynomial.C z) * charPolyAux k z =
      Polynomial.X ^ (k + 1) - Polynomial.C (1 + z) * Polynomial.X ^ k + Polynomial.C (z ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk; induction m with
  | zero =>
    unfold charPolyAux
    simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, pow_zero, Polynomial.C_1,
      Nat.sub_self, mul_one, pow_one, Polynomial.C_add]; ring
  | succ m ih =>
    rw [charPolyAux_succ (m + 1) z, mul_sub, ← mul_assoc,
      mul_comm (Polynomial.X - Polynomial.C z) Polynomial.X, mul_assoc, ih]
    simp only [pow_succ, Polynomial.C_mul]; ring

/-- At $z = -1$, $(\lambda + 1) \chi_k(-1; \lambda) = \lambda^{k+1} - (-1)^{k+1}$ for $k \ge 1$. -/
theorem X_add_one_mul_charPolyAux_neg_one {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.X + 1) * charPolyAux k (-1) =
      Polynomial.X ^ (k + 1) - Polynomial.C ((-1 : ℂ) ^ (k + 1)) := by
  have h := X_sub_C_mul_charPolyAux hk (-1)
  have h1 : Polynomial.X - Polynomial.C (-1 : ℂ) = Polynomial.X + 1 := by simp [sub_eq_add_neg]
  rw [h1] at h; rw [h]; simp [pow_succ]

/-- Evaluating $\chi_k(-1; \lambda)$ at $\lambda = -1$ yields $(-1)^k (k + 1)$. -/
theorem eval_neg_one_charPolyAux_neg_one (k : ℕ) :
    (charPolyAux k (-1)).eval (-1) = (-1 : ℂ) ^ k * (k + 1 : ℂ) := by
  induction k with
  | zero => simp [charPolyAux]
  | succ k ih =>
    rw [charPolyAux_succ]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      ih, pow_succ]; push_cast; ring

/-- At $z = -1$, $\lambda = -1$ is never a root of $\chi_k(-1; \lambda)$. -/
theorem eval_neg_one_charPolyAux_neg_one_ne_zero (k : ℕ) :
    (charPolyAux k (-1)).eval (-1) ≠ 0 := by
  rw [eval_neg_one_charPolyAux_neg_one]
  exact mul_ne_zero (pow_ne_zero k (by norm_num)) (by exact_mod_cast Nat.succ_ne_zero k)

/-- For $k \ge 1$ and $\lambda \in \mathbb{C}$, $\lambda$ is a root of $\chi_k(-1; \lambda)$ if and
only if $\lambda^{k+1} = (-1)^{k+1}$ and $\lambda \ne -1$. -/
theorem isRoot_charPolyAux_neg_one_iff {k : ℕ} (hk : 1 ≤ k) (w : ℂ) :
    (charPolyAux k (-1)).IsRoot w ↔ w ^ (k + 1) = (-1 : ℂ) ^ (k + 1) ∧ w ≠ -1 := by
  have hmul := congrArg (Polynomial.eval w) (X_add_one_mul_charPolyAux_neg_one hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C] at hmul
  constructor
  · intro hroot; rw [Polynomial.IsRoot.def] at hroot
    have hne : w ≠ -1 := by rintro rfl; exact eval_neg_one_charPolyAux_neg_one_ne_zero k hroot
    rw [hroot, mul_zero] at hmul; exact ⟨sub_eq_zero.mp hmul.symm, hne⟩
  · rintro ⟨hpow, hne⟩; rw [Polynomial.IsRoot.def]
    have hw1 : w + 1 ≠ 0 := fun h ↦ hne (by linear_combination h)
    rw [hpow, sub_self] at hmul; exact (mul_eq_zero.mp hmul).resolve_left hw1

/-- The $k$ distinct characteristic roots of $\chi_k(-1; \lambda)$ on the unit circle:
$\lambda_j(-1) = -\exp(2 \pi i (j + 1) / (k + 1))$ for $j \in \mathrm{Fin}\,k$. -/
noncomputable def charRootNegOne (k : ℕ) (j : Fin k) : ℂ :=
  -Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) + 1 : ℂ) / (k + 1 : ℂ))

/-- Definitional unfolding of `charRootNegOne`. -/
theorem charRootNegOne_def (k : ℕ) (j : Fin k) :
    charRootNegOne k j =
      -Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) + 1 : ℂ) / (k + 1 : ℂ)) := by
  unfold charRootNegOne; rfl

/-- Every characteristic root $\lambda_j(-1)$ at $z = -1$ has modulus $1$. -/
@[simp] theorem norm_charRootNegOne (k : ℕ) (j : Fin k) : ‖charRootNegOne k j‖ = 1 := by
  unfold charRootNegOne; rw [norm_neg]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((j : ℕ) + 1 : ℂ) / (k + 1 : ℂ) =
      (((2 * Real.pi * ((j : ℕ) + 1) / (k + 1) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Every characteristic root $\lambda_j(-1)$ at $z = -1$ is nonzero. -/
theorem charRootNegOne_ne_zero (k : ℕ) (j : Fin k) : charRootNegOne k j ≠ 0 := by
  intro h; have hnorm := norm_charRootNegOne k j; simp [h] at hnorm

/-- Every characteristic root $\lambda_j(-1)$ satisfies $(\lambda_j(-1))^{k+1} = (-1)^{k+1}$. -/
theorem charRootNegOne_pow_add_one (k : ℕ) (j : Fin k) :
    (charRootNegOne k j) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) := by
  unfold charRootNegOne; rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
  have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hexp : ((k + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((j : ℕ) + 1 : ℂ) / (k + 1 : ℂ)) =
      (((j : ℕ) + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hk1]
  rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- Every characteristic root $\lambda_j(-1)$ is distinct from $-1$. -/
theorem charRootNegOne_ne_neg_one (k : ℕ) (j : Fin k) : charRootNegOne k j ≠ -1 := by
  unfold charRootNegOne; intro h
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) + 1 : ℂ) / (k + 1 : ℂ)) = 1 :=
    neg_inj.mp h
  rw [Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨m, hm⟩
  have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 * Real.pi * Complex.I) * ((j : ℕ) + 1 : ℂ) =
      (2 * Real.pi * Complex.I) * ((m : ℂ) * (k + 1 : ℂ)) := by
    have hm' := (div_eq_iff hk1).mp hm; linear_combination hm'
  have hint : ((j : ℕ) + 1 : ℤ) = m * (k + 1 : ℤ) := by
    exact_mod_cast mul_left_cancel₀ hpi hmul
  have hjlt : ((j : ℕ) + 1 : ℤ) < (k + 1 : ℤ) := by exact_mod_cast Nat.add_lt_add_right j.2 1
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · have : m * (k + 1 : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega); omega
  · simp at hint; omega
  · have : (k + 1 : ℤ) ≤ m * (k + 1 : ℤ) := le_mul_of_one_le_left (by omega) (by omega); omega

/-- Every $\lambda_j(-1)$ is a root of $\chi_k(-1; \lambda)$. -/
theorem isRoot_charPolyAux_neg_one_charRootNegOne (k : ℕ) (j : Fin k) :
    (charPolyAux k (-1)).IsRoot (charRootNegOne k j) := by
  rw [isRoot_charPolyAux_neg_one_iff (Nat.succ_le_of_lt (pos_of_gt j.2))]
  exact ⟨charRootNegOne_pow_add_one k j, charRootNegOne_ne_neg_one k j⟩

/-- The $k$ characteristic roots $\lambda_0(-1), \dots, \lambda_{k-1}(-1)$ at $z = -1$ are pairwise
distinct. -/
theorem charRootNegOne_injective (k : ℕ) : Function.Injective (charRootNegOne k) := by
  intro j₁ j₂ h; unfold charRootNegOne at h
  have hexp := neg_inj.mp h
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp; rcases hexp with ⟨m, hm⟩
  have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 * Real.pi * Complex.I) * (((j₁ : ℕ) : ℂ) - ((j₂ : ℕ) : ℂ)) =
      (2 * Real.pi * Complex.I) * ((m : ℂ) * (k + 1 : ℂ)) := by
    have hsub : 2 * Real.pi * Complex.I * ((j₁ : ℕ) + 1 : ℂ) / (k + 1 : ℂ) -
        2 * Real.pi * Complex.I * ((j₂ : ℕ) + 1 : ℂ) / (k + 1 : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := sub_eq_iff_eq_add'.mpr hm
    rw [← sub_div, ← mul_sub] at hsub
    have hsub' := (div_eq_iff hk1).mp hsub; linear_combination hsub'
  have hint : ((j₁ : ℕ) : ℤ) - ((j₂ : ℕ) : ℤ) = m * (k + 1 : ℤ) := by
    exact_mod_cast mul_left_cancel₀ hpi hmul
  have h1 : (j₁ : ℕ) < k := j₁.2
  have h2 : (j₂ : ℕ) < k := j₂.2
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · have hm1 : m ≤ -1 := by omega
    have : m * (k + 1 : ℤ) ≤ -(k + 1 : ℤ) := by nlinarith
    omega
  · simp only [zero_mul, sub_eq_zero, Nat.cast_inj] at hint; exact Fin.ext hint
  · have : (k + 1 : ℤ) ≤ m * (k + 1 : ℤ) := le_mul_of_one_le_left (by omega) (by omega); omega

/-- Linear factorization of $\chi_k(-1; \lambda)$ over $\mathbb{C}$ into its $k$ distinct
unit-circle roots: for $k \ge 1$,
$\chi_k(-1; \lambda) = \prod_{j=0}^{k-1} (\lambda - \lambda_j(-1))$. -/
theorem charPolyAux_neg_one_eq_prod {k : ℕ} (hk : 1 ≤ k) :
    charPolyAux k (-1) = ∏ j : Fin k, (Polynomial.X - Polynomial.C (charRootNegOne k j)) := by
  have hdvd : (∏ j : Fin k, (Polynomial.X - Polynomial.C (charRootNegOne k j))) ∣
      charPolyAux k (-1) := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) (fun j _ ↦ ?_)
    · exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id
        ((charRootNegOne_injective k).ne hij)
    · exact Polynomial.dvd_iff_isRoot.mpr (isRoot_charPolyAux_neg_one_charRootNegOne k j)
  have hdeg : (charPolyAux k (-1)).natDegree ≤
      (∏ j : Fin k, (Polynomial.X - Polynomial.C (charRootNegOne k j))).natDegree := by
    rw [natDegree_charPolyAux hk (-1), Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ, Fintype.card_fin]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (Polynomial.monic_prod_X_sub_C (charRootNegOne k) Finset.univ)
    (monic_charPolyAux hk (-1)) hdvd hdeg

/-- Explicit formula for the derivative of $\chi_k(-1; \lambda)$ at each characteristic root
$\lambda_j(-1)$: $(\lambda_j(-1) + 1) \chi_k'(-1; \lambda_j(-1)) = (k + 1) \lambda_j(-1)^k$. -/
theorem mul_eval_derivative_charPolyAux_neg_one {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    (charRootNegOne k j + 1) *
        (Polynomial.derivative (charPolyAux k (-1))).eval (charRootNegOne k j) =
      (k + 1 : ℂ) * (charRootNegOne k j) ^ k := by
  have hderiv := congrArg (fun p : ℂ[X] ↦ (Polynomial.derivative p).eval (charRootNegOne k j))
    (X_add_one_mul_charPolyAux_neg_one hk)
  have hroot : (charPolyAux k (-1)).eval (charRootNegOne k j) = 0 :=
    isRoot_charPolyAux_neg_one_charRootNegOne k j
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_one, add_zero, one_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_pow, hroot, zero_add] at hderiv
  exact_mod_cast hderiv

/-- All $k$ characteristic roots $\lambda_j(-1)$ of $\chi_k(-1; \lambda)$ are simple roots:
$\chi_k'(-1; \lambda_j(-1)) \ne 0$. -/
theorem eval_derivative_charPolyAux_neg_one_ne_zero {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    (Polynomial.derivative (charPolyAux k (-1))).eval (charRootNegOne k j) ≠ 0 := by
  intro hzero; have h := mul_eval_derivative_charPolyAux_neg_one hk j
  rw [hzero, mul_zero] at h
  exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
    (pow_ne_zero k (charRootNegOne_ne_zero k j)) h.symm

end Papers.arxiv_2208_14173
