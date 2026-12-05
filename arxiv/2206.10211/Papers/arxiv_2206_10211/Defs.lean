module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majed Haddad, Piotr Wiecek, Oussama
   Habachi, Samir M. Perlaza, Shahid M. Shah, "FEAT: Fair Coordinated Iterative Water-Filling
   Algorithm", arXiv:2206.10211 (v1), https://arxiv.org/abs/2206.10211. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.Waterfilling
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Parallel Gaussian MAC Water-Filling Game

Core definitions and API lemmas for the $N$-user, $K$-carrier parallel Gaussian multiple access
channel (MAC) power-control game and the disjoint-carrier water-filling game of
`arXiv:2206.10211v1`.

## Main declarations

- `Papers.«arxiv-2206.10211».macUtility`: per-user spectral efficiency utility $u_n(\mathbf{p})$.
- `Papers.«arxiv-2206.10211».powerBudgetSet`: per-user simplex power budget constraint
  $\mathcal{P}_n$.
- `Papers.«arxiv-2206.10211».subsetUtility`: interference-free single-user utility on a carrier
  subset $S \subseteq \mathrm{Fin}\,K$.
- `Papers.«arxiv-2206.10211».subsetBudgetSet`: power budget set restricted to carriers in $S$.
- `Papers.«arxiv-2206.10211».macWaterfillingStep`,
  `Papers.«arxiv-2206.10211».IsMacWaterfilling`: multi-user water-filling best-response formula
  and predicate.
- `Papers.«arxiv-2206.10211».IsSubsetWaterfilling`: interference-free water-filling on a carrier
  subset $S$.
- `Papers.«arxiv-2206.10211».IsMulEpsNashEquilibriumOn`: multiplicative $\varepsilon$-Nash
  equilibrium $(1 + \varepsilon) u_i(x) \ge u_i(x_{-i}, y)$.
- `Papers.«arxiv-2206.10211».disjointFeasibleSet`,
  `Papers.«arxiv-2206.10211».IsDisjointCarrierNE`: feasible strategy set and generalized Nash
  equilibrium predicate for the disjoint-carrier water-filling game.
- `Papers.«arxiv-2206.10211».socialWelfare`: sum of user utilities $\sum_{n} u_n(\mathbf{p})$.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10211v1`):
- `\label{sec:model}` (`\label{eq:util_se}`, `\label{eq:pbudget}`): `macUtility`, `powerBudgetSet`.
- `\label{sec:game-model}` (`\label{eq:wf}`, `\label{eq:Nash}`): `macWaterfillingStep`,
  `IsMacWaterfilling`, `IsMulEpsNashEquilibriumOn`.
- `\label{sec:theory}` (`\label{prop:DCWGequilibria}`): `disjointFeasibleSet`,
  `IsDisjointCarrierNE`, `IsSubsetWaterfilling`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_10211

section UtilitiesAndBudgets

variable {N K : ℕ}

/-- Instantaneous per-user spectral efficiency utility
$u_n(\mathbf{p}) = \sum_{k} \log_2(1 + g_n^k p_n^k / (\sigma^2 + \sum_{m \neq n} g_m^k p_m^k))$. -/
noncomputable def macUtility (g : Fin N → Fin K → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) (n : Fin N) : ℝ :=
  ∑ k : Fin K, Real.logb 2
    (1 + g n k * p n k / (sigmaSq + ∑ m ∈ Finset.univ.erase n, g m k * p m k))

lemma macUtility_def (g : Fin N → Fin K → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) (n : Fin N) :
    macUtility g sigmaSq p n =
      ∑ k : Fin K, Real.logb 2
        (1 + g n k * p n k / (sigmaSq + ∑ m ∈ Finset.univ.erase n, g m k * p m k)) := by
  unfold macUtility; rfl

/-- Total social welfare $\sum_{n=1}^N u_n(\mathbf{p})$ in the parallel MAC game. -/
noncomputable def socialWelfare (g : Fin N → Fin K → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) : ℝ :=
  ∑ n : Fin N, macUtility g sigmaSq p n

lemma socialWelfare_def (g : Fin N → Fin K → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) :
    socialWelfare g sigmaSq p = ∑ n : Fin N, macUtility g sigmaSq p n := by
  unfold socialWelfare; rfl

/-- Power budget constraint set
$\mathcal{P}_n = \{ q \in \mathbb{R}^K_{\ge 0} : \sum_{k=1}^K q_k = \overline{P}_n \}$. -/
def powerBudgetSet (Pbar : Fin N → ℝ) (n : Fin N) : Set (Fin K → ℝ) :=
  {q | (∀ k, 0 ≤ q k) ∧ ∑ k : Fin K, q k = Pbar n}

lemma powerBudgetSet_def (Pbar : Fin N → ℝ) (n : Fin N) :
    powerBudgetSet (K := K) Pbar n = {q | (∀ k, 0 ≤ q k) ∧ ∑ k : Fin K, q k = Pbar n} := by
  unfold powerBudgetSet; rfl

@[simp, grind =]
lemma mem_powerBudgetSet_iff {Pbar : Fin N → ℝ} {n : Fin N} {q : Fin K → ℝ} :
    q ∈ powerBudgetSet Pbar n ↔ (∀ k, 0 ≤ q k) ∧ ∑ k : Fin K, q k = Pbar n := by
  rw [powerBudgetSet_def]; rfl

/-- Interference-free single-user spectral efficiency on a subset of carriers
$S \subseteq \mathrm{Fin}\,K$. -/
noncomputable def subsetUtility (g : Fin K → ℝ) (sigmaSq : ℝ) (S : Finset (Fin K))
    (q : Fin K → ℝ) : ℝ :=
  ∑ k ∈ S, Real.logb 2 (1 + g k * q k / sigmaSq)

lemma subsetUtility_def (g : Fin K → ℝ) (sigmaSq : ℝ) (S : Finset (Fin K))
    (q : Fin K → ℝ) :
    subsetUtility g sigmaSq S q = ∑ k ∈ S, Real.logb 2 (1 + g k * q k / sigmaSq) := by
  unfold subsetUtility; rfl

@[simp, grind =]
lemma subsetUtility_empty (g : Fin K → ℝ) (sigmaSq : ℝ) (q : Fin K → ℝ) :
    subsetUtility g sigmaSq ∅ q = 0 := by
  simp [subsetUtility_def]

/-- Power allocations meeting budget $P$ with nonnegative entries supported on $S$. -/
def subsetBudgetSet (P : ℝ) (S : Finset (Fin K)) : Set (Fin K → ℝ) :=
  {q | (∀ k, 0 ≤ q k) ∧ (∀ k, k ∉ S → q k = 0) ∧ ∑ k ∈ S, q k = P}

lemma subsetBudgetSet_def (P : ℝ) (S : Finset (Fin K)) :
    subsetBudgetSet P S = {q | (∀ k, 0 ≤ q k) ∧ (∀ k, k ∉ S → q k = 0) ∧ ∑ k ∈ S, q k = P} := by
  unfold subsetBudgetSet; rfl

@[simp, grind =]
lemma mem_subsetBudgetSet_iff {P : ℝ} {S : Finset (Fin K)} {q : Fin K → ℝ} :
    q ∈ subsetBudgetSet P S ↔
      (∀ k, 0 ≤ q k) ∧ (∀ k, k ∉ S → q k = 0) ∧ ∑ k ∈ S, q k = P := by
  rw [subsetBudgetSet_def]; rfl

/-- If $q \in \mathrm{subsetBudgetSet}\,(\overline{P}_n)\,S$, then
$q \in \mathrm{powerBudgetSet}\,\overline{P}\,n$. -/
theorem subsetBudgetSet_subset_powerBudgetSet {Pbar : Fin N → ℝ} {n : Fin N}
    {S : Finset (Fin K)} {q : Fin K → ℝ} (hq : q ∈ subsetBudgetSet (Pbar n) S) :
    q ∈ powerBudgetSet Pbar n := by
  rw [mem_subsetBudgetSet_iff] at hq
  rw [mem_powerBudgetSet_iff]
  refine ⟨hq.1, ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hkS ↦ hq.2.1 k hkS)]
  exact hq.2.2

/-- Nonnegativity of `macUtility` under nonnegative gains, nonnegative powers, and positive
noise. -/
theorem macUtility_nonneg {g : Fin N → Fin K → ℝ} {sigmaSq : ℝ} {p : Fin N → Fin K → ℝ}
    (hg : ∀ m k, 0 ≤ g m k) (hsigma : 0 < sigmaSq) (hp : ∀ m k, 0 ≤ p m k) (n : Fin N) :
    0 ≤ macUtility g sigmaSq p n := by
  rw [macUtility_def]
  refine Finset.sum_nonneg fun k _ ↦ Real.logb_nonneg one_lt_two ?_
  have hden : 0 < sigmaSq + ∑ m ∈ Finset.univ.erase n, g m k * p m k := by
    have hsum : 0 ≤ ∑ m ∈ Finset.univ.erase n, g m k * p m k :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (hg m k) (hp m k)
    linarith
  have hnum : 0 ≤ g n k * p n k := mul_nonneg (hg n k) (hp n k)
  linarith [div_nonneg hnum hden.le]

/-- Single-user water-filling coordinate $\max(0, 1/\lambda - (\sigma^2 + I_{-n}^k)/g_n^k)$
expressed via `Optimization.waterfillingAlloc`. -/
noncomputable def macWaterfillingStep (g : Fin N → Fin K → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) (n : Fin N) (lam : ℝ) (k : Fin K) : ℝ :=
  Optimization.waterfillingAlloc (fun _ ↦ 1)
    (fun l ↦ g n l / (sigmaSq + ∑ m ∈ Finset.univ.erase n, g m l * p m l)) lam k

lemma macWaterfillingStep_def (g : Fin N → Fin K → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) (n : Fin N) (lam : ℝ) (k : Fin K) :
    macWaterfillingStep g sigmaSq p n lam k =
      max 0 (1 / lam - (sigmaSq + ∑ m ∈ Finset.univ.erase n, g m k * p m k) / g n k) := by
  unfold macWaterfillingStep
  simp [Optimization.waterfillingAlloc_apply, one_div, inv_div]

/-- Player $n$'s allocation $p_n$ satisfies the multi-user water-filling condition against
$\mathbf{p}_{-n}$. -/
def IsMacWaterfilling (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) (n : Fin N) : Prop :=
  p n ∈ powerBudgetSet Pbar n ∧
    ∃ lam > 0, ∀ k : Fin K, p n k = macWaterfillingStep g sigmaSq p n lam k

lemma isMacWaterfilling_def (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) (n : Fin N) :
    IsMacWaterfilling g Pbar sigmaSq p n =
      (p n ∈ powerBudgetSet Pbar n ∧
        ∃ lam > 0, ∀ k : Fin K, p n k = macWaterfillingStep g sigmaSq p n lam k) := by
  unfold IsMacWaterfilling; rfl

/-- Interference-free water-filling allocation for a single user on a subset
$S \subseteq \mathrm{Fin}\,K$. -/
def IsSubsetWaterfilling (g : Fin K → ℝ) (P : ℝ) (sigmaSq : ℝ)
    (S : Finset (Fin K)) (q : Fin K → ℝ) : Prop :=
  q ∈ subsetBudgetSet P S ∧
    ∃ lam > 0, ∀ k ∈ S,
      q k = Optimization.waterfillingAlloc (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) lam k

lemma isSubsetWaterfilling_def (g : Fin K → ℝ) (P : ℝ) (sigmaSq : ℝ)
    (S : Finset (Fin K)) (q : Fin K → ℝ) :
    IsSubsetWaterfilling g P sigmaSq S q =
      (q ∈ subsetBudgetSet P S ∧
        ∃ lam > 0, ∀ k ∈ S,
          q k = Optimization.waterfillingAlloc (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) lam k) := by
  unfold IsSubsetWaterfilling; rfl

end UtilitiesAndBudgets

section EquilibriumConcepts

variable {ι : Type*} {X : ι → Type*}

/-- Multiplicative $\varepsilon$-Nash equilibrium on constrained action sets $S_i$:
every player $i$ plays $x_i \in S_i$ and satisfies $(1 + \varepsilon) u_i(x) \ge u_i(x_{-i}, y)$
for all $y \in S_i$. -/
def IsMulEpsNashEquilibriumOn [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (ε : ℝ) (x : ∀ j, X j) : Prop :=
  (∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ (1 + ε) * u i x

lemma isMulEpsNashEquilibriumOn_def [DecidableEq ι] (S : ∀ i, Set (X i))
    (u : ι → (∀ j, X j) → ℝ) (ε : ℝ) (x : ∀ j, X j) :
    IsMulEpsNashEquilibriumOn S u ε x =
      ((∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ (1 + ε) * u i x) := by
  unfold IsMulEpsNashEquilibriumOn; rfl

@[grind =]
lemma isMulEpsNashEquilibriumOn_iff [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {ε : ℝ} {x : ∀ j, X j} :
    IsMulEpsNashEquilibriumOn S u ε x ↔
      (∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, u i (Function.update x i y) ≤ (1 + ε) * u i x := by
  rw [isMulEpsNashEquilibriumOn_def]

/-- Monotonicity of `IsMulEpsNashEquilibriumOn` in $\varepsilon$ under nonnegative equilibrium
utilities. -/
theorem IsMulEpsNashEquilibriumOn.mono [DecidableEq ι] {S : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} {ε₁ ε₂ : ℝ} {x : ∀ j, X j}
    (h : IsMulEpsNashEquilibriumOn S u ε₁ x) (hu : ∀ i, 0 ≤ u i x) (hε : ε₁ ≤ ε₂) :
    IsMulEpsNashEquilibriumOn S u ε₂ x := by
  refine ⟨h.1, fun i y hy ↦ (h.2 i y hy).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (hu i)

variable {N K : ℕ}

/-- Feasible unilateral deviations for player $i$ in the disjoint-carrier water-filling game:
power allocations $q \in \mathcal{P}_i$ that place zero power on every carrier $k$ used with
positive power by any opponent $j \neq i$. -/
def disjointFeasibleSet (Pbar : Fin N → ℝ) (p : Fin N → Fin K → ℝ) (i : Fin N) :
    Set (Fin K → ℝ) :=
  {q ∈ powerBudgetSet Pbar i | ∀ k : Fin K, (∃ j ≠ i, 0 < p j k) → q k = 0}

lemma disjointFeasibleSet_def (Pbar : Fin N → ℝ) (p : Fin N → Fin K → ℝ) (i : Fin N) :
    disjointFeasibleSet Pbar p i =
      {q ∈ powerBudgetSet Pbar i | ∀ k : Fin K, (∃ j ≠ i, 0 < p j k) → q k = 0} := by
  unfold disjointFeasibleSet; rfl

@[simp, grind =]
lemma mem_disjointFeasibleSet_iff {Pbar : Fin N → ℝ} {p : Fin N → Fin K → ℝ} {i : Fin N}
    {q : Fin K → ℝ} :
    q ∈ disjointFeasibleSet Pbar p i ↔
      q ∈ powerBudgetSet Pbar i ∧ ∀ k : Fin K, (∃ j ≠ i, 0 < p j k) → q k = 0 := by
  rw [disjointFeasibleSet_def]; rfl

/-- Generalized Nash equilibrium of the disjoint-carrier water-filling game:
each player $i$ belongs to `disjointFeasibleSet Pbar p i` (pairwise disjoint positive supports)
and no unilateral deviation $q \in \mathrm{disjointFeasibleSet}\,\overline{P}\,p\,i$ improves
$u_i(\mathbf{p})$. -/
def IsDisjointCarrierNE (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) : Prop :=
  (∀ i, p i ∈ disjointFeasibleSet Pbar p i) ∧
    ∀ i, ∀ q ∈ disjointFeasibleSet Pbar p i,
      macUtility g sigmaSq (Function.update p i q) i ≤ macUtility g sigmaSq p i

lemma isDisjointCarrierNE_def (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ) (sigmaSq : ℝ)
    (p : Fin N → Fin K → ℝ) :
    IsDisjointCarrierNE g Pbar sigmaSq p =
      ((∀ i, p i ∈ disjointFeasibleSet Pbar p i) ∧
        ∀ i, ∀ q ∈ disjointFeasibleSet Pbar p i,
          macUtility g sigmaSq (Function.update p i q) i ≤ macUtility g sigmaSq p i) := by
  unfold IsDisjointCarrierNE; rfl

@[grind =]
lemma isDisjointCarrierNE_iff {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ} {sigmaSq : ℝ}
    {p : Fin N → Fin K → ℝ} :
    IsDisjointCarrierNE g Pbar sigmaSq p ↔
      (∀ i, p i ∈ disjointFeasibleSet Pbar p i) ∧
        ∀ i, ∀ q ∈ disjointFeasibleSet Pbar p i,
          macUtility g sigmaSq (Function.update p i q) i ≤ macUtility g sigmaSq p i := by
  rw [isDisjointCarrierNE_def]

end EquilibriumConcepts

end Papers.arxiv_2206_10211
