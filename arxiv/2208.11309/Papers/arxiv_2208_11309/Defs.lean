module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren Chunying, Wu Zijun, Xu Dachuan, Yang
   Xiaoguang, "$\frac{\rho}{1-\epsilon}$-approximate pure Nash equilibria algorithms for
   weighted congestion games and their runtimes", arXiv:2208.11309 (v1),
   https://arxiv.org/abs/2208.11309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.CongestionGame
public import Mathlib.Topology.Constructions
public import Papers.arxiv_2208_11309.PsiFunctions
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Polynomial

/-!
# Model Conditions, Parametric Constants, and Potential Carriers

This module defines the model assumptions G1–G5, parametric Conditions 1 and 2, coefficient and
cost extrema, $\hat{\Psi}$-game cost and potential functions, and the
Christodoulou–Gairing–Giannakopoulos–Spirakis approximate potential functions studied in Ren, Wu,
Xu, and Yang (`arXiv:2208.11309v1`).

## Source Correspondence

- `NonemptyStrategies`, `WeightCondition`, `LatencyCondition` — Model properties G1–G5
  (Section 2.1), Condition 1, and Condition 2.
- `minPosCoeff`, `maxCoeff`, `maxCoeffRatio`, `approxRatio`, `psiMu`, `approxVarpi` — parametric
  constants $a_{\min}^+$, $a_{\max}$, $A$, $\rho = \frac{2W(d+1)}{2W+d+1}$, $\mu$, and $\varpi$ in
  Sections 2–3.
- `psiResourceCost`, `psiPlayerCost`, `psiSocialCost`, `psiPotential` — Definition 2 and the
  $\hat{\Psi}$-game potential
  $\hat{\Phi}$.
- `approxEdgePotential`, `approxPotential`, `scaledApproxPotential` — Section 2.3 approximate
  potential $\Phi$ and its scaled $\rho$-approximate cost potential
  $\rho \cdot \Phi$.
- `minPsiPotential`, `minApproxPotential`, `maxPsiPlayerCost`, `maxPlayerCost` — extremal profile
  quantities $\hat{\Phi}_{\min}$, $\Phi_{\min}$, $\hat{c}_{\max}$, and $c_{\max}$ in Sections 2–3.

## Axioms & Assumptions

All declarations in this module are defined and proved under standard Lean axioms.

Source discrepancies: None in definitions; see `PsiPotentials.lean`, `ApproxPotentials.lean`,
`RefinedDynamics.lean`, and `README.md#formalization-notes` for the statement discrepancies on
`psiPotential`
normalization, `scaledApproxPotential`, and the general-case refined cost comparison.
-/

public section

namespace Papers.arxiv_2208_11309

open GameTheory

/-! ### Finite Extrema Attainment Helpers -/

private lemma finite_csInf_mem {α : Type*} [ConditionallyCompleteLinearOrder α] {s : Set α}
    (hs : s.Finite) (hne : s.Nonempty) : sInf s ∈ s := by
  let t := hs.toFinset
  have ht : t.Nonempty := hs.toFinset_nonempty.mpr hne
  have hm_mem : t.min' ht ∈ s := hs.mem_toFinset.mp (Finset.min'_mem t ht)
  have heq : sInf s = t.min' ht :=
    le_antisymm (csInf_le hs.bddBelow hm_mem)
      (le_csInf hne fun x hx ↦ Finset.min'_le t x (hs.mem_toFinset.mpr hx))
  exact heq.symm ▸ hm_mem

private lemma finite_csSup_mem {α : Type*} [ConditionallyCompleteLinearOrder α] {s : Set α}
    (hs : s.Finite) (hne : s.Nonempty) : sSup s ∈ s := by
  let t := hs.toFinset
  have ht : t.Nonempty := hs.toFinset_nonempty.mpr hne
  have hm_mem : t.max' ht ∈ s := hs.mem_toFinset.mp (Finset.max'_mem t ht)
  have heq : sSup s = t.max' ht :=
    le_antisymm (csSup_le hne fun x hx ↦ Finset.le_max' t x (hs.mem_toFinset.mpr hx))
      (le_csSup hs.bddAbove hm_mem)
  exact heq.symm ▸ hm_mem

private lemma continuousOn_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {u : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) u) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuousOn_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Model Assumptions G3–G5 and Parametric Conditions 1–2 -/

section ModelAndConditions

variable {ι E : Type*}

/-- Feasible strategy condition on a weighted congestion game `G`: each player possesses at least
one feasible strategy, and every feasible strategy is a nonempty finite subset of resources. -/
def NonemptyStrategies (G : WeightedCongestionGame ι E) : Prop :=
  (∀ u : ι, (G.strategies u).Nonempty) ∧ ∀ u : ι, ∀ s ∈ G.strategies u, s.Nonempty

/-- Definitional unfolding of `NonemptyStrategies`. -/
theorem nonemptyStrategies_def (G : WeightedCongestionGame ι E) :
    NonemptyStrategies G =
      ((∀ u : ι, (G.strategies u).Nonempty) ∧ ∀ u : ι, ∀ s ∈ G.strategies u, s.Nonempty) := by
  rfl

/-- Logical characterization of `NonemptyStrategies`. -/
@[simp, grind =]
theorem nonemptyStrategies_iff {G : WeightedCongestionGame ι E} :
    NonemptyStrategies G ↔
      (∀ u : ι, (G.strategies u).Nonempty) ∧ ∀ u : ι, ∀ s ∈ G.strategies u, s.Nonempty := by
  rfl

/-- Every player's strategy set is nonempty under `NonemptyStrategies`. -/
theorem NonemptyStrategies.strategies_nonempty {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) (u : ι) : (G.strategies u).Nonempty :=
  hS.1 u

/-- Every feasible strategy of player `u` is a nonempty resource subset under
`NonemptyStrategies`. -/
theorem NonemptyStrategies.strategy_nonempty {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) {u : ι} {s : Finset E} (hs : s ∈ G.strategies u) : s.Nonempty :=
  hS.2 u s hs

/-- The cartesian product of feasible strategy sets is nonempty under `NonemptyStrategies`. -/
theorem NonemptyStrategies.profiles_nonempty {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) : (Set.pi Set.univ G.strategies).Nonempty :=
  ⟨fun u ↦ (hS.1 u).choose, fun u _ ↦ (hS.1 u).choose_spec⟩

/-- Over finite player and resource sets, the set of feasible strategy profiles is finite. -/
theorem profiles_finite [Finite ι] [Finite E] (G : WeightedCongestionGame ι E) :
    (Set.pi Set.univ G.strategies).Finite := by
  cases nonempty_fintype ι
  cases nonempty_fintype E
  exact Set.toFinite _

/-- Bounded player-weight condition: `1 ≤ W` and every player's demand weight lies in `[1, W]`. -/
def WeightCondition (G : WeightedCongestionGame ι E) (W : ℝ) : Prop :=
  1 ≤ W ∧ ∀ u : ι, 1 ≤ G.weight u ∧ G.weight u ≤ W

/-- Definitional unfolding of `WeightCondition`. -/
theorem weightCondition_def (G : WeightedCongestionGame ι E) (W : ℝ) :
    WeightCondition G W = (1 ≤ W ∧ ∀ u : ι, 1 ≤ G.weight u ∧ G.weight u ≤ W) := by
  rfl

/-- Logical characterization of `WeightCondition`. -/
@[simp, grind =]
theorem weightCondition_iff {G : WeightedCongestionGame ι E} {W : ℝ} :
    WeightCondition G W ↔ 1 ≤ W ∧ ∀ u : ι, 1 ≤ G.weight u ∧ G.weight u ≤ W := by
  rfl

/-- Upper bound `1 ≤ W` extracted from `WeightCondition`. -/
theorem WeightCondition.one_le_upper {G : WeightedCongestionGame ι E} {W : ℝ}
    (hw : WeightCondition G W) : 1 ≤ W :=
  hw.1

/-- Lower bound `1 ≤ G.weight u` extracted from `WeightCondition`. -/
theorem WeightCondition.one_le_weight {G : WeightedCongestionGame ι E} {W : ℝ}
    (hw : WeightCondition G W) (u : ι) : 1 ≤ G.weight u :=
  (hw.2 u).1

/-- Upper bound `G.weight u ≤ W` extracted from `WeightCondition`. -/
theorem WeightCondition.weight_le {G : WeightedCongestionGame ι E} {W : ℝ}
    (hw : WeightCondition G W) (u : ι) : G.weight u ≤ W :=
  (hw.2 u).2

/-- Strict positivity `0 < G.weight u` under `WeightCondition`. -/
theorem WeightCondition.weight_pos {G : WeightedCongestionGame ι E} {W : ℝ}
    (hw : WeightCondition G W) (u : ι) : 0 < G.weight u :=
  zero_lt_one.trans_le (hw.one_le_weight u)

/-- Nonnegativity `0 ≤ G.weight u` under `WeightCondition`. -/
theorem WeightCondition.weight_nonneg {G : WeightedCongestionGame ι E} {W : ℝ}
    (hw : WeightCondition G W) (u : ι) : 0 ≤ G.weight u :=
  (hw.weight_pos u).le

/-- Polynomial resource-latency condition of degree `d ≥ 1` with nonnegative coefficients `a e k`,
strictly positive coefficient sum on every resource, and positive-coefficient ratio bound `A > 0`.
-/
def LatencyCondition (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (A : ℝ) : Prop :=
  1 ≤ d ∧ 0 < A ∧
    (∀ e : E, ∀ x : ℝ, 0 ≤ x → G.latency e x = ∑ k ∈ Finset.range (d + 1), a e k * x ^ k) ∧
    (∀ e : E, ∀ k ∈ Finset.range (d + 1), 0 ≤ a e k) ∧
    (∀ e : E, 0 < ∑ k ∈ Finset.range (d + 1), a e k) ∧
    ∀ e e' : E, ∀ k ∈ Finset.range (d + 1), ∀ k' ∈ Finset.range (d + 1),
      0 < a e k → a e' k' / a e k ≤ A

/-- Definitional unfolding of `LatencyCondition`. -/
theorem latencyCondition_def (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) (A : ℝ) :
    LatencyCondition G d a A =
      (1 ≤ d ∧ 0 < A ∧
        (∀ e : E, ∀ x : ℝ, 0 ≤ x → G.latency e x = ∑ k ∈ Finset.range (d + 1), a e k * x ^ k) ∧
        (∀ e : E, ∀ k ∈ Finset.range (d + 1), 0 ≤ a e k) ∧
        (∀ e : E, 0 < ∑ k ∈ Finset.range (d + 1), a e k) ∧
        ∀ e e' : E, ∀ k ∈ Finset.range (d + 1), ∀ k' ∈ Finset.range (d + 1),
          0 < a e k → a e' k' / a e k ≤ A) := by
  rfl

/-- Logical characterization of `LatencyCondition`. -/
@[simp, grind =]
theorem latencyCondition_iff {G : WeightedCongestionGame ι E} {d : ℕ} {a : E → ℕ → ℝ} {A : ℝ} :
    LatencyCondition G d a A ↔
      1 ≤ d ∧ 0 < A ∧
        (∀ e : E, ∀ x : ℝ, 0 ≤ x → G.latency e x = ∑ k ∈ Finset.range (d + 1), a e k * x ^ k) ∧
        (∀ e : E, ∀ k ∈ Finset.range (d + 1), 0 ≤ a e k) ∧
        (∀ e : E, 0 < ∑ k ∈ Finset.range (d + 1), a e k) ∧
        ∀ e e' : E, ∀ k ∈ Finset.range (d + 1), ∀ k' ∈ Finset.range (d + 1),
          0 < a e k → a e' k' / a e k ≤ A := by
  rfl

/-- Degree lower bound `1 ≤ d` extracted from `LatencyCondition`. -/
theorem LatencyCondition.one_le_deg {G : WeightedCongestionGame ι E} {d : ℕ} {a : E → ℕ → ℝ}
    {A : ℝ} (hL : LatencyCondition G d a A) : 1 ≤ d :=
  hL.1

/-- Ratio-bound positivity `0 < A` extracted from `LatencyCondition`. -/
theorem LatencyCondition.ratio_pos {G : WeightedCongestionGame ι E} {d : ℕ} {a : E → ℕ → ℝ}
    {A : ℝ} (hL : LatencyCondition G d a A) : 0 < A :=
  hL.2.1

/-- Polynomial representation of `G.latency e x` on `[0, ∞)` under `LatencyCondition`. -/
theorem LatencyCondition.latency_eq {G : WeightedCongestionGame ι E} {d : ℕ} {a : E → ℕ → ℝ}
    {A : ℝ} (hL : LatencyCondition G d a A) (e : E) {x : ℝ} (hx : 0 ≤ x) :
    G.latency e x = ∑ k ∈ Finset.range (d + 1), a e k * x ^ k :=
  hL.2.2.1 e x hx

/-- Coefficient nonnegativity `0 ≤ a e k` for `k ≤ d` under `LatencyCondition`. -/
theorem LatencyCondition.coeff_nonneg {G : WeightedCongestionGame ι E} {d : ℕ} {a : E → ℕ → ℝ}
    {A : ℝ} (hL : LatencyCondition G d a A) (e : E) {k : ℕ} (hk : k ∈ Finset.range (d + 1)) :
    0 ≤ a e k :=
  hL.2.2.2.1 e k hk

/-- Positive coefficient sum `0 < ∑ k ∈ range (d + 1), a e k` under `LatencyCondition`. -/
theorem LatencyCondition.sum_coeff_pos {G : WeightedCongestionGame ι E} {d : ℕ} {a : E → ℕ → ℝ}
    {A : ℝ} (hL : LatencyCondition G d a A) (e : E) :
    0 < ∑ k ∈ Finset.range (d + 1), a e k :=
  hL.2.2.2.2.1 e

/-- Every resource possesses at least one strictly positive polynomial coefficient `a e k > 0`
with `k ∈ Finset.range (d + 1)`. -/
theorem LatencyCondition.exists_pos_coeff {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {A : ℝ} (hL : LatencyCondition G d a A) (e : E) :
    ∃ k ∈ Finset.range (d + 1), 0 < a e k := by
  by_contra! hle
  have hzero : ∑ k ∈ Finset.range (d + 1), a e k ≤ 0 :=
    Finset.sum_nonpos hle
  linarith [hL.sum_coeff_pos e]

/-- Pairwise multiplicative bound `a e' k' ≤ A * a e k` whenever `0 < a e k`. -/
theorem LatencyCondition.coeff_le_mul_of_pos {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {A : ℝ} (hL : LatencyCondition G d a A) {e e' : E} {k k' : ℕ}
    (hk : k ∈ Finset.range (d + 1)) (hk' : k' ∈ Finset.range (d + 1)) (hpos : 0 < a e k) :
    a e' k' ≤ A * a e k :=
  (div_le_iff₀ hpos).mp (hL.2.2.2.2.2 e e' k hk k' hk' hpos)

/-- On any nonempty resource set, `LatencyCondition` implies `1 ≤ A`. -/
theorem LatencyCondition.one_le_ratio [Nonempty E] {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {A : ℝ} (hL : LatencyCondition G d a A) : 1 ≤ A := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨k₀, hk₀, hpos⟩ := hL.exists_pos_coeff e₀
  have hdiv := hL.2.2.2.2.2 e₀ e₀ k₀ hk₀ k₀ hk₀ hpos
  rwa [div_self hpos.ne'] at hdiv

/-- Resource latencies are nonnegative on `[0, ∞)` under `LatencyCondition`. -/
theorem LatencyCondition.latency_nonneg {G : WeightedCongestionGame ι E} {d : ℕ} {a : E → ℕ → ℝ}
    {A : ℝ} (hL : LatencyCondition G d a A) (e : E) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ G.latency e x := by
  rw [hL.latency_eq e hx]
  exact Finset.sum_nonneg fun k hk ↦ mul_nonneg (hL.coeff_nonneg e hk) (pow_nonneg hx k)

/-- Resource latencies are nondecreasing on `[0, ∞)` under `LatencyCondition`. -/
theorem LatencyCondition.monotoneOn_latency {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {A : ℝ} (hL : LatencyCondition G d a A) (e : E) :
    MonotoneOn (G.latency e) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [hL.latency_eq e hx, hL.latency_eq e hy]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy k) (hL.coeff_nonneg e hk)

/-- Resource latencies are continuous on `[0, ∞)` under `LatencyCondition`. -/
theorem LatencyCondition.continuousOn_latency {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {A : ℝ} (hL : LatencyCondition G d a A) (e : E) :
    ContinuousOn (G.latency e) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ ∑ k ∈ Finset.range (d + 1), a e k * x ^ k) (Set.Ici 0) :=
    continuousOn_finset_sum_aux _ fun k _ ↦ continuousOn_const.mul (continuousOn_pow k)
  exact hcont.congr fun x hx ↦ hL.latency_eq e hx

end ModelAndConditions

/-! ### Coefficient Extrema and Parametric Constants -/

section ParametricConstants

variable {ι E : Type*}

/-- Minimum strictly positive polynomial coefficient
$a_{\min}^+ := \min \{a_{e,k} : e \in E,\, 0 \le k \le d,\, a_{e,k} > 0\}$. -/
noncomputable def minPosCoeff (d : ℕ) (a : E → ℕ → ℝ) : ℝ :=
  sInf {x : ℝ | ∃ e : E, ∃ k ∈ Finset.range (d + 1), x = a e k ∧ 0 < x}

/-- Definitional unfolding of `minPosCoeff`. -/
theorem minPosCoeff_def (d : ℕ) (a : E → ℕ → ℝ) :
    minPosCoeff d a = sInf {x : ℝ | ∃ e : E, ∃ k ∈ Finset.range (d + 1), x = a e k ∧ 0 < x} := by
  rfl

/-- Maximum polynomial coefficient $a_{\max} := \max_{e \in E} \max_{0 \le k \le d} a_{e,k}$. -/
noncomputable def maxCoeff (d : ℕ) (a : E → ℕ → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ e : E, ∃ k ∈ Finset.range (d + 1), x = a e k}

/-- Definitional unfolding of `maxCoeff`. -/
theorem maxCoeff_def (d : ℕ) (a : E → ℕ → ℝ) :
    maxCoeff d a = sSup {x : ℝ | ∃ e : E, ∃ k ∈ Finset.range (d + 1), x = a e k} := by
  rfl

/-- Exact maximum ratio between polynomial coefficients and positive polynomial coefficients:
$A_{\max} := \max \{a_{e,k} / a_{e',k'} : e, e' \in E,\, 0 \le k, k' \le d,\, a_{e',k'} > 0\}$. -/
noncomputable def maxCoeffRatio (d : ℕ) (a : E → ℕ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ e e' : E, ∃ k ∈ Finset.range (d + 1), ∃ k' ∈ Finset.range (d + 1),
    0 < a e' k' ∧ r = a e k / a e' k'}

/-- Definitional unfolding of `maxCoeffRatio`. -/
theorem maxCoeffRatio_def (d : ℕ) (a : E → ℕ → ℝ) :
    maxCoeffRatio d a =
      sSup {r : ℝ | ∃ e e' : E, ∃ k ∈ Finset.range (d + 1), ∃ k' ∈ Finset.range (d + 1),
        0 < a e' k' ∧ r = a e k / a e' k'} := by
  rfl

private lemma posCoeffSet_finite [Finite E] (d : ℕ) (a : E → ℕ → ℝ) :
    {x : ℝ | ∃ e : E, ∃ k ∈ Finset.range (d + 1), x = a e k ∧ 0 < x}.Finite := by
  cases nonempty_fintype E
  refine ((Set.finite_univ.prod (Finset.finite_toSet (Finset.range (d + 1)))).image
    (fun p : E × ℕ ↦ a p.1 p.2)).subset ?_
  rintro x ⟨e, k, hk, rfl, -⟩
  exact ⟨(e, k), ⟨trivial, hk⟩, rfl⟩

private lemma coeffSet_finite [Finite E] (d : ℕ) (a : E → ℕ → ℝ) :
    {x : ℝ | ∃ e : E, ∃ k ∈ Finset.range (d + 1), x = a e k}.Finite := by
  cases nonempty_fintype E
  refine ((Set.finite_univ.prod (Finset.finite_toSet (Finset.range (d + 1)))).image
    (fun p : E × ℕ ↦ a p.1 p.2)).subset ?_
  rintro x ⟨e, k, hk, rfl⟩
  exact ⟨(e, k), ⟨trivial, hk⟩, rfl⟩

/-- Attainment of `minPosCoeff d a` at a resource `e` and degree `k ≤ d` with `0 < a e k`. -/
theorem exists_eq_minPosCoeff [Finite E] [Nonempty E] {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {A : ℝ} (hL : LatencyCondition G d a A) :
    ∃ e : E, ∃ k ∈ Finset.range (d + 1), minPosCoeff d a = a e k ∧ 0 < a e k := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨k₀, hk₀, hpos₀⟩ := hL.exists_pos_coeff e₀
  have hne : {x : ℝ | ∃ e : E, ∃ k ∈ Finset.range (d + 1), x = a e k ∧ 0 < x}.Nonempty :=
    ⟨a e₀ k₀, e₀, k₀, hk₀, rfl, hpos₀⟩
  obtain ⟨e, k, hk, heq, hpos⟩ := finite_csInf_mem (posCoeffSet_finite d a) hne
  exact ⟨e, k, hk, heq, heq ▸ hpos⟩

/-- Strict positivity `0 < minPosCoeff d a` under `LatencyCondition`. -/
theorem minPosCoeff_pos [Finite E] [Nonempty E] {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {A : ℝ} (hL : LatencyCondition G d a A) : 0 < minPosCoeff d a := by
  obtain ⟨e, k, -, heq, hpos⟩ := exists_eq_minPosCoeff hL
  exact heq.symm ▸ hpos

/-- `minPosCoeff d a` lower-bounds every strictly positive polynomial coefficient `a e k`. -/
theorem minPosCoeff_le_of_pos [Finite E] (d : ℕ) (a : E → ℕ → ℝ) {e : E} {k : ℕ}
    (hk : k ∈ Finset.range (d + 1)) (hpos : 0 < a e k) :
    minPosCoeff d a ≤ a e k :=
  csInf_le (posCoeffSet_finite d a).bddBelow ⟨e, k, hk, rfl, hpos⟩

/-- Attainment of `maxCoeff d a` at some resource `e` and degree `k ≤ d`. -/
theorem exists_eq_maxCoeff [Finite E] [Nonempty E] (d : ℕ) (a : E → ℕ → ℝ) :
    ∃ e : E, ∃ k ∈ Finset.range (d + 1), maxCoeff d a = a e k := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hne : {x : ℝ | ∃ e : E, ∃ k ∈ Finset.range (d + 1), x = a e k}.Nonempty :=
    ⟨a e₀ 0, e₀, 0, Finset.mem_range.mpr (Nat.zero_lt_succ d), rfl⟩
  exact finite_csSup_mem (coeffSet_finite d a) hne

/-- `maxCoeff d a` upper-bounds every polynomial coefficient `a e k` for `k ≤ d`. -/
theorem le_maxCoeff [Finite E] (d : ℕ) (a : E → ℕ → ℝ) (e : E) {k : ℕ}
    (hk : k ∈ Finset.range (d + 1)) : a e k ≤ maxCoeff d a :=
  le_csSup (coeffSet_finite d a).bddAbove ⟨e, k, hk, rfl⟩

/-- `minPosCoeff d a ≤ maxCoeff d a` under `LatencyCondition`. -/
theorem minPosCoeff_le_maxCoeff [Finite E] [Nonempty E] {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {A : ℝ} (hL : LatencyCondition G d a A) :
    minPosCoeff d a ≤ maxCoeff d a := by
  obtain ⟨e, k, hk, heq, -⟩ := exists_eq_minPosCoeff hL
  exact heq ▸ le_maxCoeff d a e hk

/-- Strict positivity `0 < maxCoeff d a` under `LatencyCondition`. -/
theorem maxCoeff_pos [Finite E] [Nonempty E] {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {A : ℝ} (hL : LatencyCondition G d a A) : 0 < maxCoeff d a :=
  (minPosCoeff_pos hL).trans_le (minPosCoeff_le_maxCoeff hL)

/-- Under `LatencyCondition`, `maxCoeffRatio d a = maxCoeff d a / minPosCoeff d a`. -/
theorem maxCoeffRatio_eq_div [Finite E] [Nonempty E] {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {A : ℝ} (hL : LatencyCondition G d a A) :
    maxCoeffRatio d a = maxCoeff d a / minPosCoeff d a := by
  cases nonempty_fintype E
  let S := {r : ℝ | ∃ e e' : E, ∃ k ∈ Finset.range (d + 1), ∃ k' ∈ Finset.range (d + 1),
    0 < a e' k' ∧ r = a e k / a e' k'}
  have hfin : S.Finite := by
    refine (((Set.finite_univ.prod Set.finite_univ).prod
      ((Finset.finite_toSet (Finset.range (d + 1))).prod
        (Finset.finite_toSet (Finset.range (d + 1))))).image
      (fun p : (E × E) × (ℕ × ℕ) ↦ a p.1.1 p.2.1 / a p.1.2 p.2.2)).subset ?_
    rintro r ⟨e, e', k, hk, k', hk', -, rfl⟩
    exact ⟨((e, e'), (k, k')), ⟨⟨trivial, trivial⟩, ⟨hk, hk'⟩⟩, rfl⟩
  obtain ⟨e_max, k_max, hk_max, hmax⟩ := exists_eq_maxCoeff d a
  obtain ⟨e_min, k_min, hk_min, hmin, hmin_pos⟩ := exists_eq_minPosCoeff hL
  have hmem : maxCoeff d a / minPosCoeff d a ∈ S :=
    ⟨e_max, e_min, k_max, hk_max, k_min, hk_min, hmin_pos, by rw [hmax, hmin]⟩
  refine le_antisymm ?_ (le_csSup hfin.bddAbove hmem)
  refine csSup_le ⟨_, hmem⟩ ?_
  rintro r ⟨e, e', k, hk, k', hk', hpos, rfl⟩
  have hnum : a e k ≤ maxCoeff d a := le_maxCoeff d a e hk
  have hden : minPosCoeff d a ≤ a e' k' := minPosCoeff_le_of_pos d a hk' hpos
  exact div_le_div₀ (maxCoeff_pos hL).le hnum (minPosCoeff_pos hL) hden

/-- Under `LatencyCondition`, `1 ≤ maxCoeffRatio d a` and `maxCoeffRatio d a ≤ A`. -/
theorem maxCoeffRatio_bounds [Finite E] [Nonempty E] {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {A : ℝ} (hL : LatencyCondition G d a A) :
    1 ≤ maxCoeffRatio d a ∧ maxCoeffRatio d a ≤ A := by
  rw [maxCoeffRatio_eq_div hL]
  have hmin_pos : 0 < minPosCoeff d a := minPosCoeff_pos hL
  refine ⟨(one_le_div hmin_pos).mpr (minPosCoeff_le_maxCoeff hL), ?_⟩
  obtain ⟨e_max, k_max, hk_max, hmax⟩ := exists_eq_maxCoeff d a
  obtain ⟨e_min, k_min, hk_min, hmin, hmin_pos'⟩ := exists_eq_minPosCoeff hL
  rw [hmax, hmin]
  exact hL.2.2.2.2.2 e_min e_max k_min hk_min k_max hk_max hmin_pos'

/-- Replacing an arbitrary valid ratio bound `A` by the sharp maximum ratio `maxCoeffRatio d a`
preserves `LatencyCondition`. -/
theorem LatencyCondition.with_maxCoeffRatio [Finite E] [Nonempty E]
    {G : WeightedCongestionGame ι E} {d : ℕ} {a : E → ℕ → ℝ} {A : ℝ}
    (hL : LatencyCondition G d a A) : LatencyCondition G d a (maxCoeffRatio d a) := by
  have h1 : 1 ≤ maxCoeffRatio d a := (maxCoeffRatio_bounds hL).1
  refine ⟨hL.1, zero_lt_one.trans_le h1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, ?_⟩
  intro e e' k hk k' hk' hpos
  rw [maxCoeffRatio_eq_div hL]
  exact div_le_div₀ (maxCoeff_pos hL).le (le_maxCoeff d a e' hk') (minPosCoeff_pos hL)
    (minPosCoeff_le_of_pos d a hk hpos)

/-- Approximation ratio $\rho(W, d) := \frac{2 W (d + 1)}{2 W + d + 1}$ for degree-$d$ polynomial
weighted congestion games with maximum player weight $W$. -/
noncomputable def approxRatio (W : ℝ) (d : ℕ) : ℝ :=
  (2 * W * ((d : ℝ) + 1)) / (2 * W + (d : ℝ) + 1)

/-- Definitional unfolding of `approxRatio`. -/
theorem approxRatio_def (W : ℝ) (d : ℕ) :
    approxRatio W d = (2 * W * ((d : ℝ) + 1)) / (2 * W + (d : ℝ) + 1) := by
  rfl

/-- For `1 ≤ W` and `1 ≤ d`, `1 ≤ approxRatio W d` and `approxRatio W d ≤ d + 1`. -/
theorem approxRatio_bounds {W : ℝ} (hW : 1 ≤ W) {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ approxRatio W d ∧ approxRatio W d ≤ (d : ℝ) + 1 := by
  rw [approxRatio_def]
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < 2 * W + (d : ℝ) + 1 := by linarith
  constructor
  · rw [one_le_div hden]
    nlinarith
  · rw [div_le_iff₀ hden]
    nlinarith

/-- Strict positivity `0 < approxRatio W d` for `0 < W`. -/
theorem approxRatio_pos {W : ℝ} (hW : 0 < W) (d : ℕ) : 0 < approxRatio W d := by
  rw [approxRatio_def]
  positivity

/-- Reciprocal decomposition `(approxRatio W d)⁻¹ = 1 / (d + 1) + 1 / (2 * W)` for `0 < W`. -/
theorem inv_approxRatio {W : ℝ} (hW : 0 < W) (d : ℕ) :
    (approxRatio W d)⁻¹ = 1 / ((d : ℝ) + 1) + 1 / (2 * W) := by
  rw [approxRatio_def, inv_div]
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hW2 : 2 * W ≠ 0 := by positivity
  field_simp
  ring

/-- Asymmetric $\hat{\Psi}$-dynamic parameter
$\mu := E \cdot A \cdot (1 + d)! \cdot N^d \cdot W^{d+1}$. -/
noncomputable def psiMu (N resCard d : ℕ) (A W : ℝ) : ℝ :=
  (resCard : ℝ) * A * (Nat.factorial (1 + d) : ℝ) * (N : ℝ) ^ d * W ^ (d + 1)

/-- Definitional unfolding of `psiMu`. -/
theorem psiMu_def (N resCard d : ℕ) (A W : ℝ) :
    psiMu N resCard d A W =
      (resCard : ℝ) * A * (Nat.factorial (1 + d) : ℝ) * (N : ℝ) ^ d * W ^ (d + 1) := by
  rfl

/-- Lower bound `1 ≤ psiMu N resCard d A W` for positive counts and `1 ≤ A`, `1 ≤ W`. -/
theorem one_le_psiMu {N resCard : ℕ} (hN : 1 ≤ N) (hE : 1 ≤ resCard) (d : ℕ) {A W : ℝ}
    (hA : 1 ≤ A) (hW : 1 ≤ W) : 1 ≤ psiMu N resCard d A W := by
  rw [psiMu_def]
  have hE' : (1 : ℝ) ≤ (resCard : ℝ) := by exact_mod_cast hE
  have hN' : (1 : ℝ) ≤ (N : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hN)
  have hfac : (1 : ℝ) ≤ (Nat.factorial (1 + d) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (1 + d)
  have hW' : (1 : ℝ) ≤ W ^ (d + 1) := one_le_pow₀ hW
  calc
    (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by ring
    _ ≤ (resCard : ℝ) * A * (Nat.factorial (1 + d) : ℝ) * (N : ℝ) ^ d * W ^ (d + 1) := by
      gcongr

/-- Asymmetric refined-dynamic parameter
$\varpi := E \cdot A \cdot (1 + d) \cdot N^d \cdot W^{d+1}$. -/
noncomputable def approxVarpi (N resCard d : ℕ) (A W : ℝ) : ℝ :=
  (resCard : ℝ) * A * ((1 + d : ℕ) : ℝ) * (N : ℝ) ^ d * W ^ (d + 1)

/-- Definitional unfolding of `approxVarpi`. -/
theorem approxVarpi_def (N resCard d : ℕ) (A W : ℝ) :
    approxVarpi N resCard d A W =
      (resCard : ℝ) * A * ((1 + d : ℕ) : ℝ) * (N : ℝ) ^ d * W ^ (d + 1) := by
  rfl

/-- Lower bound `1 ≤ approxVarpi N resCard d A W` for positive counts and `1 ≤ A`, `1 ≤ W`. -/
theorem one_le_approxVarpi {N resCard : ℕ} (hN : 1 ≤ N) (hE : 1 ≤ resCard) (d : ℕ) {A W : ℝ}
    (hA : 1 ≤ A) (hW : 1 ≤ W) : 1 ≤ approxVarpi N resCard d A W := by
  rw [approxVarpi_def]
  have hE' : (1 : ℝ) ≤ (resCard : ℝ) := by exact_mod_cast hE
  have hN' : (1 : ℝ) ≤ (N : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hN)
  have hd' : (1 : ℝ) ≤ ((1 + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 1 d
  have hW' : (1 : ℝ) ≤ W ^ (d + 1) := one_le_pow₀ hW
  calc
    (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by ring
    _ ≤ (resCard : ℝ) * A * ((1 + d : ℕ) : ℝ) * (N : ℝ) ^ d * W ^ (d + 1) := by
      gcongr

end ParametricConstants

/-! ### $\hat{\Psi}$-Game Costs, Potentials, and Profile Extrema -/

section CostsAndPotentials

variable {ι E : Type*}

/-- Resource latency $\hat{c}_e(S) := \sum_{k=0}^d a_{e,k} \hat{\Psi}_k(U_e(S))$ in the
$\hat{\Psi}$-game $\hat{\Gamma}$. -/
noncomputable def psiResourceCost [Fintype ι] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) (S : ι → Finset E) (e : E) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), a e k * psiFunc k (G.userWeights S e)

/-- Pointwise evaluation of `psiResourceCost`. -/
@[simp, grind =]
theorem psiResourceCost_apply [Fintype ι] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) (S : ι → Finset E) (e : E) :
    psiResourceCost G d a S e =
      ∑ k ∈ Finset.range (d + 1), a e k * psiFunc k (G.userWeights S e) := by
  rfl

/-- Player cost $\hat{c}_u(S) := w_u \sum_{e \in S_u} \hat{c}_e(S)$ in the $\hat{\Psi}$-game
$\hat{\Gamma}$. -/
noncomputable def psiPlayerCost [Fintype ι] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) (u : ι) (S : ι → Finset E) : ℝ :=
  G.weight u * ∑ e ∈ S u, psiResourceCost G d a S e

/-- Definitional unfolding of `psiPlayerCost`. -/
theorem psiPlayerCost_def [Fintype ι] (G : WeightedCongestionGame ι E) (d : ℕ) (a : E → ℕ → ℝ) :
    psiPlayerCost G d a = fun u S ↦ G.weight u * ∑ e ∈ S u, psiResourceCost G d a S e := by
  rfl

/-- Pointwise evaluation of `psiPlayerCost`. -/
@[simp, grind =]
theorem psiPlayerCost_apply [Fintype ι] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) (u : ι) (S : ι → Finset E) :
    psiPlayerCost G d a u S = G.weight u * ∑ e ∈ S u, psiResourceCost G d a S e := by
  rfl

/-- Total social cost $\hat{C}(S) := \sum_{u \in \iota} \hat{c}_u(S)$ in the $\hat{\Psi}$-game
$\hat{\Gamma}$. -/
noncomputable def psiSocialCost [Fintype ι] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) (S : ι → Finset E) : ℝ :=
  ∑ u : ι, psiPlayerCost G d a u S

/-- Pointwise evaluation of `psiSocialCost`. -/
@[simp, grind =]
theorem psiSocialCost_apply [Fintype ι] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) (S : ι → Finset E) :
    psiSocialCost G d a S = ∑ u : ι, psiPlayerCost G d a u S := by
  rfl

/-- Caragiannis–Fanelli–Gravin–Skopalik exact potential function
$\hat{\Phi}(S) := \sum_{e \in E} \sum_{k=0}^d \frac{a_{e,k}}{k+1} \hat{\Psi}_{k+1}(U_e(S))$ of the
$\hat{\Psi}$-game $\hat{\Gamma}$. -/
noncomputable def psiPotential [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) (S : ι → Finset E) : ℝ :=
  ∑ e : E, ∑ k ∈ Finset.range (d + 1),
    (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S e)

/-- Definitional unfolding of `psiPotential`. -/
theorem psiPotential_def [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) :
    psiPotential G d a = fun S ↦
      ∑ e : E, ∑ k ∈ Finset.range (d + 1),
        (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S e) := by
  rfl

/-- Pointwise evaluation of `psiPotential`. -/
@[simp, grind =]
theorem psiPotential_apply [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) (S : ι → Finset E) :
    psiPotential G d a S =
      ∑ e : E, ∑ k ∈ Finset.range (d + 1),
        (a e k / ((k : ℝ) + 1)) * psiFunc (k + 1) (G.userWeights S e) := by
  rfl

/-- Per-resource polynomial approximate potential contribution
$\Psi_e(x) := a_{e,0} x + \sum_{k=1}^d a_{e,k} \left(\frac{x^{k+1}}{k+1} + \frac{x^k}{2}\right)$.
-/
noncomputable def approxEdgePotential (d : ℕ) (a : E → ℕ → ℝ) (e : E) (x : ℝ) : ℝ :=
  a e 0 * x + ∑ k ∈ Finset.Icc 1 d, a e k * (x ^ (k + 1) / ((k : ℝ) + 1) + x ^ k / 2)

/-- Pointwise evaluation of `approxEdgePotential`. -/
@[simp, grind =]
theorem approxEdgePotential_apply (d : ℕ) (a : E → ℕ → ℝ) (e : E) (x : ℝ) :
    approxEdgePotential d a e x =
      a e 0 * x + ∑ k ∈ Finset.Icc 1 d, a e k * (x ^ (k + 1) / ((k : ℝ) + 1) + x ^ k / 2) := by
  rfl

/-- Unscaled Christodoulou–Gairing–Giannakopoulos–Spirakis function
$\Phi(S) := \sum_{e \in E} \Psi_e(\mathrm{load}_S(e))$. -/
noncomputable def approxPotential [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) (S : ι → Finset E) : ℝ :=
  ∑ e : E, approxEdgePotential d a e (G.load S e)

/-- Definitional unfolding of `approxPotential`. -/
theorem approxPotential_def [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) :
    approxPotential G d a = fun S ↦ ∑ e : E, approxEdgePotential d a e (G.load S e) := by
  rfl

/-- Pointwise evaluation of `approxPotential`. -/
@[simp, grind =]
theorem approxPotential_apply [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) (S : ι → Finset E) :
    approxPotential G d a S = ∑ e : E, approxEdgePotential d a e (G.load S e) := by
  rfl

/-- Scaled $\rho$-approximate cost potential $\tilde{\Phi}(S) := \rho(W, d) \cdot \Phi(S)$
satisfying $c_u(S) - \rho c_u(s'_u, S_{-u}) \le \tilde{\Phi}(S) - \tilde{\Phi}(s'_u, S_{-u})$. -/
noncomputable def scaledApproxPotential [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E)
    (W : ℝ) (d : ℕ) (a : E → ℕ → ℝ) (S : ι → Finset E) : ℝ :=
  approxRatio W d * approxPotential G d a S

/-- Pointwise evaluation of `scaledApproxPotential`. -/
@[simp, grind =]
theorem scaledApproxPotential_apply [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E)
    (W : ℝ) (d : ℕ) (a : E → ℕ → ℝ) (S : ι → Finset E) :
    scaledApproxPotential G W d a S = approxRatio W d * approxPotential G d a S := by
  rfl

/-- Minimum $\hat{\Psi}$-potential value $\hat{\Phi}_{\min}$ over feasible strategy profiles. -/
noncomputable def minPsiPotential [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) : ℝ :=
  sInf (psiPotential G d a '' Set.pi Set.univ G.strategies)

/-- Definitional unfolding of `minPsiPotential`. -/
theorem minPsiPotential_def [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) :
    minPsiPotential G d a = sInf (psiPotential G d a '' Set.pi Set.univ G.strategies) := by
  rfl

/-- Minimum approximate potential value $\Phi_{\min}$ over feasible strategy profiles. -/
noncomputable def minApproxPotential [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E)
    (d : ℕ) (a : E → ℕ → ℝ) : ℝ :=
  sInf (approxPotential G d a '' Set.pi Set.univ G.strategies)

/-- Definitional unfolding of `minApproxPotential`. -/
theorem minApproxPotential_def [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) :
    minApproxPotential G d a = sInf (approxPotential G d a '' Set.pi Set.univ G.strategies) := by
  rfl

/-- Maximum player cost
$\hat{c}_{\max} := \max_{S \in \prod_v \Sigma_v} \max_{u \in \iota} \hat{c}_u(S)$ in the
$\hat{\Psi}$-game. -/
noncomputable def maxPsiPlayerCost [Fintype ι] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ S ∈ Set.pi Set.univ G.strategies, ∃ u : ι, x = psiPlayerCost G d a u S}

/-- Definitional unfolding of `maxPsiPlayerCost`. -/
theorem maxPsiPlayerCost_def [Fintype ι] (G : WeightedCongestionGame ι E) (d : ℕ)
    (a : E → ℕ → ℝ) :
    maxPsiPlayerCost G d a =
      sSup {x : ℝ | ∃ S ∈ Set.pi Set.univ G.strategies, ∃ u : ι, x = psiPlayerCost G d a u S} := by
  rfl

/-- Maximum player cost $c_{\max} := \max_{S \in \prod_v \Sigma_v} \max_{u \in \iota} c_u(S)$ in the
original congestion game `G`. -/
noncomputable def maxPlayerCost [Fintype ι] (G : WeightedCongestionGame ι E) : ℝ :=
  sSup {x : ℝ | ∃ S ∈ Set.pi Set.univ G.strategies, ∃ u : ι, x = G.playerCost u S}

/-- Definitional unfolding of `maxPlayerCost`. -/
theorem maxPlayerCost_def [Fintype ι] (G : WeightedCongestionGame ι E) :
    maxPlayerCost G =
      sSup {x : ℝ | ∃ S ∈ Set.pi Set.univ G.strategies, ∃ u : ι, x = G.playerCost u S} := by
  rfl

/-- `minPsiPotential` lower-bounds `psiPotential` on every feasible profile `S`. -/
theorem minPsiPotential_le [Fintype ι] [Fintype E] {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {S : ι → Finset E} (hS : S ∈ Set.pi Set.univ G.strategies) :
    minPsiPotential G d a ≤ psiPotential G d a S :=
  csInf_le ((profiles_finite G).image _).bddBelow ⟨S, hS, rfl⟩

/-- `minPsiPotential` is attained at a feasible profile under `NonemptyStrategies`. -/
theorem exists_eq_minPsiPotential [Fintype ι] [Fintype E] {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) (d : ℕ) (a : E → ℕ → ℝ) :
    ∃ S ∈ Set.pi Set.univ G.strategies, psiPotential G d a S = minPsiPotential G d a :=
  finite_csInf_mem ((profiles_finite G).image _) (hS.profiles_nonempty.image _)

/-- `minApproxPotential` lower-bounds `approxPotential` on every feasible profile `S`. -/
theorem minApproxPotential_le [Fintype ι] [Fintype E] {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {S : ι → Finset E} (hS : S ∈ Set.pi Set.univ G.strategies) :
    minApproxPotential G d a ≤ approxPotential G d a S :=
  csInf_le ((profiles_finite G).image _).bddBelow ⟨S, hS, rfl⟩

/-- `minApproxPotential` is attained at a feasible profile under `NonemptyStrategies`. -/
theorem exists_eq_minApproxPotential [Fintype ι] [Fintype E] {G : WeightedCongestionGame ι E}
    (hS : NonemptyStrategies G) (d : ℕ) (a : E → ℕ → ℝ) :
    ∃ S ∈ Set.pi Set.univ G.strategies, approxPotential G d a S = minApproxPotential G d a :=
  finite_csInf_mem ((profiles_finite G).image _) (hS.profiles_nonempty.image _)

private lemma playerCostValues_finite [Finite ι] [Finite E] (G : WeightedCongestionGame ι E)
    (c : ι → (ι → Finset E) → ℝ) :
    {x : ℝ | ∃ S ∈ Set.pi Set.univ G.strategies, ∃ u : ι, x = c u S}.Finite := by
  refine (((profiles_finite G).prod Set.finite_univ).image
    (fun p : (ι → Finset E) × ι ↦ c p.2 p.1)).subset ?_
  rintro x ⟨S, hS, u, rfl⟩
  exact ⟨(S, u), ⟨hS, trivial⟩, rfl⟩

/-- `maxPsiPlayerCost` upper-bounds `psiPlayerCost` for every feasible profile `S` and player
`u`. -/
theorem le_maxPsiPlayerCost [Fintype ι] [Finite E] {G : WeightedCongestionGame ι E} {d : ℕ}
    {a : E → ℕ → ℝ} {S : ι → Finset E} (hS : S ∈ Set.pi Set.univ G.strategies) (u : ι) :
    psiPlayerCost G d a u S ≤ maxPsiPlayerCost G d a :=
  le_csSup (playerCostValues_finite G (psiPlayerCost G d a)).bddAbove ⟨S, hS, u, rfl⟩

/-- `maxPlayerCost` upper-bounds `G.playerCost` for every feasible profile `S` and player `u`. -/
theorem le_maxPlayerCost [Fintype ι] [Finite E] {G : WeightedCongestionGame ι E}
    {S : ι → Finset E} (hS : S ∈ Set.pi Set.univ G.strategies) (u : ι) :
    G.playerCost u S ≤ maxPlayerCost G :=
  le_csSup (playerCostValues_finite G G.playerCost).bddAbove ⟨S, hS, u, rfl⟩

end CostsAndPotentials

end Papers.arxiv_2208_11309

end
