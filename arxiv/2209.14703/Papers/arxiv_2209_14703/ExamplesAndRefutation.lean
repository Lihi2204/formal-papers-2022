module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Tanmay Gupta, Sandeep S Kulkarni,
   "Fully Lattice Linear Algorithms", arXiv:2209.14703v1, https://arxiv.org/abs/2209.14703v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.StableMatching.Basic
public import CslibFrontier.Algorithms.Lean.StableMatching.DeferredAcceptance
public import Papers.arxiv_2209_14703.LatticeLinear
public import Papers.arxiv_2209_14703.ConvergenceTime
public import Papers.arxiv_2209_14703.MinimalDominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Examples, Non-Vacuity Witnesses, and Refutation of Full Lattice Linearity of Algorithm 1

This module formalizes the examples from Sections 3–4 and the formal refutation of the
`(fully) lattice linear` conjunct of Theorem 1 (`theorem:ds-ll`, `main.tex:327-339`) and
`State-Value-DS`/`Rank-DS` monotonicity (`main.tex:309-311`) in Arya Tanmay Gupta and
Sandeep S Kulkarni, *Fully Lattice Linear Algorithms* (`arXiv:2209.14703`).

## Main contents

1. **Stable Man-Optimal Marriage Problem (Examples 1–3, `main.tex:118-256`)**:
   Built directly on `Cslib.Algorithms.Lean.StableMatching.Instance` and
   `DeferredAcceptance` from `CslibFrontier`. Proves that the stability predicate
   `smpStablePred` is lattice linear (Definition 3), that `smpForbidden` coincides with
   `Instance.Outranked` and implies `IsForbiddenNode` for `smpStablePred`, and verifies the
   3-man, 3-woman concrete instance of Example 3.
2. **Example 4 (`example:fullylatticelinear`, Figure 2, `main.tex:341-397`)**:
   Verifies that on `G₄ = K₂ ⊔ K₂`, Algorithm 1 partitions all 16 global states into the four
   `<`-lattices of Figure 2(a)–(d), proving `IsFullyLatticeLinear (mdsLTS graphG4 id)` (also
   establishing non-vacuity of `IsFullyLatticeLinear` and `FormsLtLattice`).
3. **Refutation of Theorem 1's `(fully) lattice linear` conjunct (`theorem:ds-ll`)**:
   - On `SimpleGraph.pathGraph 4` (`P₄`) with canonical identifiers `id : Fin 4 → Fin 4`
     (a finite, nonempty, connected, simple graph), Algorithm 1 reaches two distinct terminal
     minimal dominating sets `(OUT, IN, OUT, IN)` and `(IN, OUT, OUT, IN)` from
     `(IN, IN, OUT, OUT)`, refuting `HasTransitionClosedLatticePartition`,
     `IsFullyLatticeLinear`, Definition 2 `IsForbiddenNode` for `forbiddenDS`, and
     `State-Value-DS` / `Rank-DS` monotonicity.
   - On `SimpleGraph.cycleGraph 6` (`C₆`), Algorithm 1 fails `HasTransitionClosedLatticePartition`
     and `IsFullyLatticeLinear` for *every* injective identifier assignment `id : Fin 6 → ι`
     (reaching terminal minimal dominating sets of cardinalities `3` and `2` from the same
     initial state).
   - On `SimpleGraph.pathGraph 9` (`P₉`), for *every* identifier assignment, along the unique
     enabled transition (hence under central, distributed, or synchronous execution),
     `rankDS` strictly increases from `1` to `2`.
4. **Non-vacuity and tightness witness for Theorem 2 and Corollary 1** on `Fin 2 → Fin 3`.
-/

public section

namespace Papers.arxiv_2209_14703

open Cslib Cslib.Algorithms.Lean.StableMatching

section StableMarriageExamples

/-- The woman that man `m` proposes to in choice-index state `s : Fin n → Fin n`
(Example 1, `example:mom-definition`, `main.tex:118-132`). -/
@[expose] def smpProposal {n : ℕ} (I : Instance n) (s : Fin n → Fin n) (m : Fin n) : Fin n :=
  I.propPref m (s m)

/-- The literal distinct-proposal predicate `P_SMP` from Example 1 (`main.tex:123`):
no two distinct men propose to the same woman. -/
def smpPred {n : ℕ} (I : Instance n) (s : Fin n → Fin n) : Prop :=
  ∀ m m' : Fin n, m ≠ m' → smpProposal I s m ≠ smpProposal I s m'

/-- The literal forbidden-man predicate `Forbidden_SMP` from Example 1 (`main.tex:126`):
man `m` is outranked by another man `m'` proposing to the same woman. -/
def smpForbidden {n : ℕ} (I : Instance n) (s : Fin n → Fin n) (m : Fin n) : Prop :=
  ∃ m' : Fin n,
    smpProposal I s m = smpProposal I s m' ∧
    I.recvRank (smpProposal I s m) m' < I.recvRank (smpProposal I s m) m

/-- Equivalence between `smpForbidden` and `CslibFrontier`'s `Instance.Outranked` on
in-range choice-index vectors. -/
theorem smpForbidden_iff_outranked {n : ℕ} (I : Instance n) (s : Fin n → Fin n) (m : Fin n) :
    smpForbidden I s m ↔ I.Outranked (fun p ↦ (s p).val) m := by
  have htarget : ∀ p : Fin n, I.target (fun q ↦ (s q).val) p = smpProposal I s p := fun p ↦
    I.target_of_lt (s := fun q ↦ (s q).val) (p := p) (s p).isLt
  constructor
  · rintro ⟨m', heq, hlt⟩
    refine ⟨m', ?_, ?_⟩
    · rw [htarget m', htarget m]
      exact heq.symm
    · rw [htarget m]
      exact hlt
  · rintro ⟨m', heq, hlt⟩
    rw [htarget m', htarget m] at heq
    rw [htarget m] at hlt
    exact ⟨m', heq.symm, hlt⟩

/-- Full stability predicate for SMP on proposal-index states `Fin n → Fin n` (Garg 2020):
all men propose to distinct women, and every woman `w` strictly preferred by man `m` over his
current proposal is matched to a man she strictly prefers over `m`. -/
def smpStablePred {n : ℕ} (I : Instance n) (s : Fin n → Fin n) : Prop :=
  Function.Injective (smpProposal I s) ∧
    ∀ m k : Fin n, k < s m →
      ∃ m' : Fin n,
        smpProposal I s m' = I.propPref m k ∧
        I.recvRank (I.propPref m k) m' < I.recvRank (I.propPref m k) m

/-- `smpStablePred` is closed under componentwise meet (`⊓`), following the lattice structure
of stable matchings. -/
theorem smpStablePred_inf {n : ℕ} (I : Instance n) {s₁ s₂ : Fin n → Fin n}
    (h₁ : smpStablePred I s₁) (h₂ : smpStablePred I s₂) :
    smpStablePred I (s₁ ⊓ s₂) := by
  have hinj : Function.Injective (smpProposal I (s₁ ⊓ s₂)) := by
    intro m₁ m₂ heq
    by_contra hne
    change I.propPref m₁ (min (s₁ m₁) (s₂ m₁)) = I.propPref m₂ (min (s₁ m₂) (s₂ m₂)) at heq
    rcases le_total (s₁ m₁) (s₂ m₁) with h1le | h2le <;>
    rcases le_total (s₁ m₂) (s₂ m₂) with h1le' | h2le'
    · rw [min_eq_left h1le, min_eq_left h1le'] at heq
      exact hne (h₁.1 heq)
    · rw [min_eq_left h1le, min_eq_right h2le'] at heq
      rcases eq_or_lt_of_le h1le with h1eq | h1lt
      · rw [h1eq] at heq
        exact hne (h₂.1 heq)
      · rcases eq_or_lt_of_le h2le' with h2eq | h2lt
        · rw [h2eq] at heq
          exact hne (h₁.1 heq)
        · obtain ⟨m₂', hm₂'eq, hm₂'rk⟩ := h₂.2 m₁ (s₁ m₁) h1lt
          have hm₂'_eq_m₂ : m₂' = m₂ := h₂.1 (hm₂'eq.trans heq)
          rw [hm₂'_eq_m₂] at hm₂'rk
          obtain ⟨m₁', hm₁'eq, hm₁'rk⟩ := h₁.2 m₂ (s₂ m₂) h2lt
          have hm₁'_eq_m₁ : m₁' = m₁ := h₁.1 (hm₁'eq.trans heq.symm)
          rw [hm₁'_eq_m₁] at hm₁'rk
          rw [heq] at hm₂'rk
          exact lt_asymm hm₂'rk hm₁'rk
    · rw [min_eq_right h2le, min_eq_left h1le'] at heq
      rcases eq_or_lt_of_le h2le with h2eq | h2lt
      · rw [h2eq] at heq
        exact hne (h₁.1 heq)
      · rcases eq_or_lt_of_le h1le' with h1eq | h1lt
        · rw [h1eq] at heq
          exact hne (h₂.1 heq)
        · obtain ⟨m₁', hm₁'eq, hm₁'rk⟩ := h₁.2 m₁ (s₂ m₁) h2lt
          have hm₁'_eq_m₂ : m₁' = m₂ := h₁.1 (hm₁'eq.trans heq)
          rw [hm₁'_eq_m₂] at hm₁'rk
          obtain ⟨m₂', hm₂'eq, hm₂'rk⟩ := h₂.2 m₂ (s₁ m₂) h1lt
          have hm₂'_eq_m₁ : m₂' = m₁ := h₂.1 (hm₂'eq.trans heq.symm)
          rw [hm₂'_eq_m₁] at hm₂'rk
          rw [heq] at hm₁'rk
          exact lt_asymm hm₁'rk hm₂'rk
    · rw [min_eq_right h2le, min_eq_right h2le'] at heq
      exact hne (h₂.1 heq)
  refine ⟨hinj, fun m k hk ↦ ?_⟩
  have hk₁ : k < s₁ m := lt_of_lt_of_le hk (min_le_left _ _)
  have hk₂ : k < s₂ m := lt_of_lt_of_le hk (min_le_right _ _)
  obtain ⟨m₁, hm₁eq, hm₁rk⟩ := h₁.2 m k hk₁
  obtain ⟨m₂, hm₂eq, hm₂rk⟩ := h₂.2 m k hk₂
  obtain ⟨m', hm'eq⟩ := Finite.surjective_of_injective hinj (I.propPref m k)
  refine ⟨m', hm'eq, ?_⟩
  rcases le_total (s₁ m') (s₂ m') with hle | hle
  · have hstep : smpProposal I s₁ m' = I.propPref m k := by
      simpa only [smpProposal, Pi.inf_apply, min_eq_left hle] using hm'eq
    have : m' = m₁ := h₁.1 (hstep.trans hm₁eq.symm)
    simpa only [this] using hm₁rk
  · have hstep : smpProposal I s₂ m' = I.propPref m k := by
      simpa only [smpProposal, Pi.inf_apply, min_eq_right hle] using hm'eq
    have : m' = m₂ := h₂.1 (hstep.trans hm₂eq.symm)
    simpa only [this] using hm₂rk

/-- **Example 1** (`example:mom-definition`): for any positive `n`, the SMP stability predicate
`smpStablePred I` is a lattice linear predicate (Definition 3). -/
theorem smpStablePred_isLatticeLinear {n : ℕ} [NeZero n] (I : Instance n) :
    IsLatticeLinearPred (smpStablePred I) :=
  isLatticeLinearPred_of_inf_closed fun _ _ h₁ h₂ ↦ smpStablePred_inf I h₁ h₂

/-- Every man `m` satisfying `smpForbidden I s m` (`main.tex:126`) is a forbidden node
(Definition 2) with respect to `smpStablePred I`. -/
theorem smpForbidden_implies_isForbiddenNode {n : ℕ} (I : Instance n)
    {s : Fin n → Fin n} {m : Fin n} (hforb : smpForbidden I s m) :
    IsForbiddenNode (smpStablePred I) m s := by
  obtain ⟨m', heq, hlt⟩ := hforb
  have hne : m' ≠ m := by
    rintro rfl
    exact lt_irrefl _ hlt
  rw [isForbiddenNode_iff]
  refine ⟨?_, ?_⟩
  · intro hst
    exact hne (hst.1 heq.symm)
  · intro s' hlt' hsm hst'
    have hle' : s m' ≤ s' m' := (le_of_lt hlt') m'
    rcases eq_or_lt_of_le hle' with hmeq | hmlt
    · have hprop : smpProposal I s' m' = smpProposal I s' m := by
        simp only [smpProposal, ← hmeq, hsm]
        exact heq.symm
      exact hne (hst'.1 hprop)
    · obtain ⟨m'', hm''eq, hm''rk⟩ := hst'.2 m' (s m') hmlt
      have hm_prop : smpProposal I s' m = I.propPref m' (s m') := by
        simp only [smpProposal, hsm]
        exact heq
      have hm''_eq_m : m'' = m := hst'.1 (hm''eq.trans hm_prop.symm)
      rw [hm''_eq_m] at hm''rk
      have heq' : I.propPref m' (s m') = smpProposal I s m := heq.symm
      rw [heq'] at hm''rk
      exact lt_asymm hlt hm''rk

/-- The 3-man, 3-woman SMP instance from Example 3 (`main.tex:251-256`):
men `M = (A=0, J=1, T=2)`, women `W = (K=0, Z=1, M=2)`, with
`A = (Z, K, M)`, `J = (Z, K, M)`, `T = (K, M, Z)` and
`K = (J, T, A)`, `Z = (A, J, T)`, `M = (T, J, A)`. -/
def smpExampleInstance : Instance 3 where
  propPref
    | 0 => permOfInjective (fun | 0 => 1 | 1 => 0 | 2 => 2)
    | 1 => permOfInjective (fun | 0 => 1 | 1 => 0 | 2 => 2)
    | 2 => permOfInjective (fun | 0 => 0 | 1 => 2 | 2 => 1)
  recvPref
    | 0 => permOfInjective (fun | 0 => 1 | 1 => 2 | 2 => 0)
    | 1 => permOfInjective (fun | 0 => 0 | 1 => 1 | 2 => 2)
    | 2 => permOfInjective (fun | 0 => 2 | 1 => 1 | 2 => 0)

/-- **Example 3 (`main.tex:252`)**: starting from `(1, 1, 1)` (0-based `(0, 0, 0)`), deferred
acceptance terminates at `(1, 2, 2)` (0-based `(0, 1, 1)`), yielding the man-optimal stable
matching `A ↦ Z, J ↦ K, T ↦ M`. -/
theorem smpExample_optimal_state :
    (∀ p : Fin 3, smpExampleInstance.finalState p = (fun | 0 => 0 | 1 => 1 | 2 => 1) p) ∧
    smpExampleInstance.IsProposerOptimal smpExampleInstance.deferredAcceptance := by
  refine ⟨?_, smpExampleInstance.isProposerOptimal_deferredAcceptance⟩
  intro p
  fin_cases p <;> decide

/-- **Example 3 (`main.tex:254`)**: starting from `(3, 1, 2)` (0-based `(2, 0, 1)`), man `A`
(index `0`) is forbidden and already at his last choice (`2`), so no solution is reached. -/
theorem smpExample_exhausted_312 :
    let s : Fin 3 → Fin 3 := fun | 0 => 2 | 1 => 0 | 2 => 1
    smpForbidden smpExampleInstance s 0 ∧ s 0 = 2 := by
  refine ⟨⟨2, ?_, ?_⟩, rfl⟩ <;> decide

/-- **Example 3 (`main.tex:253` formalization note)**: in choice-index coordinates, state
`(1, 2, 3)` (0-based `(0, 1, 2)`) assigns `A ↦ Z`, `J ↦ K`, `T ↦ Z`, so man `T` (index `2`)
is forbidden at his last choice (`2`); whereas `(2, 1, 2)` (corresponding to woman-ID vector
`(K, Z, M) = (1, 2, 3)`) satisfies `smpPred` with no forbidden man and is non-optimal
(not stable). -/
theorem smpExample_state_123_and_nonoptimal :
    let s123 : Fin 3 → Fin 3 := fun | 0 => 0 | 1 => 1 | 2 => 2
    let s212 : Fin 3 → Fin 3 := fun | 0 => 1 | 1 => 0 | 2 => 1
    (smpForbidden smpExampleInstance s123 2 ∧ s123 2 = 2) ∧
    (smpPred smpExampleInstance s212 ∧
      (∀ m, ¬ smpForbidden smpExampleInstance s212 m) ∧
      ¬ smpStablePred smpExampleInstance s212) := by
  refine ⟨⟨⟨0, by decide, by decide⟩, rfl⟩, ?_, ?_, ?_⟩
  · intro m m' hne
    fin_cases m <;> fin_cases m' <;> first | exact absurd rfl hne | decide
  · intro m ⟨m', heq, hlt⟩
    fin_cases m <;> fin_cases m' <;>
      first | exact absurd heq (by decide) | exact absurd hlt (by decide)
  · intro hst
    obtain ⟨m', hm'eq, hm'rk⟩ := hst.2 0 0 (by decide)
    fin_cases m' <;>
      first | exact absurd hm'eq (by decide) | exact absurd hm'rk (by decide)

end StableMarriageExamples

section ExampleG4

/-- The 4-vertex graph `G₄` of Example 4 (`example:fullylatticelinear`, Figure 2,
`main.tex:341-397`): `V(G₄) = {v₁, v₂, v₃, v₄}` (`Fin 4`) and
`E(G₄) = {{v₁, v₂}, {v₃, v₄}}`. -/
def graphG4 : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> simp at h1⟩

private local instance instDecGraphG4 : DecidableRel graphG4.Adj := by
  intro u v
  unfold graphG4
  exact inferInstance

/-- Standard linear order on `MDSState` with `out < in_`. -/
@[instance_reducible]
private def mdsOrderOutLtIn : LinearOrder MDSState :=
  LinearOrder.lift' MDSState.toBoolEquiv MDSState.toBoolEquiv.injective

/-- Reversed linear order on `MDSState` with `in_ < out`. -/
@[instance_reducible]
private def mdsOrderInLtOut : LinearOrder MDSState :=
  LinearOrder.lift' (fun x : MDSState ↦ !MDSState.toBoolEquiv x) (by
    intro a b h
    cases a <;> cases b <;> simp_all [MDSState.toBoolEquiv_out, MDSState.toBoolEquiv_in])

private theorem mdsOrderOutLtIn_lt_iff (a b : MDSState) :
    mdsOrderOutLtIn.lt a b ↔ a = .out ∧ b = .in_ := by
  cases a <;> cases b <;> decide

private theorem mdsOrderInLtOut_lt_iff (a b : MDSState) :
    mdsOrderInLtOut.lt a b ↔ a = .in_ ∧ b = .out := by
  cases a <;> cases b <;> decide

private theorem mdsOrderOutLtIn_le_in (a : MDSState) :
    mdsOrderOutLtIn.le a .in_ := by
  cases a <;> decide

private theorem mdsOrderInLtOut_le_out (a : MDSState) :
    mdsOrderInLtOut.le a .out := by
  cases a <;> decide

private def mkFin4State (a b c d : MDSState) : Fin 4 → MDSState
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private theorem graphG4_forbidden_iff (s : Fin 4 → MDSState) (i : Fin 4) :
    forbiddenDS graphG4 (id : Fin 4 → Fin 4) s i ↔
      (i = 1 ∧ s 1 = s 0) ∨ (i = 3 ∧ s 3 = s 2) := by
  have heq : s = mkFin4State (s 0) (s 1) (s 2) (s 3) := by
    funext k; fin_cases k <;> rfl
  rw [heq]
  generalize s 0 = a, s 1 = b, s 2 = c, s 3 = d
  cases a <;> cases b <;> cases c <;> cases d <;> fin_cases i <;> decide

@[instance_reducible]
private def g4Ord (c : MDSState × MDSState) : Fin 4 → LinearOrder MDSState
  | 0 => mdsOrderOutLtIn
  | 1 => match c.1 with | .in_ => mdsOrderInLtOut | .out => mdsOrderOutLtIn
  | 2 => mdsOrderOutLtIn
  | 3 => match c.2 with | .in_ => mdsOrderInLtOut | .out => mdsOrderOutLtIn

/-- **Example 4** (`example:fullylatticelinear`, Figure 2, `main.tex:341-397`):
On `G₄` (`E = {{v₁, v₂}, {v₃, v₄}}`) with `id(vᵢ) = i`, Algorithm 1 partitions all 16 global
states into the four 4-element `<`-lattices of Figure 2(a)–(d) (indexed by `(st.v₁, st.v₃)`),
so `mdsLTS graphG4 id` is genuinely fully lattice linear. This also establishes non-vacuity of
`IsFullyLatticeLinear` and `FormsLtLattice`. -/
theorem example_g4_isFullyLatticeLinear :
    IsFullyLatticeLinear (mdsLTS graphG4 (id : Fin 4 → Fin 4)) := by
  rw [isFullyLatticeLinear_iff]
  refine ⟨MDSState × MDSState, fun s ↦ (s 0, s 2), fun c ↦ ?_⟩
  rcases c with ⟨c0, c2⟩
  rw [formsLtLattice_iff]
  refine ⟨g4Ord (c0, c2), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- closed: only nodes 1 and 3 are ever forbidden, so (s 0, s 2) is invariant
    intro s hs i s' htr
    rw [mdsLTS_tr_iff] at htr
    have hforb := (graphG4_forbidden_iff s i).mp htr.1
    rcases hforb with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · change (s' 0, s' 2) = (c0, c2)
      rw [htr.2.2 0 (by decide), htr.2.2 2 (by decide)]
      exact hs
    · change (s' 0, s' 2) = (c0, c2)
      rw [htr.2.2 0 (by decide), htr.2.2 2 (by decide)]
      exact hs
  · -- single_step: moving node 1 or 3 strictly increases in `g4Ord`
    intro s hs i s' htr
    rw [mdsLTS_tr_iff] at htr
    have hs0 : s 0 = c0 := congrArg Prod.fst hs
    have hs2 : s 2 = c2 := congrArg Prod.snd hs
    have hforb := (graphG4_forbidden_iff s i).mp htr.1
    refine ⟨i, ?_, fun k hk ↦ (htr.2.2 k hk).symm⟩
    rcases hforb with ⟨rfl, h10⟩ | ⟨rfl, h32⟩
    · rw [htr.2.1, h10, hs0]
      cases c0 with
      | out => exact (mdsOrderOutLtIn_lt_iff _ _).mpr ⟨rfl, rfl⟩
      | in_ => exact (mdsOrderInLtOut_lt_iff _ _).mpr ⟨rfl, rfl⟩
    · rw [htr.2.1, h32, hs2]
      cases c2 with
      | out => exact (mdsOrderOutLtIn_lt_iff _ _).mpr ⟨rfl, rfl⟩
      | in_ => exact (mdsOrderInLtOut_lt_iff _ _).mpr ⟨rfl, rfl⟩
  · -- closest: domain has size 2, so any strict intermediate state is impossible
    intro s hs i s' htr ⟨j, s'', hlt, htr''⟩
    rw [mdsLTS_tr_iff] at htr htr''
    let _ : ∀ _ : Fin 4, LinearOrder MDSState := g4Ord (c0, c2)
    have hforb_i := (graphG4_forbidden_iff s i).mp htr.1
    have hforb_j := (graphG4_forbidden_iff s j).mp htr''.1
    have hle : s'' ≤ s' := le_of_lt hlt
    have hne : s'' ≠ s' := ne_of_lt hlt
    have hs0 : s 0 = c0 := congrArg Prod.fst hs
    have hs2 : s 2 = c2 := congrArg Prod.snd hs
    rcases hforb_i with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    rcases hforb_j with ⟨rfl, h10'⟩ | ⟨rfl, h32'⟩
    · apply hne; funext k
      by_cases hk : k = 1
      · subst hk; rw [htr''.2.1, htr.2.1]
      · rw [htr''.2.2 k hk, htr.2.2 k hk]
    · have h3 : (g4Ord (c0, c2) 3).le (s'' 3) (s' 3) := hle 3
      rw [htr''.2.1, htr.2.2 3 (by decide), h32', hs2] at h3
      cases c2 with
      | out =>
        have hlt3 : mdsOrderOutLtIn.lt .out .in_ :=
          (mdsOrderOutLtIn_lt_iff _ _).mpr ⟨rfl, rfl⟩
        exact @not_le_of_gt _ mdsOrderOutLtIn.toPreorder _ _ hlt3 h3
      | in_ =>
        have hlt3 : mdsOrderInLtOut.lt .in_ .out :=
          (mdsOrderInLtOut_lt_iff _ _).mpr ⟨rfl, rfl⟩
        exact @not_le_of_gt _ mdsOrderInLtOut.toPreorder _ _ hlt3 h3
    · have h1 : (g4Ord (c0, c2) 1).le (s'' 1) (s' 1) := hle 1
      rw [htr''.2.1, htr.2.2 1 (by decide), h10', hs0] at h1
      cases c0 with
      | out =>
        have hlt1 : mdsOrderOutLtIn.lt .out .in_ :=
          (mdsOrderOutLtIn_lt_iff _ _).mpr ⟨rfl, rfl⟩
        exact @not_le_of_gt _ mdsOrderOutLtIn.toPreorder _ _ hlt1 h1
      | in_ =>
        have hlt1 : mdsOrderInLtOut.lt .in_ .out :=
          (mdsOrderInLtOut_lt_iff _ _).mpr ⟨rfl, rfl⟩
        exact @not_le_of_gt _ mdsOrderInLtOut.toPreorder _ _ hlt1 h1
    · apply hne; funext k
      by_cases hk : k = 3
      · subst hk; rw [htr''.2.1, htr.2.1]
      · rw [htr''.2.2 k hk, htr.2.2 k hk]
  · -- not_greatest_has_step: only (c0, c0.flip, c2, c2.flip) is greatest in block (c0, c2)
    intro s hs hng
    have hs0 : s 0 = c0 := congrArg Prod.fst hs
    have hs2 : s 2 = c2 := congrArg Prod.snd hs
    by_cases h1 : s 1 = s 0
    · refine ⟨1, Function.update s 1 (s 1).flip, (mdsLTS_tr_iff ..).mpr ⟨
        (graphG4_forbidden_iff s 1).mpr (Or.inl ⟨rfl, h1⟩),
        by simp only [Function.update_self],
        fun k hk ↦ by simp only [Function.update_of_ne hk]⟩⟩
    · by_cases h3 : s 3 = s 2
      · refine ⟨3, Function.update s 3 (s 3).flip, (mdsLTS_tr_iff ..).mpr ⟨
          (graphG4_forbidden_iff s 3).mpr (Or.inr ⟨rfl, h3⟩),
          by simp only [Function.update_self],
          fun k hk ↦ by simp only [Function.update_of_ne hk]⟩⟩
      · exfalso
        apply hng
        refine ⟨hs, fun t ht ↦ ?_⟩
        intro k
        have ht0 : t 0 = c0 := congrArg Prod.fst ht
        have ht2 : t 2 = c2 := congrArg Prod.snd ht
        fin_cases k
        · change (g4Ord (c0, c2) 0).le (t 0) (s 0)
          rw [ht0, hs0]
          exact (g4Ord (c0, c2) 0).le_refl _
        · change (g4Ord (c0, c2) 1).le (t 1) (s 1)
          have hs1 : s 1 = c0.flip := by
            cases c0 <;> cases hs1' : s 1 <;> simp_all
          rw [hs1]
          cases c0 with
          | out => exact mdsOrderOutLtIn_le_in (t 1)
          | in_ => exact mdsOrderInLtOut_le_out (t 1)
        · change (g4Ord (c0, c2) 2).le (t 2) (s 2)
          rw [ht2, hs2]
          exact (g4Ord (c0, c2) 2).le_refl _
        · change (g4Ord (c0, c2) 3).le (t 3) (s 3)
          have hs3 : s 3 = c2.flip := by
            cases c2 <;> cases hs3' : s 3 <;> simp_all
          rw [hs3]
          cases c2 with
          | out => exact mdsOrderOutLtIn_le_in (t 3)
          | in_ => exact mdsOrderInLtOut_le_out (t 3)

end ExampleG4

section RefutationTheorem1

/-- Standing-hypothesis non-vacuity witness for our counterexample graph `pathGraph 4`:
it is a finite, nonempty, connected simple graph with injective linear-order identifiers
`id : Fin 4 → Fin 4`. -/
theorem path4_standing_hypotheses :
    Fintype.card (Fin 4) = 4 ∧
    Nonempty (Fin 4) ∧
    (SimpleGraph.pathGraph 4).Connected ∧
    Function.Injective (id : Fin 4 → Fin 4) :=
  ⟨Fintype.card_fin 4, inferInstance, SimpleGraph.connected_pathGraph_add_one 3,
    Function.injective_id⟩

/-- Initial global state `(IN, IN, OUT, OUT)` on `pathGraph 4`. -/
@[expose] def path4Init : Fin 4 → MDSState
  | 0 => .in_ | 1 => .in_ | 2 => .out | 3 => .out

/-- Intermediate state `(OUT, IN, OUT, OUT)` on `pathGraph 4` after node `0` moves. -/
@[expose] def path4Mid1 : Fin 4 → MDSState
  | 0 => .out | 1 => .in_ | 2 => .out | 3 => .out

/-- First terminal MDS `(OUT, IN, OUT, IN)` (`{v₂, v₄}`) on `pathGraph 4`. -/
@[expose] def path4Term1 : Fin 4 → MDSState
  | 0 => .out | 1 => .in_ | 2 => .out | 3 => .in_

/-- Intermediate state `(IN, IN, OUT, IN)` on `pathGraph 4` after node `3` moves. -/
@[expose] def path4Mid2 : Fin 4 → MDSState
  | 0 => .in_ | 1 => .in_ | 2 => .out | 3 => .in_

/-- Second terminal MDS `(IN, OUT, OUT, IN)` (`{v₁, v₄}`) on `pathGraph 4`. -/
@[expose] def path4Term2 : Fin 4 → MDSState
  | 0 => .in_ | 1 => .out | 2 => .out | 3 => .in_

private theorem path4_tr_init_mid1 :
    (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).Tr path4Init 0 path4Mid1 := by
  rw [mdsLTS_tr_iff]
  refine ⟨by decide, rfl, fun k hk ↦ ?_⟩
  fin_cases k <;> simp_all [path4Init, path4Mid1]

private theorem path4_tr_mid1_term1 :
    (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).Tr path4Mid1 3 path4Term1 := by
  rw [mdsLTS_tr_iff]
  refine ⟨by decide, rfl, fun k hk ↦ ?_⟩
  fin_cases k <;> simp_all [path4Mid1, path4Term1]

private theorem path4_tr_init_mid2 :
    (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).Tr path4Init 3 path4Mid2 := by
  rw [mdsLTS_tr_iff]
  refine ⟨by decide, rfl, fun k hk ↦ ?_⟩
  fin_cases k <;> simp_all [path4Init, path4Mid2]

private theorem path4_tr_mid2_term2 :
    (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).Tr path4Mid2 1 path4Term2 := by
  rw [mdsLTS_tr_iff]
  refine ⟨by decide, rfl, fun k hk ↦ ?_⟩
  fin_cases k <;> simp_all [path4Mid2, path4Term2]

private theorem path4_term1_terminal :
    (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).IsTerminal path4Term1 := by
  intro i s' htr
  rw [mdsLTS_tr_iff] at htr
  have hno : ¬ forbiddenDS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4) path4Term1 i := by
    fin_cases i <;> decide
  exact hno htr.1

private theorem path4_term2_terminal :
    (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).IsTerminal path4Term2 := by
  intro i s' htr
  rw [mdsLTS_tr_iff] at htr
  have hno : ¬ forbiddenDS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4) path4Term2 i := by
    fin_cases i <;> decide
  exact hno htr.1

/-- On `pathGraph 4` with canonical identifiers `id : Fin 4 → Fin 4`, Algorithm 1 reaches two
distinct terminal minimal dominating sets (`path4Term1 = (OUT, IN, OUT, IN)` and
`path4Term2 = (IN, OUT, OUT, IN)`) from the same initial state `path4Init = (IN, IN, OUT, OUT)`. -/
theorem mdsLTS_path4_two_distinct_terminals :
    (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).MTr path4Init [0, 3] path4Term1 ∧
    (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).MTr path4Init [3, 1] path4Term2 ∧
    (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).IsTerminal path4Term1 ∧
    (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).IsTerminal path4Term2 ∧
    IsMinimalDominatingSet (SimpleGraph.pathGraph 4) (domSetOfState path4Term1) ∧
    IsMinimalDominatingSet (SimpleGraph.pathGraph 4) (domSetOfState path4Term2) ∧
    path4Term1 ≠ path4Term2 := by
  have hm1 : (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).MTr
      path4Init [0, 3] path4Term1 :=
    LTS.MTr.stepL path4_tr_init_mid1 (LTS.MTr.single _ path4_tr_mid1_term1)
  have hm2 : (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).MTr
      path4Init [3, 1] path4Term2 :=
    LTS.MTr.stepL path4_tr_init_mid2 (LTS.MTr.single _ path4_tr_mid2_term2)
  have hmds1 :=
    (isTerminal_mdsLTS_iff_isMinimalDominatingSet Function.injective_id path4Term1).mp
      path4_term1_terminal
  have hmds2 :=
    (isTerminal_mdsLTS_iff_isMinimalDominatingSet Function.injective_id path4Term2).mp
      path4_term2_terminal
  have hne : path4Term1 ≠ path4Term2 := by
    intro heq
    have h0 := congrFun heq 0
    exact MDSState.noConfusion h0
  exact ⟨hm1, hm2, path4_term1_terminal, path4_term2_terminal, hmds1, hmds2, hne⟩

/-- **Refutation of Theorem 1 (`theorem:ds-ll`, `main.tex:327-329`) on `P₄`**:
Algorithm 1 on `pathGraph 4` with identifiers `id : Fin 4 → Fin 4` does not admit any
transition-closed lattice partition (and in particular is not `(fully) lattice linear`). -/
theorem theorem_ds_ll_not_fully_lattice_linear_path4 :
    ¬ HasTransitionClosedLatticePartition
        (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)) ∧
    ¬ IsFullyLatticeLinear
        (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)) := by
  obtain ⟨hm1, hm2, ht1, ht2, _, _, hne⟩ := mdsLTS_path4_two_distinct_terminals
  have hnotpart :
      ¬ HasTransitionClosedLatticePartition
        (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)) := by
    intro hpart
    exact hne (hpart.unique_terminal_of_canReach ⟨[0, 3], hm1⟩ ⟨[3, 1], hm2⟩ ht1 ht2)
  exact ⟨hnotpart, fun hfull ↦ hnotpart hfull.toHasTransitionClosedLatticePartition⟩

/-- **Refutation of Garg's forbidden-node condition (Definition 2) for Algorithm 1 on `P₄`**:
in `path4Init = (IN, IN, OUT, OUT)`, node `0` is `forbiddenDS`, yet for every choice of local
partial orders compatible with Algorithm 1 transitions, `path4Init < path4Term2`,
`path4Term2 0 = path4Init 0`, and `path4Term2` is a minimal dominating set — so node `0` is
not forbidden in the sense of Definition 2 (`IsForbiddenNode`). -/
theorem theorem_ds_ll_forbiddenDS_not_garg_forbidden_path4 :
    forbiddenDS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4) path4Init 0 ∧
    ∀ (po : ∀ _ : Fin 4, PartialOrder MDSState),
      (∀ ⦃s a s'⦄,
        (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).Tr s a s' →
        (@Pi.partialOrder (Fin 4) (fun _ ↦ MDSState) po).lt s s') →
      ¬ @IsForbiddenNode (Fin 4) (fun _ ↦ MDSState) po
        (fun s ↦ IsMinimalDominatingSet (SimpleGraph.pathGraph 4) (domSetOfState s))
        0 path4Init := by
  refine ⟨((mdsLTS_tr_iff ..).mp path4_tr_init_mid1).1, ?_⟩
  intro po hmono
  obtain ⟨_, hm2, _, _, _, hmds2, _⟩ := mdsLTS_path4_two_distinct_terminals
  exact @not_isForbiddenNode_of_mTr_ne_nil (Fin 4) (fun _ ↦ MDSState) po (Fin 4)
    (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)) hmono
    (fun s ↦ IsMinimalDominatingSet (SimpleGraph.pathGraph 4) (domSetOfState s))
    0 path4Init path4Term2 [3, 1] hm2 (by decide) rfl hmds2

/-- **Refutation of `State-Value-DS` monotonicity (`main.tex:309-311, 333`) on `P₄`**:
along the single enabled transition `path4Init → path4Mid2` (node `3` moving `OUT → IN`),
`stateValueDS` of node `1` strictly increases from `0` to `1`, and `rankDS` fails to decrease
(`rankDS path4Init = 2 = rankDS path4Mid2`). -/
theorem theorem_ds_ll_stateValueDS_increases_path4 :
    (mdsLTS (SimpleGraph.pathGraph 4) (id : Fin 4 → Fin 4)).Tr path4Init 3 path4Mid2 ∧
    stateValueDS (SimpleGraph.pathGraph 4) path4Init 1 = 0 ∧
    stateValueDS (SimpleGraph.pathGraph 4) path4Mid2 1 = 1 ∧
    rankDS (SimpleGraph.pathGraph 4) path4Init = 2 ∧
    rankDS (SimpleGraph.pathGraph 4) path4Mid2 = 2 := by
  have hv0 : stateValueDS (SimpleGraph.pathGraph 4) path4Init 0 = 1 :=
    stateValueDS_eq_one_of_unsatisfied (by decide)
  have hv1 : stateValueDS (SimpleGraph.pathGraph 4) path4Init 1 = 0 :=
    stateValueDS_eq_zero_of_not_unsatisfied (by decide)
  have hv2 : stateValueDS (SimpleGraph.pathGraph 4) path4Init 2 = 0 :=
    stateValueDS_eq_zero_of_not_unsatisfied (by decide)
  have hv3 : stateValueDS (SimpleGraph.pathGraph 4) path4Init 3 = 1 :=
    stateValueDS_eq_one_of_unsatisfied (by decide)
  have hw0 : stateValueDS (SimpleGraph.pathGraph 4) path4Mid2 0 = 1 :=
    stateValueDS_eq_one_of_unsatisfied (by decide)
  have hw1 : stateValueDS (SimpleGraph.pathGraph 4) path4Mid2 1 = 1 :=
    stateValueDS_eq_one_of_unsatisfied (by decide)
  have hw2 : stateValueDS (SimpleGraph.pathGraph 4) path4Mid2 2 = 0 :=
    stateValueDS_eq_zero_of_not_unsatisfied (by decide)
  have hw3 : stateValueDS (SimpleGraph.pathGraph 4) path4Mid2 3 = 0 :=
    stateValueDS_eq_zero_of_not_unsatisfied (by decide)
  refine ⟨path4_tr_init_mid2, hv1, hw1, ?_, ?_⟩
  · simp only [rankDS_eq_sum, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
  · simp only [rankDS_eq_sum, Fin.sum_univ_four, hw0, hw1, hw2, hw3]

/-- Initial state `(OUT, IN, IN, OUT, OUT, OUT, IN, IN, OUT)` on `pathGraph 9`. -/
@[expose] def path9Init : Fin 9 → MDSState
  | 0 => .out | 1 => .in_ | 2 => .in_ | 3 => .out | 4 => .out
  | 5 => .out | 6 => .in_ | 7 => .in_ | 8 => .out

/-- Successor state `(OUT, IN, IN, OUT, IN, OUT, IN, IN, OUT)` on `pathGraph 9` after the
unique unsatisfied node `4` moves `OUT → IN`. -/
@[expose] def path9Next : Fin 9 → MDSState
  | 0 => .out | 1 => .in_ | 2 => .in_ | 3 => .out | 4 => .in_
  | 5 => .out | 6 => .in_ | 7 => .in_ | 8 => .out

/-- **Strict increase of `Rank-DS` (`main.tex:309-311, 333-335`) on `P₉` for EVERY identifier
assignment**: on the connected 9-vertex path `pathGraph 9`, vertex `4` is the unique
unsatisfied (hence unique forbidden) node in `path9Init` regardless of `id`; after its unique
enabled move (under central, distributed, or synchronous execution), `rankDS` strictly
increases from `1` to `2`. -/
theorem theorem_ds_ll_rankDS_strictly_increases_path9 {ι : Type*} [LinearOrder ι]
    (id : Fin 9 → ι) :
    (SimpleGraph.pathGraph 9).Connected ∧
    (∀ i : Fin 9, forbiddenDS (SimpleGraph.pathGraph 9) id path9Init i ↔ i = 4) ∧
    (mdsLTS (SimpleGraph.pathGraph 9) id).Tr path9Init 4 path9Next ∧
    rankDS (SimpleGraph.pathGraph 9) path9Init = 1 ∧
    rankDS (SimpleGraph.pathGraph 9) path9Next = 2 := by
  have hunsat_init : ∀ i : Fin 9, unsatisfiedDS (SimpleGraph.pathGraph 9) path9Init i ↔ i = 4 := by
    intro i
    fin_cases i <;> decide
  have hforb : ∀ i : Fin 9, forbiddenDS (SimpleGraph.pathGraph 9) id path9Init i ↔ i = 4 := by
    intro i
    rw [forbiddenDS_iff]
    constructor
    · intro hf
      exact (hunsat_init i).mp hf.1
    · rintro rfl
      refine ⟨(hunsat_init 4).mpr rfl, fun j hj ↦ Or.inl ?_⟩
      intro hju
      exact ((mem_twoHopNeighbors_iff ..).mp hj).1 ((hunsat_init j).mp hju)
  have htr : (mdsLTS (SimpleGraph.pathGraph 9) id).Tr path9Init 4 path9Next := by
    rw [mdsLTS_tr_iff]
    refine ⟨(hforb 4).mpr rfl, rfl, fun k hk ↦ ?_⟩
    fin_cases k <;> simp_all [path9Init, path9Next]
  have hunsat_next :
      ∀ i : Fin 9, unsatisfiedDS (SimpleGraph.pathGraph 9) path9Next i ↔ i = 2 ∨ i = 6 := by
    intro i
    fin_cases i <;> decide
  have hr1 : rankDS (SimpleGraph.pathGraph 9) path9Init = 1 := by
    have hval : ∀ i : Fin 9,
        stateValueDS (SimpleGraph.pathGraph 9) path9Init i = if i = 4 then 1 else 0 := by
      intro i
      by_cases hi : i = 4
      · simp only [hi, ↓reduceIte]
        exact stateValueDS_eq_one_of_unsatisfied ((hunsat_init 4).mpr rfl)
      · simp only [hi, ↓reduceIte]
        exact stateValueDS_eq_zero_of_not_unsatisfied (fun h ↦ hi ((hunsat_init i).mp h))
    simp only [rankDS_eq_sum, hval, Fin.sum_univ_succ]
    decide
  have hr2 : rankDS (SimpleGraph.pathGraph 9) path9Next = 2 := by
    have hval : ∀ i : Fin 9,
        stateValueDS (SimpleGraph.pathGraph 9) path9Next i =
          if i = 2 ∨ i = 6 then 1 else 0 := by
      intro i
      by_cases hi : i = 2 ∨ i = 6
      · simp only [hi, ↓reduceIte]
        exact stateValueDS_eq_one_of_unsatisfied ((hunsat_next i).mpr hi)
      · simp only [hi, ↓reduceIte]
        exact stateValueDS_eq_zero_of_not_unsatisfied (fun h ↦ hi ((hunsat_next i).mp h))
    simp only [rankDS_eq_sum, hval, Fin.sum_univ_succ]
    decide
  exact ⟨SimpleGraph.connected_pathGraph_add_one 8, hforb, htr, hr1, hr2⟩

section Cycle6AnyID

private def cycle6Init : Fin 6 → MDSState
  | 0 => .in_ | 1 => .in_ | 2 => .out | 3 => .out | 4 => .out | 5 => .in_

private def cycle6Mid1 : Fin 6 → MDSState
  | 0 => .out | 1 => .in_ | 2 => .out | 3 => .out | 4 => .out | 5 => .in_

private def cycle6Term1 : Fin 6 → MDSState
  | 0 => .out | 1 => .in_ | 2 => .out | 3 => .in_ | 4 => .out | 5 => .in_

private def cycle6Mid2 : Fin 6 → MDSState
  | 0 => .in_ | 1 => .in_ | 2 => .out | 3 => .in_ | 4 => .out | 5 => .in_

private def cycle6Mid3 : Fin 6 → MDSState
  | 0 => .in_ | 1 => .out | 2 => .out | 3 => .in_ | 4 => .out | 5 => .in_

private def cycle6Term2 : Fin 6 → MDSState
  | 0 => .in_ | 1 => .out | 2 => .out | 3 => .in_ | 4 => .out | 5 => .out

/-- Shifting vertices on `cycleGraph 6` preserves adjacency. -/
private theorem cycleGraph6_adj_shift (shift u v : Fin 6) :
    (SimpleGraph.cycleGraph 6).Adj (u + shift) (v + shift) ↔
      (SimpleGraph.cycleGraph 6).Adj u v := by
  simp only [SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub]

/-- Transport of `mdsLTS` transitions along an automorphism of `SimpleGraph`. -/
private theorem mdsLTS_tr_iso {V W ι : Type*} [LinearOrder ι]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {id : W → ι} {s s' : V → MDSState} {i : V}
    (htr : (mdsLTS G (id ∘ e)).Tr s i s') :
    (mdsLTS H id).Tr (s ∘ e.symm) (e i) (s' ∘ e.symm) := by
  rw [mdsLTS_tr_iff] at htr ⊢
  have htwoHop : ∀ x y : V, y ∈ twoHopNeighbors G x ↔ e y ∈ twoHopNeighbors H (e x) := by
    intro x y
    simp only [mem_twoHopNeighbors_iff]
    constructor
    · rintro ⟨hne, hadj | ⟨k, hxk, hky⟩⟩
      · exact ⟨fun h ↦ hne (e.injective h), Or.inl (e.map_rel_iff.mpr hadj)⟩
      · exact ⟨fun h ↦ hne (e.injective h),
          Or.inr ⟨e k, e.map_rel_iff.mpr hxk, e.map_rel_iff.mpr hky⟩⟩
    · rintro ⟨hne, hadj | ⟨k, hxk, hky⟩⟩
      · exact ⟨fun h ↦ hne (congrArg e h), Or.inl (e.map_rel_iff.mp hadj)⟩
      · refine ⟨fun h ↦ hne (congrArg e h), Or.inr ⟨e.symm k, ?_, ?_⟩⟩
        · exact e.map_rel_iff.mp (by simpa only [RelIso.apply_symm_apply] using hxk)
        · exact e.map_rel_iff.mp (by simpa only [RelIso.apply_symm_apply] using hky)
  have hrem : ∀ x : V, ∀ u : V → MDSState,
      removableDS G u x ↔ removableDS H (u ∘ e.symm) (e x) := by
    intro x u
    simp only [removableDS_iff]
    constructor
    · rintro ⟨hxin, hall⟩
      refine ⟨by simpa only [Function.comp_apply, RelIso.symm_apply_apply] using hxin, ?_⟩
      intro j hj
      have hj' : G.Adj x (e.symm j) ∨ e.symm j = x := by
        rcases hj with hadj | rfl
        · exact Or.inl (e.map_rel_iff.mp (by simpa only [RelIso.apply_symm_apply] using hadj))
        · exact Or.inr (e.symm_apply_apply x)
      rcases hall (e.symm j) hj' with ⟨hne, hjin⟩ | ⟨k, hjk, hkx, hkin⟩
      · left
        refine ⟨fun h ↦ hne (by rw [h, e.symm_apply_apply]), hjin⟩
      · right
        refine ⟨e k, ?_, fun h ↦ hkx (e.injective h),
          by simpa only [Function.comp_apply, RelIso.symm_apply_apply] using hkin⟩
        simpa only [RelIso.apply_symm_apply] using e.map_rel_iff.mpr hjk
    · rintro ⟨hxin, hall⟩
      refine ⟨by simpa only [Function.comp_apply, RelIso.symm_apply_apply] using hxin, ?_⟩
      intro j hj
      have hj' : H.Adj (e x) (e j) ∨ e j = e x := by
        rcases hj with hadj | rfl
        · exact Or.inl (e.map_rel_iff.mpr hadj)
        · exact Or.inr rfl
      rcases hall (e j) hj' with ⟨hne, hjin⟩ | ⟨k, hjk, hkx, hkin⟩
      · left
        refine ⟨fun h ↦ hne (congrArg e h),
          by simpa only [Function.comp_apply, RelIso.symm_apply_apply] using hjin⟩
      · right
        refine ⟨e.symm k, ?_, fun h ↦ hkx (by rw [← h, e.apply_symm_apply]), hkin⟩
        exact e.map_rel_iff.mp (by simpa only [RelIso.apply_symm_apply] using hjk)
  have hadd : ∀ x : V, ∀ u : V → MDSState,
      addableDS G u x ↔ addableDS H (u ∘ e.symm) (e x) := by
    intro x u
    simp only [addableDS_iff]
    constructor
    · rintro ⟨hxout, hall⟩
      refine ⟨by simpa only [Function.comp_apply, RelIso.symm_apply_apply] using hxout, ?_⟩
      intro j hj
      exact hall (e.symm j) (e.map_rel_iff.mp (by simpa only [RelIso.apply_symm_apply] using hj))
    · rintro ⟨hxout, hall⟩
      refine ⟨by simpa only [Function.comp_apply, RelIso.symm_apply_apply] using hxout, ?_⟩
      intro j hj
      simpa only [Function.comp_apply, RelIso.symm_apply_apply] using
        hall (e j) (e.map_rel_iff.mpr hj)
  have hunsat : ∀ x : V, ∀ u : V → MDSState,
      unsatisfiedDS G u x ↔ unsatisfiedDS H (u ∘ e.symm) (e x) := by
    intro x u
    simp only [unsatisfiedDS_iff]
    exact or_congr (hrem x u) (hadd x u)
  have hforb := (forbiddenDS_iff ..).mp htr.1
  refine ⟨(forbiddenDS_iff ..).mpr ⟨(hunsat i s).mp hforb.1, ?_⟩, ?_, ?_⟩
  · intro j hj
    have hj' : e.symm j ∈ twoHopNeighbors G i :=
      (htwoHop i (e.symm j)).mpr (by simpa only [RelIso.apply_symm_apply] using hj)
    rcases hforb.2 (e.symm j) hj' with hnu | hlt
    · exact Or.inl fun hu ↦ hnu ((hunsat (e.symm j) s).mpr (by
        simpa only [RelIso.apply_symm_apply] using hu))
    · right
      simpa only [Function.comp_apply, RelIso.apply_symm_apply] using hlt
  · simp only [Function.comp_apply, RelIso.symm_apply_apply]
    exact htr.2.1
  · intro k hk
    have hk' : e.symm k ≠ i := fun h ↦ hk (by rw [← h, e.apply_symm_apply])
    exact htr.2.2 (e.symm k) hk'

private theorem mdsLTS_mTr_iso {V W ι : Type*} [LinearOrder ι]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {id : W → ι} {s t : V → MDSState} {μs : List V}
    (hmtr : (mdsLTS G (id ∘ e)).MTr s μs t) :
    (mdsLTS H id).MTr (s ∘ e.symm) (μs.map e) (t ∘ e.symm) := by
  induction hmtr with
  | refl => exact LTS.MTr.refl
  | stepL htr _ ih => exact LTS.MTr.stepL (mdsLTS_tr_iso e htr) ih

/-- **ID-independent refutation of Theorem 1 (`theorem:ds-ll`) on `C₆`**:
on `SimpleGraph.cycleGraph 6`, for *every* injective identifier assignment `id : Fin 6 → ι`
into any linear order `ι`, Algorithm 1 reaches two terminal minimal dominating sets of
different cardinalities (`3` vs `2`) from a common initial state, and therefore fails both
`HasTransitionClosedLatticePartition` and `IsFullyLatticeLinear`. -/
theorem theorem_ds_ll_not_fully_lattice_linear_cycle6 {ι : Type*} [LinearOrder ι]
    (id : Fin 6 → ι) (hid : Function.Injective id) :
    (SimpleGraph.cycleGraph 6).Connected ∧
    ¬ HasTransitionClosedLatticePartition (mdsLTS (SimpleGraph.cycleGraph 6) id) ∧
    ¬ IsFullyLatticeLinear (mdsLTS (SimpleGraph.cycleGraph 6) id) := by
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6)) id
    Finset.univ_nonempty
  let shift : Fin 6 := v - 1
  let e : SimpleGraph.cycleGraph 6 ≃g SimpleGraph.cycleGraph 6 :=
    { toFun := fun i ↦ i + shift
      invFun := fun i ↦ i - shift
      left_inv := fun i ↦ add_sub_cancel_right i shift
      right_inv := fun i ↦ sub_add_cancel i shift
      map_rel_iff' := fun {a b} ↦ cycleGraph6_adj_shift shift a b }
  let id' : Fin 6 → ι := id ∘ e
  have hid'_max : ∀ j : Fin 6, j ≠ 1 → id' j < id' 1 := by
    intro j hj
    have he1 : e 1 = v := by simp only [e, shift, RelIso.coe_fn_mk, Equiv.coe_fn_mk, add_sub_cancel]
    have hle : id (e j) ≤ id v := hvmax (e j) (Finset.mem_univ _)
    have hne : id (e j) ≠ id v := fun h ↦ hj (e.injective ((hid h).trans he1.symm))
    simpa only [id', Function.comp_apply, he1] using lt_of_le_of_ne hle hne
  have htr_init_mid1 : (mdsLTS (SimpleGraph.cycleGraph 6) id').Tr cycle6Init 0 cycle6Mid1 := by
    rw [mdsLTS_tr_iff, forbiddenDS_iff]
    refine ⟨⟨by decide, fun j hj ↦ Or.inl ?_⟩, rfl, fun k hk ↦ ?_⟩
    · fin_cases j <;> first | exact absurd hj (by decide) | decide
    · fin_cases k <;> simp_all [cycle6Init, cycle6Mid1]
  have htr_mid1_term1 : (mdsLTS (SimpleGraph.cycleGraph 6) id').Tr cycle6Mid1 3 cycle6Term1 := by
    rw [mdsLTS_tr_iff, forbiddenDS_iff]
    refine ⟨⟨by decide, fun j hj ↦ Or.inl ?_⟩, rfl, fun k hk ↦ ?_⟩
    · fin_cases j <;> first | exact absurd hj (by decide) | decide
    · fin_cases k <;> simp_all [cycle6Mid1, cycle6Term1]
  have htr_init_mid2 : (mdsLTS (SimpleGraph.cycleGraph 6) id').Tr cycle6Init 3 cycle6Mid2 := by
    rw [mdsLTS_tr_iff, forbiddenDS_iff]
    refine ⟨⟨by decide, fun j hj ↦ Or.inl ?_⟩, rfl, fun k hk ↦ ?_⟩
    · fin_cases j <;> first | exact absurd hj (by decide) | decide
    · fin_cases k <;> simp_all [cycle6Init, cycle6Mid2]
  have htr_mid2_mid3 : (mdsLTS (SimpleGraph.cycleGraph 6) id').Tr cycle6Mid2 1 cycle6Mid3 := by
    rw [mdsLTS_tr_iff, forbiddenDS_iff]
    refine ⟨⟨by decide, fun j hj ↦ Or.inr (hid'_max j ((mem_twoHopNeighbors_iff ..).mp hj).1)⟩,
      rfl, fun k hk ↦ ?_⟩
    fin_cases k <;> simp_all [cycle6Mid2, cycle6Mid3]
  have htr_mid3_term2 : (mdsLTS (SimpleGraph.cycleGraph 6) id').Tr cycle6Mid3 5 cycle6Term2 := by
    rw [mdsLTS_tr_iff, forbiddenDS_iff]
    refine ⟨⟨by decide, fun j hj ↦ Or.inl ?_⟩, rfl, fun k hk ↦ ?_⟩
    · fin_cases j <;> first | exact absurd hj (by decide) | decide
    · fin_cases k <;> simp_all [cycle6Mid3, cycle6Term2]
  have hm1 : (mdsLTS (SimpleGraph.cycleGraph 6) id').MTr cycle6Init [0, 3] cycle6Term1 :=
    LTS.MTr.stepL htr_init_mid1 (LTS.MTr.single _ htr_mid1_term1)
  have hm2 : (mdsLTS (SimpleGraph.cycleGraph 6) id').MTr cycle6Init [3, 1, 5] cycle6Term2 :=
    LTS.MTr.stepL htr_init_mid2 (LTS.MTr.stepL htr_mid2_mid3 (LTS.MTr.single _ htr_mid3_term2))
  have ht1_unsat : ∀ i : Fin 6, ¬ unsatisfiedDS (SimpleGraph.cycleGraph 6) cycle6Term1 i := by
    intro i; fin_cases i <;> decide
  have ht2_unsat : ∀ i : Fin 6, ¬ unsatisfiedDS (SimpleGraph.cycleGraph 6) cycle6Term2 i := by
    intro i; fin_cases i <;> decide
  have ht1_term : (mdsLTS (SimpleGraph.cycleGraph 6) id).IsTerminal (cycle6Term1 ∘ e.symm) := by
    intro j s' htr
    have hinv := mdsLTS_tr_iso e.symm (id := id') (by
      have hcomp : id' ∘ e.symm = id := by
        funext x; simp only [id', Function.comp_apply, RelIso.apply_symm_apply]
      rwa [hcomp])
    have hcomp_s : (cycle6Term1 ∘ e.symm) ∘ e.symm.symm = cycle6Term1 := by
      funext x; simp only [Function.comp_apply, RelIso.symm_symm, RelIso.symm_apply_apply]
    rw [hcomp_s] at hinv
    exact ht1_unsat (e.symm j) ((forbiddenDS_iff ..).mp ((mdsLTS_tr_iff ..).mp hinv).1).1
  have ht2_term : (mdsLTS (SimpleGraph.cycleGraph 6) id).IsTerminal (cycle6Term2 ∘ e.symm) := by
    intro j s' htr
    have hinv := mdsLTS_tr_iso e.symm (id := id') (by
      have hcomp : id' ∘ e.symm = id := by
        funext x; simp only [id', Function.comp_apply, RelIso.apply_symm_apply]
      rwa [hcomp])
    have hcomp_s : (cycle6Term2 ∘ e.symm) ∘ e.symm.symm = cycle6Term2 := by
      funext x; simp only [Function.comp_apply, RelIso.symm_symm, RelIso.symm_apply_apply]
    rw [hcomp_s] at hinv
    exact ht2_unsat (e.symm j) ((forbiddenDS_iff ..).mp ((mdsLTS_tr_iff ..).mp hinv).1).1
  have hne : (cycle6Term1 ∘ e.symm) ≠ (cycle6Term2 ∘ e.symm) := by
    intro heq
    have h0 := congrFun heq (e 0)
    simp only [Function.comp_apply, RelIso.symm_apply_apply] at h0
    exact MDSState.noConfusion h0
  have hnotpart : ¬ HasTransitionClosedLatticePartition (mdsLTS (SimpleGraph.cycleGraph 6) id) := by
    intro hpart
    exact hne (hpart.unique_terminal_of_canReach
      ⟨_, mdsLTS_mTr_iso e hm1⟩ ⟨_, mdsLTS_mTr_iso e hm2⟩ ht1_term ht2_term)
  exact ⟨SimpleGraph.connected_cycleGraph_add_one (n := 5),
    hnotpart, fun hfull ↦ hnotpart hfull.toHasTransitionClosedLatticePartition⟩

end Cycle6AnyID

end RefutationTheorem1

section ConvergenceTimeWitness

/-- Concrete 2-process, 3-state-per-process `<`-lattice (`Fin 2 → Fin 3`) where each step
increments one coordinate by `+1`: non-vacuity and sharpness witness for Theorem 2
(`n = 2`, `m = 3`, achieving the exact bound `2 * (3 - 1) = 4` moves). -/
def grid2x3LTS : LTS (Fin 2 → Fin 3) (Fin 2) where
  Tr s j s' :=
    ∃ h : (s j).val < 2,
      s' j = ⟨(s j).val + 1, by omega⟩ ∧ ∀ k : Fin 2, k ≠ j → s' k = s k

/-- `grid2x3LTS` forms a genuine `<`-lattice on `Set.univ` (`Fin 2 → Fin 3`), converging from
`(0, 0)` to the unique supremum `(2, 2)` in exactly `4 = 2 * (3 - 1)` moves (tightness of
Theorem 2). -/
theorem grid2x3LTS_witness :
    FormsLtLattice grid2x3LTS Set.univ ∧
    grid2x3LTS.BoundedUpTo (Fintype.card (Fin 2) * (3 - 1) + 1) ∧
    grid2x3LTS.MTr (fun _ ↦ (0 : Fin 3)) [0, 0, 1, 1] (fun _ ↦ (2 : Fin 3)) := by
  have hwith : IsLtLatticeWith (fun _ ↦ inferInstance) grid2x3LTS Set.univ := by
    refine ⟨fun _ _ _ _ _ ↦ Set.mem_univ _, ?_, ?_, ?_⟩
    · intro s _ j s' ⟨hlt, hinc, hstay⟩
      refine ⟨j, ?_, fun k hk ↦ (hstay k hk).symm⟩
      rw [hinc]
      exact Fin.lt_def.mpr (Nat.lt_succ_self _)
    · intro s _ j s' ⟨hlt, hinc, hstay⟩ ⟨k, s'', hlt'', hlt_k, hinc_k, hstay_k⟩
      have hle : s'' ≤ s' := le_of_lt hlt''
      have hne : s'' ≠ s' := ne_of_lt hlt''
      by_cases hkj : k = j
      · subst hkj
        apply hne; funext x
        by_cases hxj : x = k
        · subst hxj; rw [hinc_k, hinc]
        · rw [hstay_k x hxj, hstay x hxj]
      · have hle_k : s'' k ≤ s' k := hle k
        rw [hinc_k, hstay k hkj] at hle_k
        have : (s k).val + 1 ≤ (s k).val := hle_k
        omega
    · intro s _ hng
      by_cases h0 : (s 0).val < 2
      · refine ⟨0, Function.update s 0 ⟨(s 0).val + 1, by omega⟩, h0,
          by simp only [Function.update_self], fun k hk ↦ by simp only [Function.update_of_ne hk]⟩
      · by_cases h1 : (s 1).val < 2
        · refine ⟨1, Function.update s 1 ⟨(s 1).val + 1, by omega⟩, h1,
            by simp only [Function.update_self], fun k hk ↦ by simp only [Function.update_of_ne hk]⟩
        · exfalso
          apply hng
          refine ⟨Set.mem_univ s, fun t _ x ↦ ?_⟩
          fin_cases x
          · change (t 0).val ≤ (s 0).val
            have := (s 0).isLt; have := (t 0).isLt; omega
          · change (t 1).val ≤ (s 1).val
            have := (s 1).isLt; have := (t 1).isLt; omega
  have hlat : FormsLtLattice grid2x3LTS Set.univ :=
    formsLtLattice_iff.mpr ⟨fun _ ↦ inferInstance, hwith⟩
  have hbd : grid2x3LTS.BoundedUpTo (Fintype.card (Fin 2) * (3 - 1) + 1) :=
    theorem_general_convergence_time_boundedUpTo hlat (fun _ ↦ by simp)
  have hm : grid2x3LTS.MTr (fun _ ↦ (0 : Fin 3)) [0, 0, 1, 1] (fun _ ↦ (2 : Fin 3)) := by
    let g10 : Fin 2 → Fin 3 := fun | 0 => 1 | 1 => 0
    let g20 : Fin 2 → Fin 3 := fun | 0 => 2 | 1 => 0
    let g21 : Fin 2 → Fin 3 := fun | 0 => 2 | 1 => 1
    refine LTS.MTr.stepL (s2 := g10)
      ⟨by decide, rfl, fun k hk ↦ by fin_cases k <;> simp_all [g10]⟩ ?_
    refine LTS.MTr.stepL (s2 := g20)
      ⟨by decide, rfl, fun k hk ↦ by fin_cases k <;> simp_all [g10, g20]⟩ ?_
    refine LTS.MTr.stepL (s2 := g21)
      ⟨by decide, rfl, fun k hk ↦ by fin_cases k <;> simp_all [g20, g21]⟩ ?_
    exact LTS.MTr.single grid2x3LTS
      ⟨by decide, rfl, fun k hk ↦ by fin_cases k <;> simp_all [g21]⟩
  exact ⟨hlat, hbd, hm⟩

end ConvergenceTimeWitness

end Papers.arxiv_2209_14703
