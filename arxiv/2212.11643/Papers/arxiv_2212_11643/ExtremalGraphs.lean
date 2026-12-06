module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, "Bounding the multiplicities
   of eigenvalues of graph matrices in terms of circuit rank using a new approach",
   arXiv:2212.11643v1, https://arxiv.org/abs/2212.11643. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2212_11643.MainBounds

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Lint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal Graph Families and Sharpness of Circuit-Rank Multiplicity Bounds

This module formalizes Section 3 of Ahmet Batal, *Bounding the multiplicities of eigenvalues of
graph matrices in terms of circuit rank using a new approach* (`arXiv:2212.11643v1`), in Lean with
standard axioms.

We construct and analyze the three extremal families exhibited in the paper, proving that every
$2$-nullity bound and every integer eigenvalue multiplicity bound established in Section 1 is
attained with equality:

1. **Cycle graphs $C_k$ (`SimpleGraph.cycleGraph k`, $k \ge 3$) and $C_{4k}$ ($k \ge 1$)**:
   Every cycle $C_k$ ($k \ge 3$) is a connected $2$-regular unicyclic even graph with circuit rank
   $\theta(C_k) = 1$, odd-cycle packing number $\tau(C_k) = 0$ if $k$ is even and $1$ if $k$ is
   odd, and binary adjacency / parity-Laplacian $2$-nullity equal to $2$ if $k$ is even and $1$ if
   $k$ is odd, attaining both upper bounds on $\text{2-}\eta_P(G)$ and $\text{2-}\eta_A(G)$ for
   every $k \ge 3$. For $C_{4k}$ ($k \ge 1$), we compute $m_A(C_{4k}, 0) = m_L(C_{4k}, 2) =
   m_Q(C_{4k}, 2) = 2$, attaining the even-eigenvalue bounds for $A$, $L$, and $Q$.
2. **Odd trees $T$ and the $6$-vertex letter-$H$ tree (`letterHGraph`)**:
   Every finite tree $T$ all of whose vertices have odd degree satisfies
   $\text{2-}\eta_{A + I}(T) = 1$, attaining the general upper bound on $\text{2-}\eta_{A + I}(G)$.
   On the $6$-vertex odd tree `letterHGraph` in the shape of the letter $H$, we prove
   $m_A(H, 1) = 1$, attaining the odd-eigenvalue multiplicity bound for $A$.
3. **Odd complete graphs $K_{2k+1}$ (`⊤ : SimpleGraph (Fin (2 * k + 1))`)**:
   Every odd-order complete graph $K_{2k+1}$ is a connected even graph whose shifted parity
   Laplacian $P(K_{2k+1}) + I$ is the all-ones matrix over $\mathbb{F}_2$ of $2$-nullity $2k$,
   forcing $\beta(K_{2k+1}) = 0$ and attaining the upper bound on $\text{2-}\eta_{P + I}(G)$. Over
   $\mathbb{R}$, we prove $m_L(K_{2k+1}, 2k + 1) = m_Q(K_{2k+1}, 2k - 1) = 2k$, attaining the
   odd-eigenvalue multiplicity bounds for $L$ and $Q$.

## Main declarations

- **Cycle graphs $C_k$ ($k \ge 3$) and $C_{4k}$ ($k \ge 1$)**:
  `isEvenGraph_cycleGraph`, `oddDegCount_cycleGraph`, `notEvenIndicator_cycleGraph`,
  `connected_cycleGraph`, `card_connectedComponent_cycleGraph`, `evenCompCount_cycleGraph`,
  `card_edgeFinset_cycleGraph`, `cyclomaticNumber_cycleGraph`, `isUnicyclic_cycleGraph`,
  `maxDisjointOddCycles_cycleGraph`, `twoNullity_adjMatrix_cycleGraph`,
  `twoNullity_parityLapMatrix_cycleGraph`, `bicycleDim_cycleGraph`,
  `twoNullity_parityLapMatrix_cycleGraph_eq_bound`, `twoNullity_adjMatrix_cycleGraph_eq_bound`,
  `eigMultiplicity_adjMatrix_cycleGraph_four_mul_zero`,
  `eigMultiplicity_lapMatrix_cycleGraph_four_mul_two`,
  `eigMultiplicity_signlessLapMatrix_cycleGraph_four_mul_two`,
  `eigMultiplicity_adjMatrix_cycleGraph_four_mul_zero_eq_bound`,
  `eigMultiplicity_lapMatrix_cycleGraph_four_mul_two_eq_bound`,
  `eigMultiplicity_signlessLapMatrix_cycleGraph_four_mul_two_eq_bound`.
- **Odd trees and the $6$-vertex letter-$H$ tree**:
  `twoNullity_adjMatrix_add_one_of_isTree_of_isOddGraph`,
  `twoNullity_adjMatrix_add_one_eq_bound_of_isTree_of_isOddGraph`, `letterHGraph`,
  `instDecidableRelLetterHGraphAdj`, `letterHGraph_adj`, `connected_letterHGraph`,
  `card_edgeFinset_letterHGraph`, `isTree_letterHGraph`, `isOddGraph_letterHGraph`,
  `twoNullity_adjMatrix_add_one_letterHGraph`, `eigMultiplicity_adjMatrix_letterHGraph_one`,
  `eigMultiplicity_adjMatrix_letterHGraph_one_eq_bound`.
- **Odd complete graphs $K_{2k+1}$**:
  `isEvenGraph_complete_odd`, `card_connectedComponent_complete_odd`,
  `parityLapMatrix_add_one_complete_odd`, `twoNullity_parityLapMatrix_add_one_complete_odd`,
  `bicycleDim_complete_odd`, `twoNullity_parityLapMatrix_add_one_complete_odd_eq_bound`,
  `eigMultiplicity_lapMatrix_complete_odd`, `eigMultiplicity_signlessLapMatrix_complete_odd`,
  `eigMultiplicity_lapMatrix_complete_odd_eq_bound`,
  `eigMultiplicity_signlessLapMatrix_complete_odd_eq_bound`.

## Source correspondence

- Section 3, paragraph 2 (`main.tex` lines 347–348, cycle graphs $C_k$ and $C_{4k}$ attaining
  Eq. (8), Eq. (11), and the 1st and 3rd inequalities of Theorem 0.1):
  `isEvenGraph_cycleGraph`, `oddDegCount_cycleGraph`, `notEvenIndicator_cycleGraph`,
  `connected_cycleGraph`, `card_connectedComponent_cycleGraph`, `evenCompCount_cycleGraph`,
  `card_edgeFinset_cycleGraph`, `cyclomaticNumber_cycleGraph`, `isUnicyclic_cycleGraph`,
  `maxDisjointOddCycles_cycleGraph`, `twoNullity_adjMatrix_cycleGraph`,
  `twoNullity_parityLapMatrix_cycleGraph`, `bicycleDim_cycleGraph`,
  `twoNullity_parityLapMatrix_cycleGraph_eq_bound`, `twoNullity_adjMatrix_cycleGraph_eq_bound`,
  `eigMultiplicity_adjMatrix_cycleGraph_four_mul_zero`,
  `eigMultiplicity_lapMatrix_cycleGraph_four_mul_two`,
  `eigMultiplicity_signlessLapMatrix_cycleGraph_four_mul_two`,
  `eigMultiplicity_adjMatrix_cycleGraph_four_mul_zero_eq_bound`,
  `eigMultiplicity_lapMatrix_cycleGraph_four_mul_two_eq_bound`,
  `eigMultiplicity_signlessLapMatrix_cycleGraph_four_mul_two_eq_bound`.
- Section 3, paragraph 3 (`main.tex` line 349, odd trees $T$ attaining Eq. (12) and the
  letter-$H$ tree attaining the 2nd inequality of Theorem 0.1):
  `twoNullity_adjMatrix_add_one_of_isTree_of_isOddGraph`,
  `twoNullity_adjMatrix_add_one_eq_bound_of_isTree_of_isOddGraph`, `letterHGraph`,
  `instDecidableRelLetterHGraphAdj`, `letterHGraph_adj`, `connected_letterHGraph`,
  `card_edgeFinset_letterHGraph`, `isTree_letterHGraph`, `isOddGraph_letterHGraph`,
  `twoNullity_adjMatrix_add_one_letterHGraph`, `eigMultiplicity_adjMatrix_letterHGraph_one`,
  `eigMultiplicity_adjMatrix_letterHGraph_one_eq_bound`.
- Section 3, paragraph 4 (`main.tex` line 351, odd complete graphs $K_{2k+1}$ attaining
  Eq. (14) and the 4th inequality of Theorem 0.1):
  `isEvenGraph_complete_odd`, `card_connectedComponent_complete_odd`,
  `parityLapMatrix_add_one_complete_odd`, `twoNullity_parityLapMatrix_add_one_complete_odd`,
  `bicycleDim_complete_odd`, `twoNullity_parityLapMatrix_add_one_complete_odd_eq_bound`,
  `eigMultiplicity_lapMatrix_complete_odd`, `eigMultiplicity_signlessLapMatrix_complete_odd`,
  `eigMultiplicity_lapMatrix_complete_odd_eq_bound`,
  `eigMultiplicity_signlessLapMatrix_complete_odd_eq_bound`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_11643

/-! ### 1. Cycle Graphs $C_k$ ($k \ge 3$) and $C_{4k}$ ($k \ge 1$) -/

section CycleGraphs

private lemma degree_cycleGraph_of_three_le {k : ℕ} (hk : 3 ≤ k) (v : Fin k) :
    (SimpleGraph.cycleGraph k).degree v = 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  exact SimpleGraph.cycleGraph_degree_three_le

/-- Every cycle graph $C_k$ with $k \ge 3$ is an even graph (every vertex has degree $2$). -/
theorem isEvenGraph_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    IsEvenGraph (SimpleGraph.cycleGraph k) := by
  rw [isEvenGraph_iff]
  intro v
  rw [degree_cycleGraph_of_three_le hk v]
  exact even_two

/-- Every cycle graph $C_k$ with $k \ge 3$ has zero odd-degree vertices:
$\mathrm{v}_\mathrm{o}(C_k) = 0$. -/
theorem oddDegCount_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    oddDegCount (SimpleGraph.cycleGraph k) = 0 :=
  (oddDegCount_eq_zero_iff _).mpr (isEvenGraph_cycleGraph hk)

/-- Every cycle graph $C_k$ with $k \ge 3$ has non-even indicator $i(C_k) = 0$. -/
theorem notEvenIndicator_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    notEvenIndicator (SimpleGraph.cycleGraph k) = 0 :=
  notEvenIndicator_eq_zero_of_isEvenGraph (isEvenGraph_cycleGraph hk)

/-- Every cycle graph $C_k$ with $k \ge 3$ is connected. -/
theorem connected_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).Connected := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one

/-- Every cycle graph $C_k$ with $k \ge 3$ has exactly one connected component:
$\mathrm{c}(C_k) = 1$. -/
theorem card_connectedComponent_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    Nat.card (SimpleGraph.cycleGraph k).ConnectedComponent = 1 :=
  SimpleGraph.card_connectedComponent_eq_one_iff.mpr (connected_cycleGraph hk)

/-- Every cycle graph $C_k$ with $k \ge 3$ has exactly one even connected component:
$\mathrm{c}_\mathrm{e}(C_k) = 1$. -/
theorem evenCompCount_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    evenCompCount (SimpleGraph.cycleGraph k) = 1 := by
  rw [evenCompCount_eq_of_isEvenGraph (isEvenGraph_cycleGraph hk),
    card_connectedComponent_cycleGraph hk]

/-- Every cycle graph $C_k$ with $k \ge 3$ has exactly $k$ edges: $\mathrm{e}(C_k) = k$. -/
theorem card_edgeFinset_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).edgeFinset.card = k := by
  have hsum := (SimpleGraph.cycleGraph k).sum_degrees_eq_twice_card_edges
  have hdeg : (∑ v : Fin k, (SimpleGraph.cycleGraph k).degree v) = 2 * k := by
    simp_rw [degree_cycleGraph_of_three_le hk]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  omega

/-- Every cycle graph $C_k$ with $k \ge 3$ has circuit rank $\theta(C_k) = 1$. -/
theorem cyclomaticNumber_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).cyclomaticNumber = 1 := by
  have h := (connected_cycleGraph hk).cyclomaticNumber_add_card_verts
  rw [Fintype.card_fin, card_edgeFinset_cycleGraph hk] at h
  omega

/-- Every cycle graph $C_k$ with $k \ge 3$ is unicyclic. -/
theorem isUnicyclic_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).IsUnicyclic :=
  SimpleGraph.isUnicyclic_iff_connected_and_cyclomaticNumber_eq_one.mpr
    ⟨connected_cycleGraph hk, cyclomaticNumber_cycleGraph hk⟩

/-- Maximum number of pairwise edge-disjoint odd cycles in $C_k$ ($k \ge 3$):
$\tau(C_k) = 0$ if $k$ is even and $\tau(C_k) = 1$ if $k$ is odd. -/
theorem maxDisjointOddCycles_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    maxDisjointOddCycles (SimpleGraph.cycleGraph k) = if Even k then 0 else 1 := by
  have huni := isUnicyclic_cycleGraph hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  let γ₀ : SimpleGraph.SimpleCycle (SimpleGraph.cycleGraph (n + 3)) :=
    SimpleGraph.SimpleCycle.ofWalk (SimpleGraph.cycleGraph.cycle n)
      SimpleGraph.cycleGraph.isCycle_cycle
  have hlen₀ : γ₀.length = n + 3 := by
    rw [SimpleGraph.SimpleCycle.length_ofWalk, SimpleGraph.cycleGraph.length_cycle]
  obtain ⟨γ_u, -, huniq⟩ := huni.existsUnique_simpleCycle
  have hall_eq : ∀ γ : SimpleGraph.SimpleCycle (SimpleGraph.cycleGraph (n + 3)), γ = γ₀ :=
    fun γ ↦ (huniq γ trivial).trans (huniq γ₀ trivial).symm
  by_cases hev : Even (n + 3)
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hev).elim]
    obtain ⟨T, hT, hTcard⟩ :=
      exists_isDisjointOddCycleSet_card_eq (SimpleGraph.cycleGraph (n + 3))
    have hemp : T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro γ hγ
      have hodd : Odd γ.length := ((isDisjointOddCycleSet_iff _ _).mp hT).1 γ hγ
      rw [hall_eq γ, hlen₀] at hodd
      exact Nat.not_even_iff_odd.mpr hodd hev
    rw [← hTcard, hemp, Finset.card_empty]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hev h).elim]
    have hodd : Odd (n + 3) := Nat.not_even_iff_odd.mp hev
    have hle : maxDisjointOddCycles (SimpleGraph.cycleGraph (n + 3)) ≤ 1 := by
      have h := maxDisjointOddCycles_le_cyclomaticNumber (SimpleGraph.cycleGraph (n + 3))
      rwa [cyclomaticNumber_cycleGraph hk] at h
    have hset : IsDisjointOddCycleSet (SimpleGraph.cycleGraph (n + 3)) {γ₀} := by
      rw [isDisjointOddCycleSet_iff]
      refine ⟨fun γ hγ ↦ ?_, ?_⟩
      · rw [Finset.mem_singleton.mp hγ, hlen₀]
        exact hodd
      · rw [Finset.coe_singleton]
        exact Set.pairwiseDisjoint_singleton _ _
    have hge := card_le_maxDisjointOddCycles_of_isDisjointOddCycleSet hset
    rw [Finset.card_singleton] at hge
    omega

private lemma sub_one_ne_add_one_fin_add_three (n : ℕ) (i : Fin (n + 3)) :
    i - 1 ≠ i + 1 := by
  intro h
  have hcard := @SimpleGraph.cycleGraph_degree_three_le n i
  rw [SimpleGraph.cycleGraph_degree_two_le, h,
    Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton] at hcard
  omega

private lemma cycleGraph_adjMatrix_mulVec_apply {R : Type*} [NonAssocSemiring R] (n : ℕ)
    (x : Fin (n + 3) → R) (i : Fin (n + 3)) :
    ((SimpleGraph.cycleGraph (n + 3)).adjMatrix R *ᵥ x) i = x (i - 1) + x (i + 1) := by
  rw [SimpleGraph.adjMatrix_mulVec_apply, SimpleGraph.cycleGraph_neighborFinset,
    Finset.sum_pair (sub_one_ne_add_one_fin_add_three n i)]

private lemma mem_ker_adjMatrix_cycleGraph_zmodTwo_iff (n : ℕ) (x : Fin (n + 3) → ZMod 2) :
    x ∈ LinearMap.ker ((SimpleGraph.cycleGraph (n + 3)).adjMatrix (ZMod 2)).mulVecLin ↔
      ∀ j : Fin (n + 3), x (j + 1 + 1) = x j := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  constructor
  · intro hx j
    have hj := hx (j + 1)
    rw [cycleGraph_adjMatrix_mulVec_apply, Pi.zero_apply, add_sub_cancel_right,
      CharTwo.add_eq_zero] at hj
    exact hj.symm
  · intro hx i
    rw [cycleGraph_adjMatrix_mulVec_apply, Pi.zero_apply, CharTwo.add_eq_zero]
    have hi := hx (i - 1)
    rwa [sub_add_cancel, eq_comm] at hi

private def mkFinAddThree (n t : ℕ) : Fin (n + 3) :=
  ⟨t % (n + 3), Nat.mod_lt t (by omega)⟩

private lemma mkFinAddThree_zero (n : ℕ) : mkFinAddThree n 0 = 0 :=
  Fin.ext (Nat.zero_mod _)

private lemma mkFinAddThree_one (n : ℕ) : mkFinAddThree n 1 = 1 := by
  apply Fin.ext
  rw [mkFinAddThree, Fin.val_one (n + 1)]
  exact Nat.mod_eq_of_lt (by omega)

private lemma mkFinAddThree_self (n : ℕ) : mkFinAddThree n (n + 3) = 0 :=
  Fin.ext (Nat.mod_self (n + 3))

private lemma mkFinAddThree_val (n : ℕ) (i : Fin (n + 3)) : mkFinAddThree n i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private lemma val_add_one_add_one (n : ℕ) (j : Fin (n + 3)) :
    (j + 1 + 1).val = (j.val + 2) % (n + 3) := by
  rw [Fin.val_add, Fin.val_add, Fin.val_one (n + 1), Nat.mod_add_mod, add_assoc]

private lemma mkFinAddThree_add_two (n t : ℕ) :
    mkFinAddThree n (t + 2) = mkFinAddThree n t + 1 + 1 := by
  apply Fin.ext
  rw [val_add_one_add_one, mkFinAddThree, mkFinAddThree, Nat.mod_add_mod]

private lemma ker_adjMatrix_cycleGraph_zmodTwo_natCast (n : ℕ) {x : Fin (n + 3) → ZMod 2}
    (hx : ∀ j : Fin (n + 3), x (j + 1 + 1) = x j) :
    ∀ t : ℕ, x (mkFinAddThree n t) = if t % 2 = 0 then x 0 else x 1
  | 0 => by simp [mkFinAddThree_zero]
  | 1 => by simp [mkFinAddThree_one]
  | t + 2 => by
    rw [mkFinAddThree_add_two, hx, Nat.add_mod_right,
      ker_adjMatrix_cycleGraph_zmodTwo_natCast n hx t]

/-- Binary adjacency $2$-nullity of $C_k$ ($k \ge 3$):
$\text{2-}\eta_A(C_k) = 2$ if $k$ is even and $\text{2-}\eta_A(C_k) = 1$ if $k$ is odd. -/
theorem twoNullity_adjMatrix_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    twoNullity ((SimpleGraph.cycleGraph k).adjMatrix (ZMod 2)) = if Even k then 2 else 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  by_cases hev : Even (n + 3)
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hev).elim]
    have hdvd : 2 ∣ n + 3 := even_iff_two_dvd.mp hev
    let f : ZMod 2 × ZMod 2 → Fin (n + 3) → ZMod 2 :=
      fun p i ↦ if i.val % 2 = 0 then p.1 else p.2
    have hf_ker : ∀ p : ZMod 2 × ZMod 2,
        f p ∈ LinearMap.ker ((SimpleGraph.cycleGraph (n + 3)).adjMatrix (ZMod 2)).mulVecLin := by
      intro p
      rw [mem_ker_adjMatrix_cycleGraph_zmodTwo_iff]
      intro j
      have hval : (j + 1 + 1 : Fin (n + 3)).val % 2 = j.val % 2 := by
        rw [val_add_one_add_one, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]
      simp only [f, hval]
    let e : LinearMap.ker ((SimpleGraph.cycleGraph (n + 3)).adjMatrix (ZMod 2)).mulVecLin ≃ₗ[ZMod 2]
        ZMod 2 × ZMod 2 :=
      { toFun := fun x ↦ (x.1 0, x.1 1)
        invFun := fun p ↦ ⟨f p, hf_ker p⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          ext i
          have hx := (mem_ker_adjMatrix_cycleGraph_zmodTwo_iff n x.1).mp x.2
          have hi := ker_adjMatrix_cycleGraph_zmodTwo_natCast n hx i.val
          rw [mkFinAddThree_val] at hi
          exact hi.symm
        right_inv := fun ⟨a, b⟩ ↦ by simp [f]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [twoNullity_def, LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_self]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hev h).elim]
    have hodd : Odd (n + 3) := Nat.not_even_iff_odd.mp hev
    have hmod1 : (n + 3) % 2 = 1 := Nat.odd_iff.mp hodd
    have hf_ker : ∀ c : ZMod 2, (fun _ : Fin (n + 3) ↦ c) ∈
        LinearMap.ker ((SimpleGraph.cycleGraph (n + 3)).adjMatrix (ZMod 2)).mulVecLin := by
      intro c
      rw [mem_ker_adjMatrix_cycleGraph_zmodTwo_iff]
      intro _
      rfl
    let e : LinearMap.ker ((SimpleGraph.cycleGraph (n + 3)).adjMatrix (ZMod 2)).mulVecLin ≃ₗ[ZMod 2]
        ZMod 2 :=
      { toFun := fun x ↦ x.1 0
        invFun := fun c ↦ ⟨fun _ ↦ c, hf_ker c⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          ext i
          have hx := (mem_ker_adjMatrix_cycleGraph_zmodTwo_iff n x.1).mp x.2
          have hwrap := ker_adjMatrix_cycleGraph_zmodTwo_natCast n hx (n + 3)
          rw [mkFinAddThree_self, hmod1] at hwrap
          simp only [one_ne_zero, ↓reduceIte] at hwrap
          have hi := ker_adjMatrix_cycleGraph_zmodTwo_natCast n hx i.val
          rw [mkFinAddThree_val, ← hwrap, ite_self] at hi
          exact hi.symm
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [twoNullity_def, LinearEquiv.finrank_eq e, Module.finrank_self]

/-- Parity-Laplacian $2$-nullity of $C_k$ ($k \ge 3$):
$\text{2-}\eta_P(C_k) = 2$ if $k$ is even and $\text{2-}\eta_P(C_k) = 1$ if $k$ is odd. -/
theorem twoNullity_parityLapMatrix_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    twoNullity (parityLapMatrix (SimpleGraph.cycleGraph k)) = if Even k then 2 else 1 := by
  rw [parityLapMatrix_eq_adjMatrix_of_isEvenGraph (isEvenGraph_cycleGraph hk),
    twoNullity_adjMatrix_cycleGraph hk]

/-- Bicycle-space dimension of $C_k$ ($k \ge 3$):
$\beta(C_k) = 1$ if $k$ is even and $\beta(C_k) = 0$ if $k$ is odd. -/
theorem bicycleDim_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    bicycleDim (SimpleGraph.cycleGraph k) = if Even k then 1 else 0 := by
  have h := twoNullity_parityLapMatrix (SimpleGraph.cycleGraph k)
  rw [twoNullity_parityLapMatrix_cycleGraph hk, card_connectedComponent_cycleGraph hk] at h
  split_ifs at h ⊢ <;> omega

/-- Every cycle graph $C_k$ ($k \ge 3$) attains the parity-Laplacian $2$-nullity bound with
equality: $\text{2-}\eta_P(C_k) = \theta(C_k) - \tau(C_k) + \mathrm{c}(C_k)$. -/
theorem twoNullity_parityLapMatrix_cycleGraph_eq_bound {k : ℕ} (hk : 3 ≤ k) :
    twoNullity (parityLapMatrix (SimpleGraph.cycleGraph k)) =
      (SimpleGraph.cycleGraph k).cyclomaticNumber -
        maxDisjointOddCycles (SimpleGraph.cycleGraph k) +
        Nat.card (SimpleGraph.cycleGraph k).ConnectedComponent := by
  rw [twoNullity_parityLapMatrix_cycleGraph hk, cyclomaticNumber_cycleGraph hk,
    maxDisjointOddCycles_cycleGraph hk, card_connectedComponent_cycleGraph hk]
  split_ifs <;> omega

/-- Every cycle graph $C_k$ ($k \ge 3$) attains the general binary adjacency $2$-nullity bound
with equality: $\text{2-}\eta_A(C_k) = \theta(C_k) - \tau(C_k) + \mathrm{v}_\mathrm{o}(C_k) +
2\mathrm{c}_\mathrm{e}(C_k) - \mathrm{c}(C_k) + 2 i(C_k)$. -/
theorem twoNullity_adjMatrix_cycleGraph_eq_bound {k : ℕ} (hk : 3 ≤ k) :
    twoNullity ((SimpleGraph.cycleGraph k).adjMatrix (ZMod 2)) =
      (SimpleGraph.cycleGraph k).cyclomaticNumber -
        maxDisjointOddCycles (SimpleGraph.cycleGraph k) +
        oddDegCount (SimpleGraph.cycleGraph k) +
        2 * evenCompCount (SimpleGraph.cycleGraph k) -
        Nat.card (SimpleGraph.cycleGraph k).ConnectedComponent +
        2 * notEvenIndicator (SimpleGraph.cycleGraph k) := by
  rw [twoNullity_adjMatrix_cycleGraph hk, cyclomaticNumber_cycleGraph hk,
    maxDisjointOddCycles_cycleGraph hk, oddDegCount_cycleGraph hk, evenCompCount_cycleGraph hk,
    card_connectedComponent_cycleGraph hk, notEvenIndicator_cycleGraph hk]
  split_ifs <;> omega

/-! #### Eigenvalue Multiplicities and Exact Attainment on $C_{4k}$ ($k \ge 1$) -/

private lemma mem_ker_adjMatrix_cycleGraph_real_iff (n : ℕ) (x : Fin (n + 3) → ℝ) :
    x ∈ LinearMap.ker ((SimpleGraph.cycleGraph (n + 3)).adjMatrix ℝ).mulVecLin ↔
      ∀ j : Fin (n + 3), x (j + 1 + 1) = -x j := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  constructor
  · intro hx j
    have hj := hx (j + 1)
    rw [cycleGraph_adjMatrix_mulVec_apply, Pi.zero_apply, add_sub_cancel_right] at hj
    linarith
  · intro hx i
    rw [cycleGraph_adjMatrix_mulVec_apply, Pi.zero_apply]
    have hi := hx (i - 1)
    rw [sub_add_cancel] at hi
    linarith

private lemma ker_adjMatrix_cycleGraph_real_natCast (n : ℕ) {x : Fin (n + 3) → ℝ}
    (hx : ∀ j : Fin (n + 3), x (j + 1 + 1) = -x j) :
    ∀ t : ℕ, x (mkFinAddThree n t) =
      if t % 4 = 0 then x 0 else if t % 4 = 1 then x 1 else if t % 4 = 2 then -x 0 else -x 1
  | 0 => by simp [mkFinAddThree_zero]
  | 1 => by simp [mkFinAddThree_one]
  | t + 2 => by
    rw [mkFinAddThree_add_two, hx, ker_adjMatrix_cycleGraph_real_natCast n hx t]
    have hr : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hr with h0 | h1 | h2 | h3
    · have h0' : (t + 2) % 4 = 2 := by omega
      simp [h0, h0']
    · have h1' : (t + 2) % 4 = 3 := by omega
      simp [h1, h1']
    · have h2' : (t + 2) % 4 = 0 := by omega
      simp [h2, h2']
    · have h3' : (t + 2) % 4 = 1 := by omega
      simp [h3, h3']

private lemma realNullity_adjMatrix_cycleGraph_of_four_dvd {m : ℕ} (hm : 3 ≤ m) (h4 : 4 ∣ m) :
    realNullity ((SimpleGraph.cycleGraph m).adjMatrix ℝ) = 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  let g : ℝ × ℝ → Fin (n + 3) → ℝ := fun p i ↦
    if i.val % 4 = 0 then p.1 else if i.val % 4 = 1 then p.2 else if i.val % 4 = 2 then -p.1
      else -p.2
  have hg_ker : ∀ p : ℝ × ℝ,
      g p ∈ LinearMap.ker ((SimpleGraph.cycleGraph (n + 3)).adjMatrix ℝ).mulVecLin := by
    intro p
    rw [mem_ker_adjMatrix_cycleGraph_real_iff]
    intro j
    have hval : (j + 1 + 1 : Fin (n + 3)).val % 4 = (j.val + 2) % 4 := by
      rw [val_add_one_add_one, Nat.mod_mod_of_dvd _ h4]
    simp only [g, hval]
    have hr : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
    rcases hr with h0 | h1 | h2 | h3
    · have h0' : (j.val + 2) % 4 = 2 := by omega
      simp [h0, h0']
    · have h1' : (j.val + 2) % 4 = 3 := by omega
      simp [h1, h1']
    · have h2' : (j.val + 2) % 4 = 0 := by omega
      simp [h2, h2']
    · have h3' : (j.val + 2) % 4 = 1 := by omega
      simp [h3, h3']
  let e : LinearMap.ker ((SimpleGraph.cycleGraph (n + 3)).adjMatrix ℝ).mulVecLin ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x ↦ (x.1 0, x.1 1)
      invFun := fun p ↦ ⟨g p, hg_ker p⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        ext i
        have hx := (mem_ker_adjMatrix_cycleGraph_real_iff n x.1).mp x.2
        have hi := ker_adjMatrix_cycleGraph_real_natCast n hx i.val
        rw [mkFinAddThree_val] at hi
        exact hi.symm
      right_inv := fun ⟨a, b⟩ ↦ by simp [g]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [realNullity_def, LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_self]

private lemma realNullity_neg {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    realNullity (-M) = realNullity M := by
  have hker : LinearMap.ker (-M).mulVecLin = LinearMap.ker M.mulVecLin := by
    ext x
    simp
  rw [realNullity_def, realNullity_def, hker]

private lemma degMatrix_cycleGraph_real {m : ℕ} (hm : 3 ≤ m) :
    (SimpleGraph.cycleGraph m).degMatrix ℝ = (2 : ℝ) • 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [SimpleGraph.degMatrix, degree_cycleGraph_of_three_le hm]
  · simp [SimpleGraph.degMatrix, hij]

/-- For every $k \ge 1$, the real adjacency matrix of $C_{4k}$ has eigenvalue $0$ of multiplicity
$m_A(C_{4k}, 0) = 2$. -/
theorem eigMultiplicity_adjMatrix_cycleGraph_four_mul_zero {k : ℕ} (hk : 1 ≤ k) :
    eigMultiplicity ((SimpleGraph.cycleGraph (4 * k)).adjMatrix ℝ) 0 = 2 := by
  rw [eigMultiplicity_zero_eq_realNullity_of_isSymm (SimpleGraph.isSymm_adjMatrix _)]
  exact realNullity_adjMatrix_cycleGraph_of_four_dvd (by omega) ⟨k, rfl⟩

/-- For every $k \ge 1$, the real Laplacian matrix of $C_{4k}$ has eigenvalue $2$ of multiplicity
$m_L(C_{4k}, 2) = 2$. -/
theorem eigMultiplicity_lapMatrix_cycleGraph_four_mul_two {k : ℕ} (hk : 1 ≤ k) :
    eigMultiplicity ((SimpleGraph.cycleGraph (4 * k)).lapMatrix ℝ) 2 = 2 := by
  have hm : 3 ≤ 4 * k := by omega
  rw [eigMultiplicity_eq_realNullity_of_isSymm (SimpleGraph.isSymm_lapMatrix ℝ _) 2]
  have hmat : (SimpleGraph.cycleGraph (4 * k)).lapMatrix ℝ - (2 : ℝ) • 1 =
      -(SimpleGraph.cycleGraph (4 * k)).adjMatrix ℝ := by
    rw [SimpleGraph.lapMatrix, degMatrix_cycleGraph_real hm, sub_sub_cancel_left]
  rw [hmat, realNullity_neg]
  exact realNullity_adjMatrix_cycleGraph_of_four_dvd hm ⟨k, rfl⟩

/-- For every $k \ge 1$, the real signless Laplacian matrix of $C_{4k}$ has eigenvalue $2$ of
multiplicity $m_Q(C_{4k}, 2) = 2$. -/
theorem eigMultiplicity_signlessLapMatrix_cycleGraph_four_mul_two {k : ℕ} (hk : 1 ≤ k) :
    eigMultiplicity ((SimpleGraph.cycleGraph (4 * k)).signlessLapMatrix ℝ) 2 = 2 := by
  have hm : 3 ≤ 4 * k := by omega
  rw [eigMultiplicity_eq_realNullity_of_isSymm (SimpleGraph.isSymm_signlessLapMatrix _ ℝ) 2]
  have hmat : (SimpleGraph.cycleGraph (4 * k)).signlessLapMatrix ℝ - (2 : ℝ) • 1 =
      (SimpleGraph.cycleGraph (4 * k)).adjMatrix ℝ := by
    rw [SimpleGraph.signlessLapMatrix_def, degMatrix_cycleGraph_real hm, add_sub_cancel_left]
  rw [hmat]
  exact realNullity_adjMatrix_cycleGraph_of_four_dvd hm ⟨k, rfl⟩

/-- Exact attainment of the even-eigenvalue adjacency multiplicity bound on $C_{4k}$ ($k \ge 1$)
at $\lambda = 0$: $m_A(C_{4k}, 0) = \theta(C_{4k}) - \tau(C_{4k}) + \mathrm{v}_\mathrm{o}(C_{4k})
+ 2\mathrm{c}_\mathrm{e}(C_{4k}) - \mathrm{c}(C_{4k}) + 2 i(C_{4k})$. -/
theorem eigMultiplicity_adjMatrix_cycleGraph_four_mul_zero_eq_bound {k : ℕ} (hk : 1 ≤ k) :
    eigMultiplicity ((SimpleGraph.cycleGraph (4 * k)).adjMatrix ℝ) 0 =
      (SimpleGraph.cycleGraph (4 * k)).cyclomaticNumber -
        maxDisjointOddCycles (SimpleGraph.cycleGraph (4 * k)) +
        oddDegCount (SimpleGraph.cycleGraph (4 * k)) +
        2 * evenCompCount (SimpleGraph.cycleGraph (4 * k)) -
        Nat.card (SimpleGraph.cycleGraph (4 * k)).ConnectedComponent +
        2 * notEvenIndicator (SimpleGraph.cycleGraph (4 * k)) := by
  have hm : 3 ≤ 4 * k := by omega
  have hev : Even (4 * k) := ⟨2 * k, by omega⟩
  rw [eigMultiplicity_adjMatrix_cycleGraph_four_mul_zero hk,
    ← twoNullity_adjMatrix_cycleGraph_eq_bound hm, twoNullity_adjMatrix_cycleGraph hm,
    ite_eq_left_iff.mpr fun hnot ↦ (hnot hev).elim]

/-- Exact attainment of the even-eigenvalue Laplacian multiplicity bound on $C_{4k}$ ($k \ge 1$)
at $\lambda = 2$: $m_L(C_{4k}, 2) = \theta(C_{4k}) - \tau(C_{4k}) + \mathrm{c}(C_{4k})$. -/
theorem eigMultiplicity_lapMatrix_cycleGraph_four_mul_two_eq_bound {k : ℕ} (hk : 1 ≤ k) :
    eigMultiplicity ((SimpleGraph.cycleGraph (4 * k)).lapMatrix ℝ) 2 =
      (SimpleGraph.cycleGraph (4 * k)).cyclomaticNumber -
        maxDisjointOddCycles (SimpleGraph.cycleGraph (4 * k)) +
        Nat.card (SimpleGraph.cycleGraph (4 * k)).ConnectedComponent := by
  have hm : 3 ≤ 4 * k := by omega
  have hev : Even (4 * k) := ⟨2 * k, by omega⟩
  rw [eigMultiplicity_lapMatrix_cycleGraph_four_mul_two hk,
    ← twoNullity_parityLapMatrix_cycleGraph_eq_bound hm, twoNullity_parityLapMatrix_cycleGraph hm,
    ite_eq_left_iff.mpr fun hnot ↦ (hnot hev).elim]

/-- Exact attainment of the even-eigenvalue signless Laplacian multiplicity bound on $C_{4k}$
($k \ge 1$) at $\lambda = 2$:
$m_Q(C_{4k}, 2) = \theta(C_{4k}) - \tau(C_{4k}) + \mathrm{c}(C_{4k})$. -/
theorem eigMultiplicity_signlessLapMatrix_cycleGraph_four_mul_two_eq_bound {k : ℕ} (hk : 1 ≤ k) :
    eigMultiplicity ((SimpleGraph.cycleGraph (4 * k)).signlessLapMatrix ℝ) 2 =
      (SimpleGraph.cycleGraph (4 * k)).cyclomaticNumber -
        maxDisjointOddCycles (SimpleGraph.cycleGraph (4 * k)) +
        Nat.card (SimpleGraph.cycleGraph (4 * k)).ConnectedComponent := by
  have hm : 3 ≤ 4 * k := by omega
  have hev : Even (4 * k) := ⟨2 * k, by omega⟩
  rw [eigMultiplicity_signlessLapMatrix_cycleGraph_four_mul_two hk,
    ← twoNullity_parityLapMatrix_cycleGraph_eq_bound hm, twoNullity_parityLapMatrix_cycleGraph hm,
    ite_eq_left_iff.mpr fun hnot ↦ (hnot hev).elim]

end CycleGraphs

/-! ### 2. Odd Trees $T$ and the $6$-Vertex Letter-$H$ Tree -/

section OddTreesAndLetterH

private lemma const_one_mem_ker_adjMatrix_add_one_of_isOddGraph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hOdd : IsOddGraph G) :
    (fun _ : V ↦ (1 : ZMod 2)) ∈ LinearMap.ker (G.adjMatrix (ZMod 2) + 1).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  ext v
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, SimpleGraph.adjMatrix_mulVec_apply,
    Pi.add_apply, Pi.zero_apply, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    nsmul_eq_mul, mul_one]
  have hv : Odd (G.degree v) := (isOddGraph_iff G).mp hOdd v
  rw [ZMod.natCast_eq_one_iff_odd.mpr hv, CharTwo.add_self_eq_zero]

/-- Every finite odd tree $T$ has closed-neighborhood $2$-nullity
$\text{2-}\eta_{A + I}(T) = 1$. -/
theorem twoNullity_adjMatrix_add_one_of_isTree_of_isOddGraph {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hTree : T.IsTree)
    (hOdd : IsOddGraph T) :
    twoNullity (T.adjMatrix (ZMod 2) + 1) = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨v₀⟩ := hTree.connected.nonempty
  have hmem := const_one_mem_ker_adjMatrix_add_one_of_isOddGraph hOdd
  let φ : ZMod 2 →ₗ[ZMod 2] LinearMap.ker (T.adjMatrix (ZMod 2) + 1).mulVecLin :=
    { toFun := fun c ↦ c • ⟨fun _ ↦ 1, hmem⟩
      map_add' := fun a b ↦ add_smul a b _
      map_smul' := fun a b ↦ mul_smul a b _ }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hv := congrFun (congrArg Subtype.val hab) v₀
    simpa [φ] using hv
  have hge : 1 ≤ twoNullity (T.adjMatrix (ZMod 2) + 1) := by
    rw [twoNullity_def, ← Module.finrank_self (ZMod 2)]
    exact LinearMap.finrank_le_finrank_of_injective hφ_inj
  have hle := twoNullity_adjMatrix_add_one_le T
  rw [hTree.cyclomaticNumber_eq_zero, Nat.zero_sub, (evenDegCount_eq_zero_iff T).mpr hOdd,
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr hTree.connected] at hle
  omega

/-- Every finite odd tree $T$ attains the general $2$-nullity upper bound on $A(T) + I$ with
equality:
$\text{2-}\eta_{A + I}(T) = \theta(T) - \tau(T) + \mathrm{v}_\mathrm{e}(T) + \mathrm{c}(T)$. -/
theorem twoNullity_adjMatrix_add_one_eq_bound_of_isTree_of_isOddGraph {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hTree : T.IsTree)
    (hOdd : IsOddGraph T) :
    twoNullity (T.adjMatrix (ZMod 2) + 1) =
      T.cyclomaticNumber - maxDisjointOddCycles T + evenDegCount T +
        Nat.card T.ConnectedComponent := by
  rw [twoNullity_adjMatrix_add_one_of_isTree_of_isOddGraph hTree hOdd,
    hTree.cyclomaticNumber_eq_zero, Nat.zero_sub, (evenDegCount_eq_zero_iff T).mpr hOdd,
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr hTree.connected]

/-- The $6$-vertex tree in the shape of the letter $H$ on `Fin 6`, with left vertical stroke
`{0, 1}` and `{2, 1}`, crossbar `{1, 4}`, and right vertical stroke `{3, 4}` and `{5, 4}`. -/
@[expose, nolint defsWithUnderscore] def letterHGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 1) ∨ s(u, v) = s(1, 4) ∨
      s(u, v) = s(3, 4) ∨ s(u, v) = s(5, 4)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

@[nolint defsWithUnderscore]
instance instDecidableRelLetterHGraphAdj : DecidableRel letterHGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 1) ∨ s(u, v) = s(1, 4) ∨
      s(u, v) = s(3, 4) ∨ s(u, v) = s(5, 4)))

@[simp, grind =]
theorem letterHGraph_adj (u v : Fin 6) :
    letterHGraph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 1) ∨ s(u, v) = s(1, 4) ∨
        s(u, v) = s(3, 4) ∨ s(u, v) = s(5, 4) := Iff.rfl

/-- `letterHGraph` is connected. -/
theorem connected_letterHGraph : letterHGraph.Connected := by
  have hreach : ∀ v : Fin 6, letterHGraph.Reachable 1 v := by
    have h10 : letterHGraph.Adj 1 0 := by decide
    have h12 : letterHGraph.Adj 1 2 := by decide
    have h14 : letterHGraph.Adj 1 4 := by decide
    have h43 : letterHGraph.Adj 4 3 := by decide
    have h45 : letterHGraph.Adj 4 5 := by decide
    intro v
    fin_cases v
    · exact h10.reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact h12.reachable
    · exact h14.reachable.trans h43.reachable
    · exact h14.reachable
    · exact h14.reachable.trans h45.reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- `letterHGraph` has $5$ edges. -/
theorem card_edgeFinset_letterHGraph : letterHGraph.edgeFinset.card = 5 := by
  decide

/-- `letterHGraph` is a tree. -/
theorem isTree_letterHGraph : letterHGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_letterHGraph, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, card_edgeFinset_letterHGraph,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `letterHGraph` is an odd graph (vertex degrees $1, 3, 1, 1, 3, 1$). -/
theorem isOddGraph_letterHGraph : IsOddGraph letterHGraph := by
  rw [isOddGraph_iff]
  intro v
  fin_cases v <;> decide

/-- The closed-neighborhood matrix of `letterHGraph` over $\mathbb{F}_2$ has $2$-nullity $1$. -/
theorem twoNullity_adjMatrix_add_one_letterHGraph :
    twoNullity (letterHGraph.adjMatrix (ZMod 2) + 1) = 1 :=
  twoNullity_adjMatrix_add_one_of_isTree_of_isOddGraph isTree_letterHGraph isOddGraph_letterHGraph

private lemma mem_ker_adjMatrix_sub_one_letterHGraph_iff (x : Fin 6 → ℝ) :
    x ∈ LinearMap.ker (letterHGraph.adjMatrix ℝ - 1).mulVecLin ↔
      x 1 = x 0 ∧ x 2 = x 0 ∧ x 3 = -x 0 ∧ x 4 = -x 0 ∧ x 5 = -x 0 := by
  have hnb0 : letterHGraph.neighborFinset 0 = {1} := by decide
  have hnb1 : letterHGraph.neighborFinset 1 = {0, 2, 4} := by decide
  have hnb2 : letterHGraph.neighborFinset 2 = {1} := by decide
  have hnb3 : letterHGraph.neighborFinset 3 = {4} := by decide
  have hnb4 : letterHGraph.neighborFinset 4 = {1, 3, 5} := by decide
  have hnb5 : letterHGraph.neighborFinset 5 = {4} := by decide
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  constructor
  · intro hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    have h4 := hx 4
    have h5 := hx 5
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, SimpleGraph.adjMatrix_mulVec_apply,
      Pi.sub_apply, Pi.zero_apply] at h0 h1 h2 h3 h4 h5
    rw [hnb0, Finset.sum_singleton] at h0
    rw [hnb1, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h1
    rw [hnb2, Finset.sum_singleton] at h2
    rw [hnb3, Finset.sum_singleton] at h3
    rw [hnb4, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h4
    rw [hnb5, Finset.sum_singleton] at h5
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx1, hx2, hx3, hx4, hx5⟩ i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, SimpleGraph.adjMatrix_mulVec_apply,
      Pi.sub_apply, Pi.zero_apply]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hnb0, Finset.sum_singleton]; linarith
    · rw [hnb1, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; linarith
    · rw [hnb2, Finset.sum_singleton]; linarith
    · rw [hnb3, Finset.sum_singleton]; linarith
    · rw [hnb4, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; linarith
    · rw [hnb5, Finset.sum_singleton]; linarith

/-- The real adjacency matrix of the $6$-vertex letter-$H$ tree `letterHGraph` has eigenvalue $1$
of multiplicity $m_A(H, 1) = 1$. -/
theorem eigMultiplicity_adjMatrix_letterHGraph_one :
    eigMultiplicity (letterHGraph.adjMatrix ℝ) 1 = 1 := by
  rw [eigMultiplicity_eq_realNullity_of_isSymm letterHGraph.isSymm_adjMatrix 1, one_smul]
  let w : Fin 6 → ℝ := fun i ↦ if i.val < 3 then 1 else -1
  have hw_ker : ∀ c : ℝ, c • w ∈ LinearMap.ker (letterHGraph.adjMatrix ℝ - 1).mulVecLin := by
    intro c
    rw [mem_ker_adjMatrix_sub_one_letterHGraph_iff]
    change c * w 1 = c * w 0 ∧ c * w 2 = c * w 0 ∧ c * w 3 = -(c * w 0) ∧
      c * w 4 = -(c * w 0) ∧ c * w 5 = -(c * w 0)
    simp only [w, Fin.val_zero, Fin.val_one, Fin.val_two]
    have hv3 : (3 : Fin 6).val = 3 := rfl
    have hv4 : (4 : Fin 6).val = 4 := rfl
    have hv5 : (5 : Fin 6).val = 5 := rfl
    rw [hv3, hv4, hv5]
    norm_num
  let e : LinearMap.ker (letterHGraph.adjMatrix ℝ - 1).mulVecLin ≃ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.1 0
      invFun := fun c ↦ ⟨c • w, hw_ker c⟩
      left_inv := fun x ↦ by
        rcases (mem_ker_adjMatrix_sub_one_letterHGraph_iff x.1).mp x.2 with
          ⟨hx1, hx2, hx3, hx4, hx5⟩
        apply Subtype.ext
        ext i
        change x.1 0 * w i = x.1 i
        fin_cases i
        · simp [w]
        · simp [w, hx1]
        · simp [w, hx2]
        · simp [w, hx3]
        · simp [w, hx4]
        · simp [w, hx5]
      right_inv := fun c ↦ by simp [w]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [realNullity_def, LinearEquiv.finrank_eq e, Module.finrank_self]

/-- Exact attainment of the odd-eigenvalue adjacency multiplicity bound on `letterHGraph` at
$\lambda = 1$: $m_A(H, 1) = \theta(H) - \tau(H) + \mathrm{v}_\mathrm{e}(H) + \mathrm{c}(H)$. -/
theorem eigMultiplicity_adjMatrix_letterHGraph_one_eq_bound :
    eigMultiplicity (letterHGraph.adjMatrix ℝ) 1 =
      letterHGraph.cyclomaticNumber - maxDisjointOddCycles letterHGraph +
        evenDegCount letterHGraph + Nat.card letterHGraph.ConnectedComponent := by
  rw [eigMultiplicity_adjMatrix_letterHGraph_one,
    ← twoNullity_adjMatrix_add_one_eq_bound_of_isTree_of_isOddGraph isTree_letterHGraph
      isOddGraph_letterHGraph,
    twoNullity_adjMatrix_add_one_letterHGraph]

end OddTreesAndLetterH

/-! ### 3. Odd Complete Graphs $K_{2k+1}$ -/

section OddCompleteGraphs

private lemma finrank_ker_allOnesMatrix {F : Type*} [Field F] (m : ℕ) :
    Module.finrank F (LinearMap.ker (Matrix.of fun _ _ : Fin (m + 1) ↦ (1 : F)).mulVecLin) =
      m := by
  let J : Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.of fun _ _ ↦ (1 : F)
  let σ : (Fin (m + 1) → F) →ₗ[F] F :=
    { toFun := fun x ↦ ∑ j : Fin (m + 1), x j
      map_add' := fun x y ↦ Finset.sum_add_distrib
      map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
  have hker : LinearMap.ker J.mulVecLin = LinearMap.ker σ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
    constructor
    · intro hx
      have h0 := hx 0
      simpa [J, σ, Matrix.mulVec, dotProduct] using h0
    · intro hx i
      simpa [J, σ, Matrix.mulVec, dotProduct] using hx
  have hsurj : LinearMap.range σ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨Pi.single 0 c, ?_⟩
    simp [σ]
  have hrn := LinearMap.finrank_range_add_finrank_ker σ
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrn
  rw [hker]
  omega

private lemma degree_complete_odd (k : ℕ) (v : Fin (2 * k + 1)) :
    (⊤ : SimpleGraph (Fin (2 * k + 1))).degree v = 2 * k := by
  have h := SimpleGraph.IsRegularOfDegree.top (V := Fin (2 * k + 1)) v
  rw [Fintype.card_fin] at h
  omega

/-- Every odd-order complete graph $K_{2k+1}$ (`⊤ : SimpleGraph (Fin (2 * k + 1))`) is an even
graph (every vertex has degree $2k$). -/
theorem isEvenGraph_complete_odd (k : ℕ) :
    IsEvenGraph (⊤ : SimpleGraph (Fin (2 * k + 1))) := by
  rw [isEvenGraph_iff]
  intro v
  rw [degree_complete_odd]
  exact ⟨k, by omega⟩

/-- Every odd-order complete graph $K_{2k+1}$ is connected and therefore has $\mathrm{c}(K_{2k+1})
= 1$. -/
theorem card_connectedComponent_complete_odd (k : ℕ) :
    Nat.card (⊤ : SimpleGraph (Fin (2 * k + 1))).ConnectedComponent = 1 :=
  SimpleGraph.card_connectedComponent_eq_one_iff.mpr SimpleGraph.connected_top

/-- For every $k \in \mathbb{N}$, the shifted parity Laplacian $P(K_{2k+1}) + I$ over
$\mathbb{F}_2$ equals the $(2k + 1) \times (2k + 1)$ all-ones matrix. -/
theorem parityLapMatrix_add_one_complete_odd (k : ℕ) :
    parityLapMatrix (⊤ : SimpleGraph (Fin (2 * k + 1))) + 1 =
      Matrix.of fun _ _ ↦ (1 : ZMod 2) := by
  rw [parityLapMatrix_eq_adjMatrix_of_isEvenGraph (isEvenGraph_complete_odd k)]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- For every $k \in \mathbb{N}$, $\text{2-}\eta_{P + I}(K_{2k+1}) = 2k$. -/
theorem twoNullity_parityLapMatrix_add_one_complete_odd (k : ℕ) :
    twoNullity (parityLapMatrix (⊤ : SimpleGraph (Fin (2 * k + 1))) + 1) = 2 * k := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [parityLapMatrix_add_one_complete_odd, twoNullity_def]
  exact finrank_ker_allOnesMatrix (2 * k)

/-- Every odd-order complete graph $K_{2k+1}$ has trivial bicycle space:
$\beta(K_{2k+1}) = 0$. -/
theorem bicycleDim_complete_odd (k : ℕ) :
    bicycleDim (⊤ : SimpleGraph (Fin (2 * k + 1))) = 0 := by
  have hle := twoNullity_parityLapMatrix_add_one_le_int (⊤ : SimpleGraph (Fin (2 * k + 1)))
  rw [twoNullity_parityLapMatrix_add_one_complete_odd, Fintype.card_fin,
    card_connectedComponent_complete_odd] at hle
  omega

/-- Every odd-order complete graph $K_{2k+1}$ attains the $2$-nullity bound on $P(G) + I$ with
equality:
$\text{2-}\eta_{P + I}(K_{2k+1}) = \mathrm{v}(K_{2k+1}) - \beta(K_{2k+1}) -
\mathrm{c}(K_{2k+1})$. -/
theorem twoNullity_parityLapMatrix_add_one_complete_odd_eq_bound (k : ℕ) :
    twoNullity (parityLapMatrix (⊤ : SimpleGraph (Fin (2 * k + 1))) + 1) =
      Fintype.card (Fin (2 * k + 1)) - bicycleDim (⊤ : SimpleGraph (Fin (2 * k + 1))) -
        Nat.card (⊤ : SimpleGraph (Fin (2 * k + 1))).ConnectedComponent := by
  rw [twoNullity_parityLapMatrix_add_one_complete_odd, Fintype.card_fin, bicycleDim_complete_odd,
    card_connectedComponent_complete_odd]
  omega

/-- For every $k \in \mathbb{N}$, the real Laplacian matrix of $K_{2k+1}$ has eigenvalue
$2k + 1$ of multiplicity $m_L(K_{2k+1}, 2k + 1) = 2k$. -/
theorem eigMultiplicity_lapMatrix_complete_odd (k : ℕ) :
    eigMultiplicity ((⊤ : SimpleGraph (Fin (2 * k + 1))).lapMatrix ℝ) ((2 * k + 1 : ℤ) : ℝ) =
      2 * k := by
  rw [eigMultiplicity_eq_realNullity_of_isSymm (SimpleGraph.isSymm_lapMatrix ℝ _)]
  have hmat : (⊤ : SimpleGraph (Fin (2 * k + 1))).lapMatrix ℝ - ((2 * k + 1 : ℤ) : ℝ) • 1 =
      -Matrix.of fun _ _ ↦ (1 : ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hno : ¬(⊤ : SimpleGraph (Fin (2 * k + 1))).Adj i i :=
        (⊤ : SimpleGraph (Fin (2 * k + 1))).loopless.irrefl i
      rw [Matrix.sub_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply_eq, degree_complete_odd, SimpleGraph.adjMatrix_apply,
        ite_eq_right_iff.mpr fun h ↦ (hno h).elim, sub_zero, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.neg_apply, Matrix.of_apply]
      push_cast
      ring
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij]
  rw [hmat, realNullity_neg, realNullity_def]
  exact finrank_ker_allOnesMatrix (2 * k)

/-- For every $k \in \mathbb{N}$, the real signless Laplacian matrix of $K_{2k+1}$ has eigenvalue
$2k - 1$ of multiplicity $m_Q(K_{2k+1}, 2k - 1) = 2k$. -/
theorem eigMultiplicity_signlessLapMatrix_complete_odd (k : ℕ) :
    eigMultiplicity ((⊤ : SimpleGraph (Fin (2 * k + 1))).signlessLapMatrix ℝ)
        ((2 * k - 1 : ℤ) : ℝ) =
      2 * k := by
  rw [eigMultiplicity_eq_realNullity_of_isSymm (SimpleGraph.isSymm_signlessLapMatrix _ ℝ)]
  have hmat :
      (⊤ : SimpleGraph (Fin (2 * k + 1))).signlessLapMatrix ℝ - ((2 * k - 1 : ℤ) : ℝ) • 1 =
        Matrix.of fun _ _ ↦ (1 : ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.sub_apply, SimpleGraph.signlessLapMatrix_apply_eq, degree_complete_odd,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply]
      push_cast
      ring
    · simp [hij]
  rw [hmat, realNullity_def]
  exact finrank_ker_allOnesMatrix (2 * k)

/-- Exact attainment of the odd-eigenvalue Laplacian multiplicity bound on $K_{2k+1}$ at
$\lambda = 2k + 1$:
$m_L(K_{2k+1}, 2k + 1) = \mathrm{v}(K_{2k+1}) - \beta(K_{2k+1}) - \mathrm{c}(K_{2k+1})$. -/
theorem eigMultiplicity_lapMatrix_complete_odd_eq_bound (k : ℕ) :
    eigMultiplicity ((⊤ : SimpleGraph (Fin (2 * k + 1))).lapMatrix ℝ) ((2 * k + 1 : ℤ) : ℝ) =
      Fintype.card (Fin (2 * k + 1)) - bicycleDim (⊤ : SimpleGraph (Fin (2 * k + 1))) -
        Nat.card (⊤ : SimpleGraph (Fin (2 * k + 1))).ConnectedComponent := by
  rw [eigMultiplicity_lapMatrix_complete_odd, Fintype.card_fin, bicycleDim_complete_odd,
    card_connectedComponent_complete_odd]
  omega

/-- Exact attainment of the odd-eigenvalue signless Laplacian multiplicity bound on $K_{2k+1}$ at
$\lambda = 2k - 1$:
$m_Q(K_{2k+1}, 2k - 1) = \mathrm{v}(K_{2k+1}) - \beta(K_{2k+1}) - \mathrm{c}(K_{2k+1})$. -/
theorem eigMultiplicity_signlessLapMatrix_complete_odd_eq_bound (k : ℕ) :
    eigMultiplicity ((⊤ : SimpleGraph (Fin (2 * k + 1))).signlessLapMatrix ℝ)
        ((2 * k - 1 : ℤ) : ℝ) =
      Fintype.card (Fin (2 * k + 1)) - bicycleDim (⊤ : SimpleGraph (Fin (2 * k + 1))) -
        Nat.card (⊤ : SimpleGraph (Fin (2 * k + 1))).ConnectedComponent := by
  rw [eigMultiplicity_signlessLapMatrix_complete_odd, Fintype.card_fin, bicycleDim_complete_odd,
    card_connectedComponent_complete_odd]
  omega

end OddCompleteGraphs

end Papers.arxiv_2212_11643
